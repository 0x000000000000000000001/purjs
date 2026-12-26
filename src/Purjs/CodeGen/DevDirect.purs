-- | Direct `--dev` code generator from `Mu.CoreFn.Types.Module` to `JsModule`.
-- | Bypasses `MuBridge`, PBO optimization, and `TastPass` completely for fast
-- | development builds while preserving exact PureScript semantics, stack-safe
-- | self-TCO, lazy recursive values, sourcemaps, and ESM ABI.
module Purjs.CodeGen.DevDirect
  ( codegenMuModule
  , codegenMuModuleWithContract
  ) where

import Prelude

import Data.Array as Array
import Data.Foldable (foldl)
import Data.List (List(..))
import Data.List as List
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..), snd)
import Mu.CoreFn.Types as Mu
import Purjs.CodeGen.DevDirect.Bind (BindHooks, emitLetTail, emitTopBind, lazyTopIdent)
import Purjs.CodeGen.DevDirect.Case
  ( CaseHooks
  , DevEnv
  , DevTcoCtx
  , LocalRef(..)
  , emitCaseTail
  , freshLocal
  , restoreScope
  )
import Purjs.CodeGen.DevDirect.Ops (matchBoolShortCircuit, tryInlineOp)
import Purjs.CodeGen.DevDirect.SelfTco
  ( emitSelfTailStep
  , matchJoinCall
  , matchSelfTailCall
  , peelAppSpine
  , stripTypeApps
  )
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsModule
  , JsObjElem(..)
  , JsStmt(..)
  )
import Purjs.RuntimeNames as RN
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

-- | Compile a `Mu.CoreFn.Types.Module` directly into a `JsModule` in one pass.
codegenMuModule :: Mu.Module -> JsModule
codegenMuModule = codegenMuModuleWithContract false

codegenMuModuleWithContract :: Boolean -> Mu.Module -> JsModule
codegenMuModuleWithContract hasForeignContract mod =
  let
    modNameStr = String.joinWith "." mod.moduleName
    modName = ModuleName modNameStr
    foreignNames = Set.fromFoldable (map snd mod.foreigns)
    localDeclOrder = collectTopDeclOrder mod.decls
    localDeclNames = Set.fromFoldable localDeclOrder
    env0 =
      { currentModule: modName
      , currentModParts: mod.moduleName
      , hasForeignContract
      , foreignNames
      , lazyTopNames: Set.empty
      , scalarTops: Map.empty
      , localMap: Map.empty
      , usedNames: Set.union localDeclNames foreignNames
      , nextFresh: 0
      , deps: Set.empty
      , usesFail: false
      , usesBinding: false
      }
    built = foldl (emitTopBind bindHooks) { stmts: Nil, env: env0 } mod.decls
    stmtsArr = Array.fromFoldable (List.reverse built.stmts)
    runtimeHelpers =
      (if built.env.usesFail then Set.singleton RN.failHelper else Set.empty)
        <> (if built.env.usesBinding then Set.singleton RN.bindingHelper else Set.empty)
    foreignIdents = map (Ident <<< snd) mod.foreigns
    reExportsArr = collectReExports localDeclNames foreignNames mod.reExports
    reExportDeps = Set.fromFoldable (map _.mod reExportsArr)
    imports =
      Array.sort
        ( Array.fromFoldable
            ( Set.delete modName
                (Set.delete (ModuleName "Prim") (Set.union built.env.deps reExportDeps))
            )
        )
    localExports = map (JsUserIdent <<< Ident) localDeclOrder
  in
    { name: modName
    , imports
    , hasForeign: not (Array.null mod.foreigns)
    , usesRuntime: not (Set.isEmpty runtimeHelpers)
    , runtimeHelpers
    , ctors: []
    , decls: stmtsArr
    , localExports
    , foreignExports: foreignIdents
    , reExports: reExportsArr
    }

collectTopDeclOrder :: Array Mu.Bind -> Array String
collectTopDeclOrder binds = Array.fromFoldable (List.reverse (foldl step Nil binds))
  where
  step acc = case _ of
    Mu.NonRec _ ident _ -> Cons ident acc
    Mu.Rec bs -> foldl (\a b -> Cons b.ident a) acc bs

collectReExports
  :: Set String
  -> Set String
  -> Array (Tuple Mu.ModuleName (Array String))
  -> Array { mod :: ModuleName, ident :: Ident }
collectReExports localNames foreignNames rawReExports =
  Array.fromFoldable
    ( List.reverse
        (foldl step { seen: Set.union localNames foreignNames, items: Nil } rawReExports).items
    )
  where
  step acc (Tuple modParts names) =
    let
      reMod = ModuleName (String.joinWith "." modParts)
    in
      foldl
        ( \a name ->
            if Set.member name a.seen then a
            else
              { seen: Set.insert name a.seen
              , items: Cons { mod: reMod, ident: Ident name } a.items
              }
        )
        acc
        names

caseHooks :: CaseHooks
caseHooks = { emitExpr: \e x -> emitExpr e x, emitTail: \t e x -> emitTail t e x }

bindHooks :: BindHooks
bindHooks =
  { emitExpr: \e x -> emitExpr e x
  , emitExprArray: \e xs -> emitExprArray e xs
  , emitTail: \t e x -> emitTail t e x
  }

emitExpr :: DevEnv -> Mu.Expr -> Tuple JsExpr DevEnv
emitExpr env expr = case expr of
  Mu.TypeApp _ inner _ -> emitExpr env inner
  Mu.Var ann qual -> emitVar env ann qual
  Mu.Literal _ lit -> emitLiteral env lit
  Mu.Constructor _ _ ctorName fields -> Tuple (emitConstructor ctorName fields) env
  Mu.Accessor _ field target ->
    let
      Tuple tJs env1 = emitExpr env target
    in
      Tuple (JsProp tJs field) env1
  Mu.ObjectUpdate _ base _ updates ->
    let
      Tuple baseJs env1 = emitExpr env base
    in
      if Array.null updates then Tuple baseJs env1
      else
        let
          Tuple elemsRev env2 = foldl stepUpd (Tuple (Cons (JsObjSpread baseJs) Nil) env1) updates
        in
          Tuple (JsObject (Array.fromFoldable (List.reverse elemsRev))) env2
  Mu.Abs _ param body ->
    let
      Tuple pId env1 = freshLocal param env
      Tuple bodyStmts env2 = emitTail Nothing env1 body
    in
      Tuple (JsArrow [ pId ] bodyStmts) (restoreScope env env2)
  Mu.App _ _ _ -> emitApp env expr
  Mu.Case _ _ _ -> wrapInIife env expr
  Mu.Let _ _ _ -> wrapInIife env expr
  where
  stepUpd (Tuple acc e) (Tuple k v) =
    let
      Tuple vJs e1 = emitExpr e v
    in
      Tuple (Cons (JsObjProp k vJs) acc) e1

wrapInIife :: DevEnv -> Mu.Expr -> Tuple JsExpr DevEnv
wrapInIife env expr =
  let
    Tuple stmts env1 = emitTail Nothing env expr
  in
    Tuple (JsCall (JsArrow [] stmts) []) (restoreScope env env1)

emitVar :: DevEnv -> Mu.Ann -> Mu.Qualified String -> Tuple JsExpr DevEnv
emitVar env ann (Mu.Qualified mbMod name) = case mbMod of
  Nothing ->
    let
      e = case Map.lookup name env.localMap of
        Just (LocalStrict id) -> JsVar (Qualified Nothing id)
        Just (LocalLazy id) -> JsCall (JsVar (Qualified Nothing id)) []
        Nothing -> JsVar (Qualified Nothing (JsUserIdent (Ident name)))
    in
      Tuple e env
  Just [ "Prim" ] | name == "undefined" -> Tuple JsUndefined env
  Just [ "Data", "Boolean" ] | name == "otherwise" -> Tuple (JsBool true) env
  Just parts | parts == env.currentModParts ->
    let
      e =
        if
          env.hasForeignContract && env.currentModule == ModuleName "Foreign.Object"
            && (name == "_lookup" || name == "_lookupST") then
          emitSafeForeignObjLookup (name == "_lookupST")
        else if Set.member name env.foreignNames || ann.meta == Just Mu.IsForeign then
          JsForeignVar (Ident name)
        else if Set.member name env.lazyTopNames then
          JsCall (JsVar (Qualified Nothing (lazyTopIdent name))) []
        else case Map.lookup name env.scalarTops of
          Just litJs -> litJs
          Nothing -> JsVar (Qualified Nothing (JsUserIdent (Ident name)))
    in
      Tuple e env
  Just parts ->
    let
      mn = ModuleName (String.joinWith "." parts)
      env1 = if Set.member mn env.deps then env else env { deps = Set.insert mn env.deps }
    in
      Tuple (JsVar (Qualified (Just mn) (JsUserIdent (Ident name)))) env1

emitSafeForeignObjLookup :: Boolean -> JsExpr
emitSafeForeignObjLookup isST =
  let
    noId = JsGenIdent "$no"
    yesId = JsGenIdent "$yes"
    kId = JsGenIdent "$k"
    mId = JsGenIdent "$m"
    mVar = JsVar (Qualified Nothing mId)
    kVar = JsVar (Qualified Nothing kId)
    bodyExpr = JsTernary
      (JsCall (JsProp (JsGlobal "Object") "hasOwn") [ JsArrayVal mVar, JsArrayVal kVar ])
      (JsCall (JsVar (Qualified Nothing yesId)) [ JsArrayVal (JsIndex mVar kVar) ])
      (JsVar (Qualified Nothing noId))
    retExpr = if isST then JsArrow [] [ JsReturn (Just bodyExpr) ] else bodyExpr
  in
    JsArrow [ noId, yesId, kId, mId ] [ JsReturn (Just retExpr) ]

emitLiteral :: DevEnv -> Mu.Literal Mu.Expr -> Tuple JsExpr DevEnv
emitLiteral env = case _ of
  Mu.IntLiteral n -> Tuple (JsInt n) env
  Mu.NumberLiteral n -> Tuple (JsNumber n) env
  Mu.StringLiteral s -> Tuple (JsString s) env
  Mu.CharLiteral c -> Tuple (JsString (SCU.singleton c)) env
  Mu.BooleanLiteral b -> Tuple (JsBool b) env
  Mu.ArrayLiteral xs ->
    let
      Tuple elemsRev env1 = foldl stepArr (Tuple Nil env) xs
    in
      Tuple (JsArray (Array.fromFoldable (List.reverse elemsRev))) env1
  Mu.ObjectLiteral fs ->
    let
      Tuple elemsRev env1 = foldl stepObj (Tuple Nil env) fs
    in
      Tuple (JsObject (Array.fromFoldable (List.reverse elemsRev))) env1
  where
  stepArr (Tuple acc e) x =
    let
      Tuple xJs e1 = emitExpr e x
    in
      Tuple (Cons (JsArrayVal xJs) acc) e1
  stepObj (Tuple acc e) (Tuple k v) =
    let
      Tuple vJs e1 = emitExpr e v
    in
      Tuple (Cons (JsObjProp k vJs) acc) e1

emitConstructor :: String -> Array String -> JsExpr
emitConstructor ctorName fields =
  let
    n = Array.length fields
    params = Array.mapWithIndex (\i _ -> JsGenIdent ("v" <> show i)) fields
    props =
      Array.cons (JsObjProp "tag" (JsString ctorName))
        ( Array.mapWithIndex
            (\i p -> JsObjProp ("_" <> show (i + 1)) (JsVar (Qualified Nothing p)))
            params
        )
    obj = JsObject props
  in
    if n == 0 then obj
    else Array.foldr (\p body -> JsArrow [ p ] [ JsReturn (Just body) ]) obj params

emitApp :: DevEnv -> Mu.Expr -> Tuple JsExpr DevEnv
emitApp env expr =
  let
    Tuple headExpr args = peelAppSpine expr
    headClean = stripTypeApps headExpr
  in
    case headClean of
      Mu.Var ann _ | ann.meta == Just Mu.IsNewtype -> case Array.uncons args of
        Just { head: firstArg, tail: rest } -> applyArgs env firstArg rest
        Nothing -> emitExpr env headClean
      Mu.Var ann (Mu.Qualified _ ctorName)
        | Just (Mu.IsConstructor _ fields) <- ann.meta
        , Array.length fields == Array.length args ->
            let
              Tuple argJsList env1 = emitExprArray env args
              props =
                Array.cons (JsObjProp "tag" (JsString ctorName))
                  (Array.mapWithIndex (\i a -> JsObjProp ("_" <> show (i + 1)) a) argJsList)
            in
              Tuple (JsObject props) env1
      _ -> case tryInlineOp emitExpr env headClean args of
        Just res -> res
        Nothing -> applyArgs env headClean args

applyArgs :: DevEnv -> Mu.Expr -> Array Mu.Expr -> Tuple JsExpr DevEnv
applyArgs env0 headExpr args =
  let
    Tuple hdJs env1 = emitExpr env0 headExpr
  in
    foldl step (Tuple hdJs env1) args
  where
  step (Tuple fnJs env) arg =
    let
      Tuple argJs env1 = emitExpr env arg
    in
      Tuple (JsCall fnJs [ JsArrayVal argJs ]) env1

emitExprArray :: DevEnv -> Array Mu.Expr -> Tuple (Array JsExpr) DevEnv
emitExprArray env0 xs =
  let
    Tuple rev env1 = foldl step (Tuple Nil env0) xs
  in
    Tuple (Array.fromFoldable (List.reverse rev)) env1
  where
  step (Tuple acc env) x =
    let
      Tuple xJs env1 = emitExpr env x
    in
      Tuple (Cons xJs acc) env1

emitTail :: Maybe DevTcoCtx -> DevEnv -> Mu.Expr -> Tuple (Array JsStmt) DevEnv
emitTail tco env expr = case expr of
  Mu.TypeApp _ inner _ -> emitTail tco env inner
  Mu.Case _ scs alts -> emitCaseTail caseHooks tco env scs alts
  Mu.Let _ binds body -> emitLetTail bindHooks tco env binds body
  Mu.App _ _ _ | Just ctx <- tco, Just tailArgs <- matchSelfTailCall ctx expr ->
    emitSelfTailStep emitExprArray ctx env tailArgs
  Mu.App _ _ _ | Just ctx <- tco, Just mc <- matchJoinCall ctx expr ->
    let
      Tuple argJs env1 = emitExpr env mc.arg
    in
      Tuple
        [ JsExprStmt (JsAssign (JsVar (Qualified Nothing mc.jp.argVar)) argJs)
        , JsBreakLabel mc.jp.label
        ]
        env1
  Mu.App _ _ _ | Just _ <- tco, Just sc <- matchBoolShortCircuit expr ->
    let
      Tuple lhsJs env1 = emitExpr env sc.lhs
      Tuple rhsStmts env2 = emitTail tco env1 sc.rhs
    in
      if sc.isAnd then
        Tuple [ JsIf lhsJs rhsStmts [], JsReturn (Just (JsBool false)) ] env2
      else
        Tuple [ JsIf lhsJs [ JsReturn (Just (JsBool true)) ] rhsStmts ] env2
  _ ->
    let
      Tuple jsExpr env1 = emitExpr env expr
    in
      Tuple [ JsReturn (Just jsExpr) ] env1
