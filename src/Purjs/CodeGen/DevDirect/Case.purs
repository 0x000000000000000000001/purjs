-- | Direct CoreFn `Case` and `Binder` lowering for `--dev` mode.
-- | Translates `Mu.CoreFn.Types` pattern matches directly to JS `if`/`const`
-- | trees without going through PBO or `MuBridge`.
module Purjs.CodeGen.DevDirect.Case
  ( LocalRef(..)
  , DevJoinPoint
  , DevTcoCtx
  , DevEnv
  , CaseHooks
  , freshLocal
  , freshGen
  , restoreScope
  , restoreScopeWithUsed
  , emitCaseTail
  , binderDefines
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Either (Either(..))
import Data.Foldable (all, any, foldl)
import Data.List (List(..))
import Data.List as List
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types as Mu
import Purjs.JsAst
  ( JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsStmt(..)
  )
import Purjs.JsAst.Names (escapeIdent)
import Purjs.RuntimeNames as RN
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName, Qualified(..))

data LocalRef
  = LocalStrict JsIdent
  | LocalLazy JsIdent

type DevJoinPoint =
  { label :: String
  , argVar :: JsIdent
  }

type DevTcoCtx =
  { selfName :: String
  , isTopLevel :: Boolean
  , modParts :: Array String
  , paramIdents :: Array JsIdent
  , joinPoints :: Map String DevJoinPoint
  }

type DevEnv =
  { currentModule :: ModuleName
  , currentModParts :: Array String
  , hasForeignContract :: Boolean
  , foreignNames :: Set String
  , lazyTopNames :: Set String
  , scalarTops :: Map String JsExpr
  , localMap :: Map String LocalRef
  , usedNames :: Set String
  , nextFresh :: Int
  , deps :: Set ModuleName
  , usesFail :: Boolean
  , usesBinding :: Boolean
  }

restoreScope :: DevEnv -> DevEnv -> DevEnv
restoreScope base inner =
  base
    { nextFresh = inner.nextFresh
    , deps = inner.deps
    , usesFail = inner.usesFail
    , usesBinding = inner.usesBinding
    }

restoreScopeWithUsed :: DevEnv -> DevEnv -> DevEnv
restoreScopeWithUsed base inner =
  base
    { nextFresh = inner.nextFresh
    , usedNames = inner.usedNames
    , deps = inner.deps
    , usesFail = inner.usesFail
    , usesBinding = inner.usesBinding
    }

type CaseHooks =
  { emitExpr :: DevEnv -> Mu.Expr -> Tuple JsExpr DevEnv
  , emitTail :: Maybe DevTcoCtx -> DevEnv -> Mu.Expr -> Tuple (Array JsStmt) DevEnv
  }

freshLocal :: String -> DevEnv -> Tuple JsIdent DevEnv
freshLocal name env =
  if Set.member name env.usedNames then
    let
      id = JsGenIdent (escapeIdent name <> "$" <> show env.nextFresh)
    in
      Tuple id env
        { localMap = Map.insert name (LocalStrict id) env.localMap
        , nextFresh = env.nextFresh + 1
        }
  else
    let
      id = JsUserIdent (Ident name)
    in
      Tuple id env
        { localMap = Map.insert name (LocalStrict id) env.localMap
        , usedNames = Set.insert name env.usedNames
        }

freshGen :: String -> DevEnv -> Tuple JsIdent DevEnv
freshGen prefix env =
  let
    id = JsGenIdent ("$" <> prefix <> show env.nextFresh)
  in
    Tuple id env { nextFresh = env.nextFresh + 1 }

-- | Lower `Mu.Case` in statement/tail position: binds non-trivial scrutinees
-- | once, lowers each alternative in order, stops after an irrefutable match,
-- | and appends `$runtime.fail()` only when fallthrough is possible.
emitCaseTail
  :: CaseHooks
  -> Maybe DevTcoCtx
  -> DevEnv
  -> Array Mu.Expr
  -> Array Mu.CaseAlternative
  -> Tuple (Array JsStmt) DevEnv
emitCaseTail hooks tco env0 scrutinees alts =
  let
    bound = foldl bindScrutinee { stmts: Nil, exprs: Nil, env: env0 } scrutinees
    boundExprs = Array.fromFoldable (List.reverse bound.exprs)
    afterAlts = emitAlternatives hooks tco boundExprs bound.env alts
  in
    Tuple (Array.fromFoldable (List.reverse bound.stmts) <> afterAlts.stmts) afterAlts.env
  where
  bindScrutinee acc expr = case hooks.emitExpr acc.env expr of
    Tuple jsExpr env1 -> case jsExpr of
      JsVar (Qualified Nothing _) ->
        acc { exprs = Cons jsExpr acc.exprs, env = env1 }
      _ ->
        let
          Tuple tmp env2 = freshGen "s" env1
          stmt = JsConst (NEA.singleton (Tuple tmp jsExpr))
        in
          { stmts: Cons stmt acc.stmts
          , exprs: Cons (JsVar (Qualified Nothing tmp)) acc.exprs
          , env: env2
          }

emitAlternatives
  :: CaseHooks
  -> Maybe DevTcoCtx
  -> Array JsExpr
  -> DevEnv
  -> Array Mu.CaseAlternative
  -> { stmts :: Array JsStmt, env :: DevEnv }
emitAlternatives hooks tco scrutExprs env0 alts = go 0 Nil env0
  where
  n = Array.length alts
  go i acc env = case Array.index alts i of
    Nothing ->
      let
        failStmt = JsExprStmt (JsRuntimeCall RN.failHelper [])
      in
        { stmts: Array.fromFoldable (List.reverse (Cons failStmt acc))
        , env: env { usesFail = true }
        }
    Just (Mu.CaseAlternative binders result) ->
      let
        Tuple altStmts env1 = emitAlternative hooks tco scrutExprs env binders result
        acc' = foldl (\a s -> Cons s a) acc altStmts
        stopsHere = case result of
          Right _ -> all isIrrefutableBinder binders
          Left _ -> false
      in
        if stopsHere || i + 1 > n then { stmts: Array.fromFoldable (List.reverse acc'), env: env1 }
        else go (i + 1) acc' env1

emitAlternative
  :: CaseHooks
  -> Maybe DevTcoCtx
  -> Array JsExpr
  -> DevEnv
  -> Array Mu.Binder
  -> Either (Array (Tuple Mu.Expr Mu.Expr)) Mu.Expr
  -> Tuple (Array JsStmt) DevEnv
emitAlternative hooks tco scrutExprs env0 binders result =
  let
    pairs = Array.zip binders scrutExprs
    tco' = pruneTcoForBinders binders tco
    Tuple stmts env1 = matchBinders pairs env0 (emitResult hooks tco' result)
  in
    Tuple stmts (restoreScopeWithUsed env0 env1)

binderDefines :: String -> Mu.Binder -> Boolean
binderDefines name = go
  where
  go = case _ of
    Mu.NullBinder _ -> false
    Mu.VarBinder _ n -> n == name
    Mu.NamedBinder _ n sub -> n == name || go sub
    Mu.LiteralBinder _ (Mu.ArrayLiteral bs) -> any go bs
    Mu.LiteralBinder _ (Mu.ObjectLiteral fs) -> any (\(Tuple _ b) -> go b) fs
    Mu.LiteralBinder _ _ -> false
    Mu.ConstructorBinder _ _ _ bs -> any go bs

pruneTcoForBinders :: Array Mu.Binder -> Maybe DevTcoCtx -> Maybe DevTcoCtx
pruneTcoForBinders binders = case _ of
  Nothing -> Nothing
  Just ctx
    | not ctx.isTopLevel && any (binderDefines ctx.selfName) binders -> Nothing
    | Map.isEmpty ctx.joinPoints -> Just ctx
    | otherwise ->
        Just ctx
          { joinPoints = Map.filterKeys (\k -> not (any (binderDefines k) binders)) ctx.joinPoints }

emitResult
  :: CaseHooks
  -> Maybe DevTcoCtx
  -> Either (Array (Tuple Mu.Expr Mu.Expr)) Mu.Expr
  -> DevEnv
  -> Tuple (Array JsStmt) DevEnv
emitResult hooks tco result env0 = case result of
  Right body -> hooks.emitTail tco env0 body
  Left guards ->
    let
      res = foldl stepGuard { stmts: [], env: env0, done: false } guards
    in
      Tuple res.stmts res.env
    where
    stepGuard acc (Tuple condExpr bodyExpr)
      | acc.done = acc
      | otherwise =
          let
            Tuple condJs env1 = hooks.emitExpr acc.env condExpr
            Tuple bodyStmts env2 = hooks.emitTail tco env1 bodyExpr
          in
            case condJs of
              JsBool true -> { stmts: acc.stmts <> bodyStmts, env: env2, done: true }
              JsBool false -> acc { env = env1 }
              _ ->
                { stmts: Array.snoc acc.stmts (JsIf condJs bodyStmts []), env: env2, done: false }

matchBinders
  :: Array (Tuple Mu.Binder JsExpr)
  -> DevEnv
  -> (DevEnv -> Tuple (Array JsStmt) DevEnv)
  -> Tuple (Array JsStmt) DevEnv
matchBinders pairs env0 cont = go 0 env0
  where
  go i env = case Array.index pairs i of
    Nothing -> cont env
    Just (Tuple binder scrut) -> matchBinder binder scrut env (\env' -> go (i + 1) env')

matchBinder
  :: Mu.Binder
  -> JsExpr
  -> DevEnv
  -> (DevEnv -> Tuple (Array JsStmt) DevEnv)
  -> Tuple (Array JsStmt) DevEnv
matchBinder binder scrut env0 cont = case binder of
  Mu.NullBinder _ -> cont env0
  Mu.VarBinder _ name ->
    let
      Tuple id env1 = freshLocal name env0
      Tuple rest env2 = cont env1
    in
      Tuple (Array.cons (JsConst (NEA.singleton (Tuple id scrut))) rest) env2
  Mu.NamedBinder _ name sub ->
    let
      Tuple id env1 = freshLocal name env0
      ref = JsVar (Qualified Nothing id)
      Tuple rest env2 = matchBinder sub ref env1 cont
    in
      Tuple (Array.cons (JsConst (NEA.singleton (Tuple id scrut))) rest) env2
  Mu.LiteralBinder _ lit -> matchLiteralBinder lit scrut env0 cont
  Mu.ConstructorBinder ann _ (Mu.Qualified _ ctorName) subs ->
    matchCtorBinder ann ctorName subs scrut env0 cont

matchLiteralBinder
  :: Mu.Literal Mu.Binder
  -> JsExpr
  -> DevEnv
  -> (DevEnv -> Tuple (Array JsStmt) DevEnv)
  -> Tuple (Array JsStmt) DevEnv
matchLiteralBinder lit scrut env0 cont = case lit of
  Mu.IntLiteral n -> wrapCond (JsBinary JsEq scrut (JsInt n)) env0 cont
  Mu.NumberLiteral n -> wrapCond (JsBinary JsEq scrut (JsNumber n)) env0 cont
  Mu.StringLiteral s -> wrapCond (JsBinary JsEq scrut (JsString s)) env0 cont
  Mu.CharLiteral c -> wrapCond (JsBinary JsEq scrut (JsString (SCU.singleton c))) env0 cont
  Mu.BooleanLiteral b -> wrapCond (JsBinary JsEq scrut (JsBool b)) env0 cont
  Mu.ArrayLiteral subs ->
    let
      lenCheck = JsBinary JsEq (JsProp scrut "length") (JsInt (Array.length subs))
      elemPairs = Array.mapWithIndex (\i b -> Tuple b (JsIndex scrut (JsInt i))) subs
      Tuple inner env1 = matchBinders elemPairs env0 cont
    in
      Tuple [ JsIf lenCheck inner [] ] env1
  Mu.ObjectLiteral fields ->
    let
      fieldPairs = map (\(Tuple k b) -> Tuple b (JsProp scrut k)) fields
    in
      matchBinders fieldPairs env0 cont

matchCtorBinder
  :: Mu.Ann
  -> String
  -> Array Mu.Binder
  -> JsExpr
  -> DevEnv
  -> (DevEnv -> Tuple (Array JsStmt) DevEnv)
  -> Tuple (Array JsStmt) DevEnv
matchCtorBinder ann ctorName subs scrut env0 cont = case ann.meta of
  Just Mu.IsNewtype -> case Array.head subs of
    Just sub -> matchBinder sub scrut env0 cont
    Nothing -> cont env0
  Just (Mu.IsConstructor Mu.ProductType _) ->
    matchBinders (ctorFieldPairs scrut subs) env0 cont
  _ ->
    let
      tagCheck = JsBinary JsEq (JsProp scrut "tag") (JsString ctorName)
      Tuple inner env1 = matchBinders (ctorFieldPairs scrut subs) env0 cont
    in
      Tuple [ JsIf tagCheck inner [] ] env1

ctorFieldPairs :: JsExpr -> Array Mu.Binder -> Array (Tuple Mu.Binder JsExpr)
ctorFieldPairs scrut =
  Array.mapWithIndex (\i b -> Tuple b (JsProp scrut ("_" <> show (i + 1))))

wrapCond
  :: JsExpr
  -> DevEnv
  -> (DevEnv -> Tuple (Array JsStmt) DevEnv)
  -> Tuple (Array JsStmt) DevEnv
wrapCond cond env0 cont =
  let
    Tuple inner env1 = cont env0
  in
    Tuple [ JsIf cond inner [] ] env1

isIrrefutableBinder :: Mu.Binder -> Boolean
isIrrefutableBinder = case _ of
  Mu.NullBinder _ -> true
  Mu.VarBinder _ _ -> true
  Mu.NamedBinder _ _ sub -> isIrrefutableBinder sub
  Mu.LiteralBinder _ (Mu.ObjectLiteral fs) -> all (\(Tuple _ b) -> isIrrefutableBinder b) fs
  Mu.LiteralBinder _ _ -> false
  Mu.ConstructorBinder ann _ _ subs -> case ann.meta of
    Just Mu.IsNewtype -> all isIrrefutableBinder subs
    Just (Mu.IsConstructor Mu.ProductType _) -> all isIrrefutableBinder subs
    _ -> false
