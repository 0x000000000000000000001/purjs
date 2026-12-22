-- | Convert an optimized PBO BackendModule into a Purjs JsModule AST.
-- | Supports single/mutual TCO loops, unboxed local ST/Effect refs, lazy
-- | recursive bindings, direct native JS for-loops (zero generator/iterator
-- | allocations), integer enum tags, and monomorphic constructor factories.
module Purjs.CodeGen.Convert
  ( CodegenOptions
  , CtorInfo
  , CtorMetaMap
  , defaultCodegenOptions
  , extractModuleCtors
  , codegenModule
  ) where

import Prelude

import Control.Alternative (guard)
import Data.Array as Array
import Data.Array.NonEmpty (NonEmptyArray)
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, fold, foldMap, foldl, foldr)
import Data.FunctorWithIndex (mapWithIndex)
import Data.List (List)
import Data.List as List
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, maybe)
import Data.Monoid as Monoid
import Data.Newtype (unwrap)
import Data.Semigroup.Foldable (maximum)
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.Traversable (class Traversable, Accum, mapAccumL, traverse)
import Data.Tuple (Tuple(..), fst, snd, uncurry)
import Partial.Unsafe (unsafeCrashWith)
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsModule
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  , collectStmtsUsage
  , identToString
  )
import Purjs.JsAst.Names (escapeIdent)
import Purjs.RuntimeNames as RN
import PureScript.Backend.Optimizer.Codegen.Tco
  ( LocalRef
  , TcoAnalysis(..)
  , TcoExpr(..)
  , TcoPop
  , TcoRef(..)
  , TcoRole
  , TcoScope
  , TcoScopeItem
  , TcoUsage(..)
  , tcoAnalysisOf
  )
import PureScript.Backend.Optimizer.Codegen.Tco as Tco
import PureScript.Backend.Optimizer.Convert (BackendBindingGroup, BackendModule)
import PureScript.Backend.Optimizer.CoreFn
  ( ConstructorType(..)
  , Ident(..)
  , Literal(..)
  , ModuleName(..)
  , Prop(..)
  , ProperName(..)
  , Qualified(..)
  , ReExport(..)
  , propValue
  , qualifiedModuleName
  , unQualified
  )
import PureScript.Backend.Optimizer.Semantics (CtorMeta, DataTypeMeta, NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax
  ( BackendAccessor(..)
  , BackendEffect(..)
  , BackendOperator(..)
  , BackendOperator1(..)
  , BackendOperator2(..)
  , BackendOperatorNum(..)
  , BackendOperatorOrd(..)
  , BackendSyntax(..)
  , Level(..)
  , Pair(..)
  )

type CodegenOptions =
  { intTags :: Boolean
  , pureAnnotations :: Boolean
  }

defaultCodegenOptions :: CodegenOptions
defaultCodegenOptions =
  { intTags: true
  , pureAnnotations: true
  }

data CodegenRefType = RefStrict | RefLazy | RefUnboxed

type CodegenName = Tuple Ident CodegenRefType

data CodegenRef
  = CodegenLocal (Maybe Ident) Level
  | CodegenTopLevel Ident

derive instance Eq CodegenRef
derive instance Ord CodegenRef

data InlineSpine a
  = InlineApp (Array a)
  | InlineEffectApp (Array a)

type CtorInfo =
  { size :: Int
  , tag :: Int
  }

type CtorMetaMap = Map (Qualified Ident) CtorInfo

extractModuleCtors :: BackendModule -> CtorMetaMap
extractModuleCtors mod =
  foldl
    ( \acc dm ->
        foldl
          ( \acc2 (Tuple ctorIdent meta) ->
              Map.insert (Qualified (Just mod.name) ctorIdent) { size: dm.size, tag: meta.tag } acc2
          )
          acc
          (Map.toUnfoldable dm.constructors :: Array (Tuple Ident CtorMeta))
    )
    Map.empty
    (Array.fromFoldable (Map.values mod.dataTypes))

newtype CodegenEnv = CodegenEnv
  { bound :: Map Ident Int
  , currentModule :: ModuleName
  , foreignIdents :: Set Ident
  , ctorMeta :: CtorMetaMap
  , names :: Map CodegenRef CodegenName
  , options :: CodegenOptions
  }

type TcoBinding =
  { arguments :: NonEmptyArray (Tuple (Maybe Ident) Level)
  , body :: TcoExpr
  , name :: Ident
  }

type TcoJoin =
  { curried :: Boolean
  , arguments :: Array (Tuple (Maybe Ident) Level)
  , body :: TcoExpr
  }

data ReturnMode
  = Return
  | Discard
  | Continue

derive instance Eq ReturnMode

type BlockMode =
  { effect :: Boolean
  , return :: ReturnMode
  , tco :: Boolean
  , tcoScope :: TcoScope
  , tcoJoins :: Set LocalRef
  }

normalizeExpr :: NeutralExpr -> NeutralExpr
normalizeExpr (NeutralExpr expr) = case expr of
  Typed _ inner -> normalizeExpr inner
  Abs args1 body -> case normalizeExpr body of
    NeutralExpr (Abs args2 inner) -> NeutralExpr (Abs (args1 <> args2) inner)
    body' -> NeutralExpr (Abs args1 body')
  App fn args1 ->
    let
      fn' = normalizeExpr fn
      args1' = normalizeExpr <$> args1
    in
      case fn' of
        NeutralExpr (App fn0 args0) -> NeutralExpr (App fn0 (args0 <> args1'))
        _ -> NeutralExpr (App fn' args1')
  _ -> NeutralExpr (normalizeExpr <$> expr)

codegenModule :: CodegenOptions -> CtorMetaMap -> BackendModule -> JsModule
codegenModule options prevCtors modOriginal =
  let
    mod = modOriginal
      { bindings = map (\g -> g { bindings = map (map normalizeExpr) g.bindings })
          modOriginal.bindings
      }
    ctorMeta = Map.union (extractModuleCtors mod) prevCtors
    foreignIdents = Map.keys mod.foreign
    topLevelBound =
      foldl
        (\bs { bindings } -> foldr (flip Map.insert 1 <<< fst) bs bindings)
        (foldr (flip Map.insert 1) Map.empty foreignIdents)
        mod.bindings
    env = CodegenEnv
      { bound: topLevelBound
      , currentModule: mod.name
      , foreignIdents
      , ctorMeta
      , names: Map.empty
      , options
      }

    dataTypes :: Array (Tuple ProperName DataTypeMeta)
    dataTypes = Map.toUnfoldable mod.dataTypes
    ctors = map (uncurry (codegenCtorForType options)) dataTypes
    decls = mod.bindings >>= codegenTopLevelBindingGroup env
    usage = collectStmtsUsage (ctors <> decls)
    localExportSet =
      Set.fromFoldable (map (fst) (mod.bindings >>= _.bindings))
    reExportsArr =
      Array.mapMaybe
        ( \(ReExport reMod reIdent) ->
            if Set.member reIdent localExportSet || Set.member reIdent foreignIdents then
              Nothing
            else
              Just { mod: reMod, ident: reIdent }
        )
        (Array.fromFoldable mod.reExports)
    reExportDeps = Set.fromFoldable (map _.mod reExportsArr)
    imports =
      Array.sort
        ( Array.fromFoldable
            (Set.delete mod.name (Set.union usage.deps reExportDeps))
        )
    localExports =
      map (asCtorIdent <<< fst) dataTypes
        <> map (JsUserIdent <<< fst) (mod.bindings >>= _.bindings)
    foreignExports = Array.fromFoldable foreignIdents
  in
    { name: mod.name
    , imports
    , hasForeign: not (Map.isEmpty mod.foreign)
    , usesRuntime: not (Set.isEmpty usage.runtimeHelpers)
    , runtimeHelpers: usage.runtimeHelpers
    , ctors
    , decls
    , localExports
    , foreignExports
    , reExports: reExportsArr
    }

toTcoBinding :: Ident -> TcoExpr -> Maybe TcoBinding
toTcoBinding name = case _ of
  TcoExpr _ (Abs arguments body) ->
    Just { arguments, body, name }
  _ ->
    Nothing

toTcoBindings :: TcoRole -> NonEmptyArray (Tuple Ident TcoExpr) -> Maybe (NonEmptyArray TcoBinding)
toTcoBindings role bindings = do
  guard role.isLoop
  traverse (uncurry toTcoBinding) bindings

isTcoJoin :: TcoScope -> TcoRole -> Boolean
isTcoJoin tcoScope role = Array.any (flip Tco.inTcoScope tcoScope) role.joins

toTcoJoin :: TcoScope -> TcoRole -> TcoExpr -> Maybe TcoJoin
toTcoJoin tcoScope role = case _ of
  TcoExpr _ (Abs args body) | isTcoJoin tcoScope role ->
    Just { curried: true, arguments: NonEmptyArray.toArray args, body }
  TcoExpr _ (UncurriedAbs args body) | isTcoJoin tcoScope role ->
    Just { curried: false, arguments: args, body }
  _ ->
    Nothing

boundTopLevel :: Ident -> CodegenEnv -> CodegenEnv
boundTopLevel ident (CodegenEnv env) =
  CodegenEnv env { bound = Map.insert ident 1 env.bound }

genFresh :: String -> CodegenEnv -> Tuple JsIdent CodegenEnv
genFresh base (CodegenEnv env) =
  let
    key = Ident base
  in
    case Map.lookup key env.bound of
      Nothing ->
        Tuple (JsGenIdent ("$" <> base)) (CodegenEnv env { bound = Map.insert key 1 env.bound })
      Just n ->
        Tuple (JsGenIdent ("$" <> base <> show n))
          (CodegenEnv env { bound = Map.insert key (n + 1) env.bound })

freshName :: CodegenRefType -> Maybe Ident -> Level -> CodegenEnv -> Tuple Ident CodegenEnv
freshName refType ident lvl (CodegenEnv env) =
  let
    base = foldMap unwrap ident
  in
    case Map.lookup (Ident base) env.bound of
      Nothing ->
        let
          fresh = if String.null base then Ident "$0" else Ident base
        in
          Tuple fresh $ CodegenEnv env
            { bound = Map.insert (Ident base) 1 env.bound
            , names = Map.insert (CodegenLocal ident lvl) (Tuple fresh refType) env.names
            }
      Just n ->
        let
          fresh = Ident (base <> "$" <> show n)
        in
          Tuple fresh $ CodegenEnv env
            { bound = Map.insert (Ident base) (n + 1) env.bound
            , names = Map.insert (CodegenLocal ident lvl) (Tuple fresh refType) env.names
            }

freshNames
  :: forall f
   . Traversable f
  => CodegenRefType
  -> CodegenEnv
  -> f LocalRef
  -> Accum CodegenEnv (f Ident)
freshNames refType = mapAccumL \env' (Tuple ident level) ->
  let
    Tuple newIdent env'' = freshName refType ident level env'
  in
    { accum: env'', value: newIdent }

freshBindingGroup
  :: forall f a
   . Traversable f
  => CodegenRefType
  -> Level
  -> CodegenEnv
  -> f (Tuple Ident a)
  -> Accum CodegenEnv (f (Tuple Ident a))
freshBindingGroup refType level = mapAccumL \env' (Tuple ident binding) ->
  let
    Tuple newIdent env'' = freshName refType (Just ident) level env'
  in
    { accum: env'', value: Tuple newIdent binding }

lazyTopLevel :: Ident -> CodegenEnv -> CodegenEnv
lazyTopLevel ident (CodegenEnv env) =
  CodegenEnv env { names = Map.insert (CodegenTopLevel ident) (Tuple ident RefLazy) env.names }

strictCodegenRef :: CodegenRef -> CodegenEnv -> CodegenEnv
strictCodegenRef ref (CodegenEnv env) =
  CodegenEnv env { names = Map.update (Just <<< (RefStrict <$ _)) ref env.names }

renameLocal :: Maybe Ident -> Level -> CodegenEnv -> CodegenName
renameLocal ident lvl (CodegenEnv env) =
  case Map.lookup (CodegenLocal ident lvl) env.names of
    Nothing -> Tuple (localIdent ident lvl) RefStrict
    Just id -> id

renameTopLevel :: Ident -> CodegenEnv -> CodegenName
renameTopLevel ident (CodegenEnv env) =
  fromMaybe (Tuple ident RefStrict) (Map.lookup (CodegenTopLevel ident) env.names)

pureMode :: BlockMode
pureMode = { effect: false, return: Return, tco: false, tcoScope: List.Nil, tcoJoins: Set.empty }

effectMode :: BlockMode
effectMode = pureMode { effect = true }

effectLoopMode :: BlockMode
effectLoopMode = effectMode { return = Continue }

pushTcoScope :: TcoScopeItem -> BlockMode -> BlockMode
pushTcoScope scopeItem mode = mode { tco = true, tcoScope = List.Cons scopeItem mode.tcoScope }

pushTcoJoin :: LocalRef -> BlockMode -> BlockMode
pushTcoJoin ref mode = mode { tcoJoins = Set.insert ref mode.tcoJoins }

noTco :: BlockMode -> BlockMode
noTco = _ { tco = false, tcoScope = List.Nil, tcoJoins = Set.empty }

codegenTopLevelBindingGroup :: CodegenEnv -> BackendBindingGroup Ident NeutralExpr -> Array JsStmt
codegenTopLevelBindingGroup env@(CodegenEnv { currentModule }) { bindings, recursive }
  | recursive, Just bindings' <- NonEmptyArray.fromArray bindings =
      let
        tcoGroup = Tco.topLevelTcoEnvGroup currentModule bindings'
        bindings'' = map (Tco.analyze tcoGroup) <$> bindings'
        tcoRefBindings = Tco.topLevelTcoRefBindings currentModule bindings''
        isLoop = maybe false Tco.tcoRoleIsLoop tcoRefBindings
      in
        case toTcoBindings { isLoop, joins: [] } bindings'' of
          Just tco ->
            let
              tcoNames = _.name <$> tco
              tcoIdent = asTcoMutualIdent tcoNames
              tcoRefs = Tuple tcoIdent (TcoTopLevel <<< Qualified (Just currentModule) <$> tcoNames)
              mode = pushTcoScope tcoRefs pureMode
              env' = foldr boundTopLevel env tcoNames
            in
              codegenTcoMutualLoopBindings mode (boundTopLevel tcoIdent env') tcoIdent
                (NonEmptyArray.zip tcoNames tco)
          Nothing ->
            let
              group = CodegenTopLevel <<< fst <$> bindings
              lazyBindings = NonEmptyArray.partition (isLazyBinding currentModule group) bindings''
              env' = foldr (lazyTopLevel <<< fst) env lazyBindings.no
            in
              fold
                [ codegenBindings env' lazyBindings.yes
                , codegenLazyBindings env' lazyBindings.no
                , codegenLazyInits (fst <$> lazyBindings.no)
                ]
  | otherwise =
      codegenBindings env (map (Tco.analyze []) <$> bindings)

codegenExpr :: CodegenEnv -> TcoExpr -> JsExpr
codegenExpr env@(CodegenEnv { currentModule, foreignIdents }) tcoExpr@(TcoExpr _ expr) =
  case expr of
    Var (Qualified (Just mn) ident)
      | mn == currentModule ->
          if Set.member ident foreignIdents then
            JsForeignVar ident
          else
            codegenName (renameTopLevel ident env)
    Var qual
      | Just expr' <- inlineApp env qual (InlineApp []) ->
          expr'
      | otherwise ->
          JsVar (JsUserIdent <$> qual)
    Local ident lvl ->
      codegenName (renameLocal ident lvl env)
    Lit lit ->
      codegenLit env lit
    App a bs ->
      case a of
        TcoExpr _ (Var qual)
          | Just expr' <- inlineApp env qual (InlineApp (NonEmptyArray.toArray bs)) ->
              expr'
        _ ->
          foldl
            ( \hd -> case _ of
                TcoExpr _ PrimUndefined ->
                  JsCall hd []
                arg ->
                  JsCall hd [ JsArrayVal (codegenExpr env arg) ]
            )
            (codegenExpr env a)
            bs
    TypeApp a _ ->
      codegenExpr env a
    Abs idents body ->
      let
        result = freshNames RefStrict env idents
      in
        jsCurriedFunction (JsUserIdent <$> NonEmptyArray.toArray result.value)
          (codegenBlockStatements pureMode result.accum body)
    UncurriedAbs idents body ->
      let
        result = freshNames RefStrict env idents
      in
        JsArrow (JsUserIdent <$> result.value)
          (codegenBlockStatements pureMode result.accum body)
    UncurriedApp a bs ->
      case a of
        TcoExpr _ (Var qual)
          | Just expr' <- inlineApp env qual (InlineApp bs) ->
              expr'
        _ ->
          JsCall (codegenExpr env a) (JsArrayVal <<< codegenExpr env <$> bs)
    UncurriedEffectAbs idents body ->
      let
        result = freshNames RefStrict env idents
      in
        JsArrow (JsUserIdent <$> result.value)
          (codegenBlockStatements effectMode result.accum body)
    UncurriedEffectApp a bs ->
      case a of
        TcoExpr _ (Var qual)
          | Just expr' <- inlineApp env qual (InlineApp bs) ->
              expr'
        _ ->
          codegenEffectBlock env tcoExpr
    Accessor a (GetProp prop) ->
      JsProp (codegenExpr env a) prop
    Accessor a (GetCtorField _ _ _ _ _ ix) ->
      JsProp (codegenExpr env a) ("_" <> show (ix + 1))
    Accessor a (GetIndex ix) ->
      JsIndex (codegenExpr env a) (JsInt ix)
    Update a props ->
      JsObject
        ( Array.cons (JsObjSpread (codegenExpr env a))
            (map (\(Prop k v) -> JsObjProp k (codegenExpr env v)) props)
        )
    CtorDef ct ty tag [] ->
      codegenCtor env currentModule ct ty tag []
    CtorDef ct ty tag fields ->
      jsCurriedFunction (JsUserIdent <<< Ident <$> fields)
        [ JsReturn $ Just $ codegenCtor env currentModule ct ty tag $
            (JsVar <<< Qualified Nothing <<< JsUserIdent <<< Ident) <$> fields
        ]
    CtorSaturated qual _ _ _ [] ->
      codegenExpr env (TcoExpr mempty (Var qual))
    CtorSaturated (Qualified qual _) ct ty tag fields ->
      codegenCtor env (fromMaybe currentModule qual) ct ty tag (codegenExpr env <<< snd <$> fields)
    PrimOp op ->
      codegenPrimOp env op
    PrimEffect _ ->
      codegenEffectBlock env tcoExpr
    PrimUndefined ->
      JsUndefined
    Fail _ ->
      JsRuntimeCall RN.failHelper []
    Branch _ _ ->
      codegenPureBlock env tcoExpr
    LetRec _ _ _ ->
      codegenPureBlock env tcoExpr
    Let _ _ _ _ ->
      codegenPureBlock env tcoExpr
    EffectBind _ _ _ _ ->
      codegenEffectBlock env tcoExpr
    EffectPure _ ->
      codegenEffectBlock env tcoExpr
    EffectDefer _ ->
      codegenEffectBlock env tcoExpr
    Typed _ a ->
      codegenExpr env a

codegenPureBlock :: CodegenEnv -> TcoExpr -> JsExpr
codegenPureBlock env a = JsCall (JsArrow [] (codegenBlockStatements pureMode env a)) []

codegenEffectBlock :: CodegenEnv -> TcoExpr -> JsExpr
codegenEffectBlock env = JsArrow [] <<< codegenBlockStatements effectMode env

codegenBlockStatements :: BlockMode -> CodegenEnv -> TcoExpr -> Array JsStmt
codegenBlockStatements = go []
  where
  go acc mode env@(CodegenEnv { currentModule }) tcoExpr@(TcoExpr (TcoAnalysis analysis) expr) =
    case expr of
      LetRec lvl bindings body
        | Just tco <- toTcoBindings analysis.role bindings ->
            let
              locals = flip Tuple lvl <<< Just <<< _.name <$> tco
              tcoRefs = uncurry TcoLocal <$> locals
              { value: tcoNames, accum: env' } = freshNames RefStrict env locals
              Tuple tcoIdent env'' = case NonEmptyArray.toArray tcoNames of
                [ single ] -> Tuple single env'
                _ -> freshName RefStrict (Just (asTcoMutualIdent (_.name <$> tco))) lvl env'
            in
              if isTcoJoin mode.tcoScope analysis.role then
                let
                  mode' = pushTcoScope (Tuple tcoIdent tcoRefs) mode
                  stmts = codegenTcoMutualLoopBindings mode' env'' tcoIdent
                    (NonEmptyArray.zip tcoNames tco)
                in
                  go (acc <> stmts) (foldr pushTcoJoin mode locals) env'' body
              else
                let
                  mode' = pushTcoScope (Tuple tcoIdent tcoRefs) (noTco mode)
                  stmts = codegenTcoMutualLoopBindings mode' env'' tcoIdent
                    (NonEmptyArray.zip tcoNames tco)
                in
                  go (acc <> stmts) mode env'' body
        | otherwise ->
            let
              group = NonEmptyArray.toArray (flip CodegenLocal lvl <<< Just <<< fst <$> bindings)
              lazyBindings = NonEmptyArray.partition (isLazyBinding currentModule group) bindings
              result1 = freshBindingGroup RefLazy lvl env lazyBindings.no
              result2 = freshBindingGroup RefStrict lvl result1.accum lazyBindings.yes
              stmts = fold
                [ codegenBindings result2.accum result2.value
                , codegenLazyBindings result2.accum result1.value
                , codegenLazyInits (fst <$> result1.value)
                ]
            in
              go (acc <> stmts) mode (foldr strictCodegenRef result2.accum group) body
      Let ident lvl binding body
        | Just tco <- toTcoJoin mode.tcoScope analysis.role binding ->
            let
              Tuple tcoIdent env' = freshName RefStrict ident lvl env
              stmt = codegenTcoJoinBinding mode env tcoIdent tco
            in
              go (Array.snoc acc stmt) (pushTcoJoin (Tuple ident lvl) mode) env' body
        | mode.effect
        , TcoExpr a1 (EffectBind ident2 lvl2 (TcoExpr _ (Local ident3 lvl3)) next) <- body
        , ident == ident3 && lvl == lvl3
        , totalUsagesOf (TcoLocal ident lvl) (tcoAnalysisOf body) == 1 ->
            go acc mode env (TcoExpr a1 (EffectBind ident2 lvl2 binding next))
        | otherwise ->
            let
              Tuple ident' env' = freshName RefStrict ident lvl env
              stmt = jsConst (JsUserIdent ident') (codegenExpr env binding)
            in
              go (Array.snoc acc stmt) mode env' body
      Branch bs def ->
        acc <> codegenBlockBranches mode env bs def
      EffectBind ident lvl (TcoExpr _ (PrimEffect (EffectRefNew val))) body
        | mode.effect && canUnboxRef (TcoLocal ident lvl) (tcoAnalysisOf body) ->
            let
              Tuple ident' env' = freshName RefStrict ident lvl env
              envUnboxed = markUnboxed (CodegenLocal ident lvl) ident' env'
              stmt = JsLet
                (NonEmptyArray.singleton (Tuple (JsUserIdent ident') (Just (codegenExpr env val))))
            in
              go (Array.snoc acc stmt) mode envUnboxed body
      EffectBind ident lvl eff body
        | mode.effect && totalUsagesOf (TcoLocal ident lvl) (tcoAnalysisOf body) == 0 ->
            case eff of
              TcoExpr _ (Branch bs def) ->
                let
                  stmts = codegenBlockBranches (mode { return = Discard }) env bs def
                in
                  go (acc <> stmts) mode env body
              _ ->
                go (Array.snoc acc (JsExprStmt (codegenBindEffect env eff))) mode env body
      EffectBind ident lvl eff body
        | mode.effect ->
            let
              Tuple newIdent env' = freshName RefStrict ident lvl env
              stmt = jsConst (JsUserIdent newIdent) (codegenBindEffect env eff)
            in
              go (Array.snoc acc stmt) mode env' body
      EffectPure expr'
        | mode.effect ->
            acc <> codegenBlockReturn (mode { effect = false }) env expr'
      EffectDefer expr'
        | mode.effect ->
            go acc mode env expr'
      App (TcoExpr _ (Local ident lvl)) bs
        | Just tco <- Tco.popTcoScope (TcoLocal ident lvl) mode.tcoScope ->
            acc <> codegenTcoJump mode tco (codegenExpr env <$> NonEmptyArray.toArray bs)
        | Set.member (Tuple ident lvl) mode.tcoJoins ->
            acc <> codegenTcoJoin mode (codegenExpr env tcoExpr)
      App (TcoExpr _ (Var qual)) bs
        | Just tco <- Tco.popTcoScope (TcoTopLevel qual) mode.tcoScope ->
            acc <> codegenTcoJump mode tco (codegenExpr env <$> NonEmptyArray.toArray bs)
      UncurriedApp (TcoExpr _ (Local ident lvl)) _
        | Set.member (Tuple ident lvl) mode.tcoJoins ->
            acc <> codegenTcoJoin mode (codegenExpr env tcoExpr)
      Fail _ ->
        Array.snoc acc (JsExprStmt (codegenExpr env tcoExpr))
      _ ->
        acc <> codegenBlockReturn mode env tcoExpr

markUnboxed :: CodegenRef -> Ident -> CodegenEnv -> CodegenEnv
markUnboxed ref ident (CodegenEnv env) =
  CodegenEnv env { names = Map.insert ref (Tuple ident RefUnboxed) env.names }

codegenBindings :: CodegenEnv -> Array (Tuple Ident TcoExpr) -> Array JsStmt
codegenBindings env@(CodegenEnv { options }) =
  map
    (\(Tuple ident expr) -> jsConst (JsUserIdent ident) (maybePure options (codegenExpr env expr)))

maybePure :: CodegenOptions -> JsExpr -> JsExpr
maybePure opts expr =
  if opts.pureAnnotations && isPureCall expr then JsPure expr else expr
  where
  isPureCall = case _ of
    JsCall _ _ -> true
    _ -> false

codegenLazyBindings :: CodegenEnv -> Array (Tuple Ident TcoExpr) -> Array JsStmt
codegenLazyBindings env =
  map
    ( \(Tuple ident expr) ->
        jsConst (asLazyIdent ident)
          ( JsRuntimeCall RN.bindingHelper
              [ JsString (unwrap ident)
              , JsArrow [] [ JsReturn (Just (codegenExpr env expr)) ]
              ]
          )
    )

codegenLazyInits :: Array Ident -> Array JsStmt
codegenLazyInits =
  map (\id -> jsConst (JsUserIdent id) (JsCall (JsVar (Qualified Nothing (asLazyIdent id))) []))

codegenBlockReturn :: BlockMode -> CodegenEnv -> TcoExpr -> Array JsStmt
codegenBlockReturn mode env tcoExpr
  | Just tco <- Tco.unwindTcoScope mode.tcoScope =
      codegenTcoReturn mode tco (codegenExpr env tcoExpr)
  | mode.effect =
      let
        expr = codegenBindEffect env tcoExpr
      in
        case mode.return of
          Continue -> [ JsExprStmt expr, JsContinue ]
          Discard -> [ JsExprStmt expr ]
          Return -> [ JsReturn (Just expr) ]
  | otherwise =
      case mode.return of
        Continue -> [ JsContinue ]
        Discard -> []
        Return -> [ JsReturn (Just (codegenExpr env tcoExpr)) ]

codegenBlockBranches
  :: BlockMode -> CodegenEnv -> NonEmptyArray (Pair TcoExpr) -> TcoExpr -> Array JsStmt
codegenBlockBranches mode env bs def = case mode.return of
  Discard ->
    foldr
      (\p rest -> [ uncurry (\c t -> JsIf c t rest) (go p) ])
      (codegenBlockStatements mode env def)
      bs
  _ ->
    NonEmptyArray.toArray ((\p -> let Tuple c t = go p in JsIf c t []) <$> bs)
      <> codegenBlockStatements mode env def
  where
  go (Pair a b@(TcoExpr _ b')) = case b' of
    Branch next nextDef ->
      Tuple (codegenExpr env a) (codegenBlockBranches mode env next nextDef)
    _ ->
      Tuple (codegenExpr env a) (codegenBlockStatements mode env b)

codegenBindEffect :: CodegenEnv -> TcoExpr -> JsExpr
codegenBindEffect env tcoExpr@(TcoExpr _ expr) = case expr of
  PrimEffect a ->
    codegenPrimEffect env a
  Branch _ _ ->
    JsCall (JsArrow [] (codegenBlockStatements effectMode env tcoExpr)) []
  UncurriedEffectApp a bs ->
    case a of
      TcoExpr _ (Var qual)
        | Just expr' <- inlineApp env qual (InlineEffectApp bs) ->
            expr'
      _ ->
        JsCall (codegenExpr env a) (JsArrayVal <<< codegenExpr env <$> bs)
  _ ->
    JsCall (codegenExpr env tcoExpr) []

codegenPrimEffect :: CodegenEnv -> BackendEffect TcoExpr -> JsExpr
codegenPrimEffect env@(CodegenEnv { names }) = case _ of
  EffectRefNew a ->
    JsObject [ JsObjProp "value" (codegenExpr env a) ]
  EffectRefRead a@(TcoExpr _ (Local ident lvl))
    | Just (Tuple _ RefUnboxed) <- Map.lookup (CodegenLocal ident lvl) names ->
        codegenExpr env a
  EffectRefRead a ->
    JsProp (codegenExpr env a) "value"
  EffectRefWrite a@(TcoExpr _ (Local ident lvl)) b
    | Just (Tuple _ RefUnboxed) <- Map.lookup (CodegenLocal ident lvl) names ->
        JsAssign (codegenExpr env a) (codegenExpr env b)
  EffectRefWrite a b ->
    JsAssign (JsProp (codegenExpr env a) "value") (codegenExpr env b)

codegenTcoJoinBinding :: BlockMode -> CodegenEnv -> Ident -> TcoJoin -> JsStmt
codegenTcoJoinBinding mode env tcoIdent tco =
  let
    result = freshNames RefStrict env tco.arguments
    fn = if tco.curried then jsCurriedFunction else JsArrow
  in
    jsConst (JsUserIdent tcoIdent)
      ( fn (JsUserIdent <$> result.value)
          (codegenBlockStatements (mode { tco = false }) result.accum tco.body)
      )

codegenTcoMutualLoopBindings
  :: BlockMode -> CodegenEnv -> Ident -> NonEmptyArray (Tuple Ident TcoBinding) -> Array JsStmt
codegenTcoMutualLoopBindings mode env tcoIdent bindings = case NonEmptyArray.toArray bindings of
  [ Tuple ident tco ] ->
    [ codegenTcoLoopBinding mode env ident tco ]
  bindings' ->
    let
      maxArgs = maximum (NonEmptyArray.length <<< _.arguments <<< snd <$> bindings)
      argIdents = flip asTcoArgIdent tcoIdent <$> NonEmptyArray.range 0 (maxArgs - 1)
      branchIdent = asTcoBranchIdent tcoIdent
      dispatcher =
        Tuple (JsUserIdent tcoIdent) $
          codegenMutualTcoFunction tcoIdent (NonEmptyArray.cons branchIdent argIdents)
            ( mapWithIndex
                ( \ix (Tuple _ tco) ->
                    let
                      { value: argNames, accum: env' } = freshNames RefStrict env tco.arguments
                      cond = JsBinary JsEq (JsVar (Qualified Nothing branchIdent)) (JsInt ix)
                      head =
                        JsConst $ NonEmptyArray.zipWith
                          (\arg var -> Tuple (JsUserIdent var) (JsVar (Qualified Nothing arg)))
                          argIdents
                          argNames
                      body = codegenBlockStatements (mode { tco = true }) env' tco.body
                    in
                      JsIf cond (Array.cons head body) []
                )
                bindings'
            )
      wrappers =
        mapWithIndex
          ( \ix (Tuple ident { arguments: args }) ->
              let
                { value: idents } = freshNames RefStrict env args
              in
                Tuple (JsUserIdent ident) $
                  jsCurriedFunction (JsUserIdent <$> NonEmptyArray.toArray idents)
                    [ JsReturn $ Just $
                        JsCall (JsVar (Qualified Nothing (JsUserIdent tcoIdent)))
                          ( Array.cons (JsArrayVal (JsInt ix))
                              ( JsArrayVal <<< JsVar <<< Qualified Nothing <<< JsUserIdent <$>
                                  NonEmptyArray.toArray idents
                              )
                          )
                    ]
          )
          bindings'
    in
      [ JsConst (NonEmptyArray.cons' dispatcher wrappers) ]

codegenTcoLoopBinding :: BlockMode -> CodegenEnv -> Ident -> TcoBinding -> JsStmt
codegenTcoLoopBinding mode env tcoIdent tco =
  let
    { value: argNames, accum: env' } = freshNames RefStrict env tco.arguments
    argIdents = mapWithIndex (Tuple <<< flip asTcoArgIdent tcoIdent) argNames
    head = JsConst
      ((\(Tuple arg var) -> Tuple (JsUserIdent var) (JsVar (Qualified Nothing arg))) <$> argIdents)
  in
    jsConst (JsUserIdent tcoIdent) $
      codegenTcoFunction tcoIdent (fst <$> argIdents)
        (Array.cons head (codegenBlockStatements (mode { tco = true }) env' tco.body))

codegenMutualTcoFunction :: Ident -> NonEmptyArray JsIdent -> Array JsStmt -> JsExpr
codegenMutualTcoFunction tcoIdent args body =
  JsArrow (asTcoCopyIdent <$> NonEmptyArray.toArray args)
    (codegenTcoFunctionBody tcoIdent args body)

codegenTcoFunction :: Ident -> NonEmptyArray JsIdent -> Array JsStmt -> JsExpr
codegenTcoFunction tcoIdent args body =
  jsCurriedFunction (asTcoCopyIdent <$> NonEmptyArray.toArray args)
    (codegenTcoFunctionBody tcoIdent args body)

codegenTcoFunctionBody :: Ident -> NonEmptyArray JsIdent -> Array JsStmt -> Array JsStmt
codegenTcoFunctionBody tcoIdent args body =
  [ JsLet
      ( NonEmptyArray.appendArray bindings
          [ Tuple (asTcoLoopIdent tcoIdent) (Just (JsBool true))
          , Tuple (asTcoReturnIdent tcoIdent) Nothing
          ]
      )
  , JsWhile (JsVar (Qualified Nothing (asTcoLoopIdent tcoIdent))) body
  , JsReturn (Just (JsVar (Qualified Nothing (asTcoReturnIdent tcoIdent))))
  ]
  where
  bindings = (\arg -> Tuple arg (Just (JsVar (Qualified Nothing (asTcoCopyIdent arg))))) <$> args

codegenTcoApp :: TcoPop -> Array JsExpr -> Array JsStmt
codegenTcoApp pop args =
  fold
    [ Monoid.guard (NonEmptyArray.length pop.group > 1)
        [ jsAssignStmt (asTcoBranchIdent pop.ident) (JsInt pop.index) ]
    , mapWithIndex (\ix e -> jsAssignStmt (asTcoArgIdent ix pop.ident) e) args
    ]

codegenTcoReturn :: BlockMode -> Tuple Ident (List Ident) -> JsExpr -> Array JsStmt
codegenTcoReturn mode (Tuple tcoIdent stk) expr =
  [ JsExprStmt
      ( foldr (\id rhs -> JsAssign (JsVar (Qualified Nothing (asTcoLoopIdent id))) rhs)
          (JsBool false)
          (List.Cons tcoIdent stk)
      )
  , jsAssignStmt (asTcoReturnIdent tcoIdent) expr
  , if mode.tco then JsContinue else JsReturn Nothing
  ]

codegenTcoJump :: BlockMode -> TcoPop -> Array JsExpr -> Array JsStmt
codegenTcoJump mode pop args =
  stkStatements
    <> codegenTcoApp pop args
    <> [ if mode.tco then JsContinue else JsReturn Nothing ]
  where
  stkStatements
    | List.null pop.stack = []
    | otherwise =
        [ JsExprStmt
            ( foldr (\id rhs -> JsAssign (JsVar (Qualified Nothing (asTcoLoopIdent id))) rhs)
                (JsBool false)
                pop.stack
            )
        ]

codegenTcoJoin :: BlockMode -> JsExpr -> Array JsStmt
codegenTcoJoin mode expr =
  [ JsExprStmt expr
  , if mode.tco then JsContinue else JsReturn Nothing
  ]

codegenLit :: CodegenEnv -> Literal TcoExpr -> JsExpr
codegenLit env = case _ of
  LitInt n -> JsInt n
  LitNumber n -> JsNumber n
  LitString str -> JsString str
  LitChar ch -> JsString (SCU.singleton ch)
  LitBoolean bool -> JsBool bool
  LitArray as -> JsArray (JsArrayVal <<< codegenExpr env <$> as)
  LitRecord props -> JsObject ((\(Prop k v) -> JsObjProp k (codegenExpr env v)) <$> props)

codegenCtor
  :: CodegenEnv -> ModuleName -> ConstructorType -> ProperName -> Ident -> Array JsExpr -> JsExpr
codegenCtor env@(CodegenEnv { currentModule, options }) mod ct name tag values = case ct of
  SumType ->
    let
      info = lookupCtorInfo env (Qualified (Just mod) tag)
    in
      if info.size == 0 then
        codegenTagInt options tag info.tag
      else
        JsCall ctorName (Array.cons (JsArrayVal (codegenTagInt options tag info.tag)) ctorValues)
  ProductType ->
    JsCall ctorName ctorValues
  where
  ctorName = JsVar (Qualified ctorModule (asCtorIdent name))
  ctorModule = if mod == currentModule then Nothing else Just mod
  ctorValues = JsArrayVal <$> values

codegenTag :: CodegenOptions -> Ident -> CtorMeta -> JsExpr
codegenTag opts ident { tag } = codegenTagInt opts ident tag

codegenTagInt :: CodegenOptions -> Ident -> Int -> JsExpr
codegenTagInt opts (Ident ctor) tag
  | opts.intTags = JsComment ctor (JsInt tag)
  | otherwise = JsString ctor

codegenName :: CodegenName -> JsExpr
codegenName (Tuple ident refType) = case refType of
  RefStrict -> JsVar (Qualified Nothing (JsUserIdent ident))
  RefUnboxed -> JsVar (Qualified Nothing (JsUserIdent ident))
  RefLazy -> JsCall (JsVar (Qualified Nothing (asLazyIdent ident))) []

codegenPrimOp :: CodegenEnv -> BackendOperator TcoExpr -> JsExpr
codegenPrimOp env@(CodegenEnv { options }) = case _ of
  Op1 op a ->
    let
      expr = codegenExpr env a
    in
      case op of
        OpBooleanNot -> JsUnary JsNot expr
        OpIntBitNot -> JsUnary JsBitNot expr
        OpIntNegate -> JsBinary JsBitOr (JsUnary JsNegate expr) (JsInt 0)
        OpNumberNegate -> JsUnary JsNegate expr
        OpArrayLength -> JsProp expr "length"
        OpIsTag qual@(Qualified _ tag) ->
          case lookupCtorInfo env qual of
            { size, tag: tagInt }
              | size == 0 ->
                  JsBinary JsEq expr (codegenTagInt options tag tagInt)
              | otherwise ->
                  JsBinary JsEq (JsProp expr "tag") (codegenTagInt options tag tagInt)
  Op2 op a b ->
    let
      e1 = codegenExpr env a
      e2 = codegenExpr env b
    in
      case op of
        OpArrayIndex -> JsIndex e1 e2
        OpBooleanAnd -> JsBinary JsAnd e1 e2
        OpBooleanOr -> JsBinary JsOr e1 e2
        OpBooleanOrd ord -> JsBinary (ordOp ord) e1 e2
        OpCharOrd ord -> JsBinary (ordOp ord) e1 e2
        OpIntBitAnd -> JsBinary JsBitAnd e1 e2
        OpIntBitOr -> JsBinary JsBitOr e1 e2
        OpIntBitShiftLeft -> JsBinary JsShl e1 e2
        OpIntBitShiftRight -> JsBinary JsShr e1 e2
        OpIntBitZeroFillShiftRight -> JsBinary JsZshr e1 e2
        OpIntBitXor -> JsBinary JsBitXor e1 e2
        OpIntNum num -> case num of
          OpDivide -> JsRuntimeCall RN.intDivHelper [ e1, e2 ]
          OpMod -> JsRuntimeCall RN.intModHelper [ e1, e2 ]
          _ -> JsBinary JsBitOr (JsBinary (numOp num) e1 e2) (JsInt 0)
        OpIntOrd ord -> JsBinary (ordOp ord) e1 e2
        OpNumberNum num -> JsBinary (numOp num) e1 e2
        OpNumberOrd ord -> JsBinary (ordOp ord) e1 e2
        OpStringAppend -> JsBinary JsAdd e1 e2
        OpStringOrd ord -> JsBinary (ordOp ord) e1 e2
  where
  ordOp = case _ of
    OpEq -> JsEq
    OpNotEq -> JsNotEq
    OpGt -> JsGt
    OpGte -> JsGte
    OpLt -> JsLt
    OpLte -> JsLte

  numOp = case _ of
    OpAdd -> JsAdd
    OpDivide -> JsDiv
    OpMultiply -> JsMul
    OpSubtract -> JsSub
    OpMod -> JsRem

codegenCtorForType :: CodegenOptions -> ProperName -> DataTypeMeta -> JsStmt
codegenCtorForType opts name meta =
  let
    fieldArgs
      | meta.size > 0 =
          JsGenIdent <<< append "_" <<< show <$> Array.range 1 meta.size
      | otherwise = []
    fieldProp ident = JsObjProp (identToString ident) (JsVar (Qualified Nothing ident))
  in
    case Map.toUnfoldable meta.constructors of
      [ Tuple ctor ctorMeta ] ->
        let
          props
            | opts.intTags = fieldProp <$> fieldArgs
            | otherwise = Array.cons (JsObjProp "tag" (codegenTag opts ctor ctorMeta))
                (fieldProp <$> fieldArgs)
        in
          jsConst (asCtorIdent name) (JsArrow fieldArgs [ JsReturn (Just (JsObject props)) ])
      _ ->
        let
          tagIdent = JsGenIdent "tag"
          args = Array.cons tagIdent fieldArgs
          value
            | meta.size == 0 = JsVar (Qualified Nothing tagIdent)
            | otherwise = JsObject (fieldProp <$> args)
        in
          jsConst (asCtorIdent name) (JsArrow args [ JsReturn (Just value) ])

-- | Direct JS inlining of core ST/Effect/Array/Object primitives.
-- | Uses zero-allocation native `for` loops (instead of generator/iterator
-- | protocols) and `.slice()`/`.concat()` (instead of spread allocations).
inlineApp :: CodegenEnv -> Qualified Ident -> InlineSpine TcoExpr -> Maybe JsExpr
inlineApp env (Qualified (Just (ModuleName mn)) (Ident fn)) spine = case mn, fn, spine of
  "Control.Monad.ST.Internal", "run", InlineApp [ eff ] ->
    Just (JsCall (codegenExpr env eff) [])
  "Control.Monad.ST.Internal", "for", InlineApp [ lo, hi, TcoExpr _ (Abs args body) ] ->
    inlineForRange env lo hi args body
  "Effect", "forE", InlineApp [ lo, hi, TcoExpr _ (Abs args body) ] ->
    inlineForRange env lo hi args body
  "Control.Monad.ST.Internal", "foreach", InlineApp [ arr, TcoExpr _ (Abs args body) ] ->
    inlineForeach env arr args body
  "Effect", "foreachE", InlineApp [ arr, TcoExpr _ (Abs args body) ] ->
    inlineForeach env arr args body
  "Control.Monad.ST.Internal", "while", InlineApp [ cond, body ] ->
    Just $ JsArrow []
      [ JsWhile (JsCall (codegenExpr env cond) []) (codegenBlockStatements effectLoopMode env body)
      ]
  "Effect", "whileE", InlineApp [ cond, body ] ->
    Just $ JsArrow []
      [ JsWhile (JsCall (codegenExpr env cond) []) (codegenBlockStatements effectLoopMode env body)
      ]
  "Effect.Unsafe", "unsafePerformEffect", InlineApp [ eff ] ->
    Just (JsCall (codegenExpr env eff) [])
  "Data.Array.ST", "new", InlineApp [] ->
    Just (JsArrow [] [ JsReturn (Just (JsArray [])) ])
  "Data.Array.ST", "freezeImpl", InlineEffectApp [ a ] ->
    Just (JsCall (JsProp (codegenExpr env a) "slice") [])
  "Data.Array.ST", "thawImpl", InlineEffectApp [ a ] ->
    Just (JsCall (JsProp (codegenExpr env a) "slice") [])
  "Data.Array.ST", "unsafeThawImpl", InlineEffectApp [ TcoExpr _ (Lit (LitArray arr)) ] ->
    Just (JsArray (JsArrayVal <<< codegenExpr env <$> arr))
  "Data.Array.ST", "pushImpl", InlineEffectApp [ val, arr ] ->
    Just (JsCall (JsProp (codegenExpr env arr) "push") [ JsArrayVal (codegenExpr env val) ])
  "Data.Array.ST", "pushAll", InlineApp [ vals, arr ] ->
    Just (inlineArrayMutAll env "push" true vals arr)
  "Data.Array.ST", "pushAllImpl", InlineEffectApp [ vals, arr ] ->
    Just (inlineArrayMutAll env "push" false vals arr)
  "Data.Array.ST", "unshiftAll", InlineApp [ vals, arr ] ->
    Just (inlineArrayMutAll env "unshift" true vals arr)
  "Data.Array.ST", "unshiftAllImpl", InlineEffectApp [ vals, arr ] ->
    Just (inlineArrayMutAll env "unshift" false vals arr)
  "Data.Semigroup", "concatArray", InlineApp [ a, b ] ->
    Just (JsCall (JsProp (codegenExpr env a) "concat") [ JsArrayVal (codegenExpr env b) ])
  "Foreign.Object", "_copyST", InlineApp [ obj ] ->
    Just (JsArrow [] [ JsReturn (Just (JsObject [ JsObjSpread (codegenExpr env obj) ])) ])
  "Foreign.Object", "keys", InlineApp [ obj ] ->
    Just (JsCall (JsProp (JsGlobal "Object") "keys") [ JsArrayVal (codegenExpr env obj) ])
  "Foreign.Object", "member", InlineApp [ k, obj ] ->
    Just
      ( JsCall (JsProp (JsGlobal "Object") "hasOwn")
          [ JsArrayVal (codegenExpr env obj), JsArrayVal (codegenExpr env k) ]
      )
  "Foreign.Object", "runST", InlineApp [ eff ] ->
    Just (JsCall (codegenExpr env eff) [])
  "Foreign.Object.ST", "new", InlineApp [] ->
    Just (JsArrow [] [ JsReturn (Just (JsObject [])) ])
  "Foreign.Object.ST", "delete", InlineApp [ TcoExpr _ (Lit (LitString k)), obj ] ->
    Just (JsArrow [] [ JsReturn (Just (JsUnary JsDelete (JsProp (codegenExpr env obj) k))) ])
  "Foreign.Object.ST", "delete", InlineApp [ k, obj ] ->
    Just
      ( JsArrow []
          [ JsReturn (Just (JsUnary JsDelete (JsIndex (codegenExpr env obj) (codegenExpr env k)))) ]
      )
  "Foreign.Object.ST", "poke", InlineApp [ TcoExpr _ (Lit (LitString k)), v, obj ] ->
    Just
      ( JsArrow []
          [ JsReturn (Just (JsAssign (JsProp (codegenExpr env obj) k) (codegenExpr env v))) ]
      )
  "Foreign.Object.ST", "poke", InlineApp [ k, v, obj ] ->
    Just
      ( JsArrow []
          [ JsReturn
              ( Just
                  (JsAssign (JsIndex (codegenExpr env obj) (codegenExpr env k)) (codegenExpr env v))
              )
          ]
      )
  "Foreign.Object.Unsafe", "unsafeIndex", InlineApp [ obj, TcoExpr _ (Lit (LitString k)) ] ->
    Just (JsProp (codegenExpr env obj) k)
  "Foreign.Object.Unsafe", "unsafeIndex", InlineApp [ obj, k ] ->
    Just (JsIndex (codegenExpr env obj) (codegenExpr env k))
  "Record.Unsafe.Union", "unsafeUnionFn", InlineApp [ lhs, TcoExpr _ (Lit (LitRecord props)) ] ->
    Just $ JsObject $ Array.snoc
      ((\(Prop k v) -> JsObjProp k (codegenExpr env v)) <$> props)
      (JsObjSpread (codegenExpr env lhs))
  "Record.Unsafe.Union", "unsafeUnionFn", InlineApp [ TcoExpr _ (Lit (LitRecord props)), rhs ] ->
    Just $ JsObject $ Array.cons
      (JsObjSpread (codegenExpr env rhs))
      ((\(Prop k v) -> JsObjProp k (codegenExpr env v)) <$> props)
  _, _, _ ->
    Nothing
inlineApp _ _ _ = Nothing

inlineForRange
  :: CodegenEnv
  -> TcoExpr
  -> TcoExpr
  -> NonEmptyArray (Tuple (Maybe Ident) Level)
  -> TcoExpr
  -> Maybe JsExpr
inlineForRange env lo hi args body = case NonEmptyArray.toArray args of
  [ Tuple ident lvl ] ->
    let
      Tuple iterIdent env1 = freshName RefStrict ident lvl env
      Tuple endIdent env2 = genFresh "end" env1
      iterJs = JsUserIdent iterIdent
      iterVar = JsVar (Qualified Nothing iterJs)
      endVar = JsVar (Qualified Nothing endIdent)
      loopBody = codegenBlockStatements effectLoopMode env2 body
    in
      Just $ JsArrow []
        [ JsFor
            { initIdent: iterJs
            , initExpr: codegenExpr env lo
            , endIdent: Just (Tuple endIdent (codegenExpr env hi))
            , cond: JsBinary JsLt iterVar endVar
            , step: JsAssign iterVar (JsBinary JsBitOr (JsBinary JsAdd iterVar (JsInt 1)) (JsInt 0))
            , body: loopBody
            }
        ]
  _ -> Nothing

inlineForeach
  :: CodegenEnv
  -> TcoExpr
  -> NonEmptyArray (Tuple (Maybe Ident) Level)
  -> TcoExpr
  -> Maybe JsExpr
inlineForeach env arr args body = case NonEmptyArray.toArray args of
  [ Tuple ident lvl ] ->
    let
      Tuple elemIdent env1 = freshName RefStrict ident lvl env
      Tuple arrIdent env2 = genFresh "arr" env1
      Tuple idxIdent env3 = genFresh "i" env2
      Tuple lenIdent env4 = genFresh "len" env3
      arrVar = JsVar (Qualified Nothing arrIdent)
      idxVar = JsVar (Qualified Nothing idxIdent)
      lenVar = JsVar (Qualified Nothing lenIdent)
      elemBind = jsConst (JsUserIdent elemIdent) (JsIndex arrVar idxVar)
      loopBody = Array.cons elemBind (codegenBlockStatements effectLoopMode env4 body)
    in
      Just $ JsArrow []
        [ jsConst arrIdent (codegenExpr env arr)
        , JsFor
            { initIdent: idxIdent
            , initExpr: JsInt 0
            , endIdent: Just (Tuple lenIdent (JsProp arrVar "length"))
            , cond: JsBinary JsLt idxVar lenVar
            , step: JsAssign idxVar (JsBinary JsAdd idxVar (JsInt 1))
            , body: loopBody
            }
        ]
  _ -> Nothing

inlineArrayMutAll :: CodegenEnv -> String -> Boolean -> TcoExpr -> TcoExpr -> JsExpr
inlineArrayMutAll env method wrapThunk vals arr =
  let
    callArgs = case vals of
      TcoExpr _ (Lit (LitArray xs)) -> JsArrayVal <<< codegenExpr env <$> xs
      _ -> [ JsArraySpread (codegenExpr env vals) ]
    callExpr = JsCall (JsProp (codegenExpr env arr) method) callArgs
  in
    if wrapThunk then JsArrow [] [ JsReturn (Just callExpr) ] else callExpr

jsConst :: JsIdent -> JsExpr -> JsStmt
jsConst ident expr = JsConst (NonEmptyArray.singleton (Tuple ident expr))

jsAssignStmt :: JsIdent -> JsExpr -> JsStmt
jsAssignStmt ident expr = JsExprStmt (JsAssign (JsVar (Qualified Nothing ident)) expr)

jsCurriedFunction :: Array JsIdent -> Array JsStmt -> JsExpr
jsCurriedFunction args body = case Array.unsnoc args of
  Nothing -> JsArrow [] body
  Just { init, last } ->
    foldr (\arg inner -> JsArrow [ arg ] [ JsReturn (Just inner) ]) (JsArrow [ last ] body) init

asTcoLoopIdent :: Ident -> JsIdent
asTcoLoopIdent ident = JsSuffixedIdent ident "c"

asTcoReturnIdent :: Ident -> JsIdent
asTcoReturnIdent ident = JsSuffixedIdent ident "r"

asTcoBranchIdent :: Ident -> JsIdent
asTcoBranchIdent ident = JsSuffixedIdent ident "b"

asTcoArgIdent :: Int -> Ident -> JsIdent
asTcoArgIdent ix ident = JsSuffixedIdent ident ("a" <> show ix)

asTcoCopyIdent :: JsIdent -> JsIdent
asTcoCopyIdent = case _ of
  JsUserIdent ident -> JsSuffixedIdent ident "copy"
  JsSuffixedIdent ident s -> JsSuffixedIdent ident (s <> "$copy")
  JsGenIdent s -> JsGenIdent (s <> "$copy")

asTcoMutualIdent :: NonEmptyArray Ident -> Ident
asTcoMutualIdent idents = case NonEmptyArray.toArray idents of
  [ ident ] -> ident
  _ -> Ident ("$" <> foldMap (escapeIdent <<< String.take 5 <<< unwrap) idents)

asLazyIdent :: Ident -> JsIdent
asLazyIdent ident = JsSuffixedIdent ident "lazy"

asCtorIdent :: ProperName -> JsIdent
asCtorIdent (ProperName name) = JsGenIdent ("$" <> escapeIdent name)

localIdent :: Maybe Ident -> Level -> Ident
localIdent mb (Level lvl) = case mb of
  Just (Ident a) -> Ident (a <> "$" <> show lvl)
  Nothing -> Ident ("$" <> show lvl)

isLazyBinding :: ModuleName -> Array CodegenRef -> Tuple Ident TcoExpr -> Boolean
isLazyBinding currentModule group (Tuple _ tcoExpr) = go tcoExpr
  where
  go (TcoExpr _ expr) = case expr of
    Abs _ _ -> true
    UncurriedAbs _ _ -> true
    UncurriedEffectAbs _ _ -> true
    CtorDef _ _ _ _ -> true
    EffectBind _ _ _ _ -> true
    EffectPure _ -> true
    EffectDefer _ -> true
    Var (Qualified (Just mn) ident) | mn == currentModule ->
      not (Array.elem (CodegenTopLevel ident) group)
    Var _ -> true
    Local ident lvl -> not (Array.elem (CodegenLocal ident lvl) group)
    Lit lit -> all go lit
    Accessor a _ -> go a
    Update a b -> go a && all (go <<< propValue) b
    CtorSaturated _ _ _ _ vals -> all (go <<< snd) vals
    PrimOp op -> all go op
    Fail _ -> false
    PrimEffect _ -> false
    PrimUndefined -> false
    LetRec _ _ _ -> false
    Let _ _ _ _ -> false
    Branch _ _ -> false
    TypeApp _ _ -> false
    App _ _ -> false
    UncurriedApp _ _ -> false
    UncurriedEffectApp _ _ -> false
    Typed _ a -> go a

lookupCtorInfo :: CodegenEnv -> Qualified Ident -> CtorInfo
lookupCtorInfo (CodegenEnv env) qual = case Map.lookup qual env.ctorMeta of
  Just info -> info
  Nothing ->
    unsafeCrashWith $ "Constructor meta not found: "
      <> foldMap unwrap (qualifiedModuleName qual)
      <> "."
      <> unwrap (unQualified qual)

totalUsagesOf :: TcoRef -> TcoAnalysis -> Int
totalUsagesOf ref (TcoAnalysis { usages }) = case Map.lookup ref usages of
  Just (TcoUsage { total }) -> total
  _ -> 0

canUnboxRef :: TcoRef -> TcoAnalysis -> Boolean
canUnboxRef ref (TcoAnalysis { usages }) = case Map.lookup ref usages of
  Just (TcoUsage { total, readWrite }) -> total == readWrite
  Nothing -> false
