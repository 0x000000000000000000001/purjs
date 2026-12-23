-- | Convert an optimized PBO BackendModule into a Purjs JsModule AST.
-- | Supports single/mutual TCO loops, unboxed local ST/Effect refs, lazy
-- | recursive bindings, direct native JS for-loops (zero generator/iterator
-- | allocations), integer enum tags, and monomorphic constructor factories.
module Purjs.CodeGen.Convert
  ( CodegenOptions
  , CtorInfo
  , CtorMetaMap
  , FnConv(..)
  , FnArityMap
  , CodegenResult
  , defaultCodegenOptions
  , extractModuleCtors
  , codegenModule
  ) where

import Prelude

import Control.Alternative (guard)
import Data.Array as Array
import Data.Array.NonEmpty (NonEmptyArray)
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, any, fold, foldMap, foldl, foldr)
import Data.FunctorWithIndex (mapWithIndex)
import Data.Int.Bits as Bits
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
import Purjs.CodeGen.ArrayLoops as ArrayLoops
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
import Purjs.JsPass.Pipeline as JsPass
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
  , ExprType(Record, Row)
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
  , devMode :: Boolean
  , privateNames :: Set Ident
  }

defaultCodegenOptions :: CodegenOptions
defaultCodegenOptions =
  { intTags: true
  , pureAnnotations: true
  , devMode: false
  , privateNames: Set.empty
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
  , nullarySingleton :: Maybe Ident
  }

type CtorMetaMap = Map (Qualified Ident) CtorInfo

data FnConv
  = FnPureUncurried Int
  | FnEffectDirect Int

derive instance Eq FnConv

type FnArityMap = Map (Qualified Ident) FnConv

type LocalWorker =
  { worker :: JsIdent
  , conv :: FnConv
  }

type CodegenResult =
  { jsModule :: JsModule
  , arities :: FnArityMap
  }

extractModuleCtors :: BackendModule -> CtorMetaMap
extractModuleCtors mod =
  let
    bindingNames = Set.fromFoldable (map fst (mod.bindings >>= _.bindings))
  in
    foldl
      ( \acc dm ->
          let
            ctorsArr = Map.toUnfoldable dm.constructors :: Array (Tuple Ident CtorMeta)
            nullarySing = case ctorsArr of
              [ Tuple idA mA, Tuple idB mB ]
                | Array.null mA.fields && not (Array.null mB.fields) && Set.member idA bindingNames ->
                    Just idA
                | Array.null mB.fields && not (Array.null mA.fields) && Set.member idB bindingNames ->
                    Just idB
              _ -> Nothing
          in
            foldl
              ( \acc2 (Tuple ctorIdent meta) ->
                  Map.insert (Qualified (Just mod.name) ctorIdent)
                    { size: dm.size, tag: meta.tag, nullarySingleton: nullarySing }
                    acc2
              )
              acc
              ctorsArr
      )
      Map.empty
      (Array.fromFoldable (Map.values mod.dataTypes))

newtype CodegenEnv = CodegenEnv
  { bound :: Map Ident Int
  , currentModule :: ModuleName
  , foreignIdents :: Set Ident
  , ctorMeta :: CtorMetaMap
  , globalConvs :: FnArityMap
  , localConvs :: Map CodegenRef LocalWorker
  , verifiedContracts :: Set ModuleName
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
  | UntilBreak
  | TailRecMStep JsIdent

derive instance Eq ReturnMode

type EffectTcoTarget =
  { ref :: TcoRef
  , ident :: Ident
  , arity :: Int
  }

type BlockMode =
  { effect :: Boolean
  , return :: ReturnMode
  , tco :: Boolean
  , directTco :: Boolean
  , tcoScope :: TcoScope
  , tcoJoins :: Set LocalRef
  , effectTco :: Maybe EffectTcoTarget
  }

-- | Normalize a TAST NeutralExpr before TCO analysis and JS codegen:
-- | 1. Expand closed-row `Update` and `Record.Unsafe.Union.unsafeUnionFn`
-- |    into fixed-shape sorted `LitRecord` literals (preserving V8 Hidden
-- |    Classes and avoiding slow `{ ...r, k: v }` CopyDataProperties stubs),
-- |    while keeping safe fallbacks for open/polymorphic rows.
-- | 2. Erase `Typed` and `TypeApp` wrappers so `inlineApp` and TCO analysis
-- |    always see the true call spine and lambda arities.
-- | 3. Flatten nested `Abs` and `App` spines exposed by type erasure.
normalizeExpr :: Boolean -> NeutralExpr -> NeutralExpr
normalizeExpr devMode root =
  if devMode then goDev root
  else snd (go (maxExprLevel root + 1) root)
  where
  goDev :: NeutralExpr -> NeutralExpr
  goDev (NeutralExpr expr) = case expr of
    Typed _ inner -> goDev inner
    TypeApp inner _ -> goDev inner
    Abs args1 body -> case goDev body of
      NeutralExpr (Abs args2 inner) -> NeutralExpr (Abs (args1 <> args2) inner)
      body' -> NeutralExpr (Abs args1 body')
    App fn args1 ->
      let
        fn' = goDev fn
        args1' = map goDev args1
      in
        case fn' of
          NeutralExpr (App fn0 args0) -> NeutralExpr (App fn0 (args0 <> args1'))
          _ -> NeutralExpr (App fn' args1')
    _ -> NeutralExpr (map goDev expr)

  go :: Int -> NeutralExpr -> Tuple Int NeutralExpr
  go nextLvl (NeutralExpr expr) = case expr of
    Typed ty inner ->
      case expandClosedUpdate nextLvl ty inner of
        Just res -> res
        Nothing -> go nextLvl inner
    TypeApp inner _ ->
      go nextLvl inner
    UncurriedApp fn args
      | [ l, r ] <- args
      , isUnsafeUnionFn fn
      , Just res <- expandClosedUnion nextLvl l r ->
          res
    Abs args1 body ->
      let
        Tuple lvl1 body' = go nextLvl body
      in
        case body' of
          NeutralExpr (Abs args2 inner) -> Tuple lvl1 (NeutralExpr (Abs (args1 <> args2) inner))
          _ -> Tuple lvl1 (NeutralExpr (Abs args1 body'))
    App fn args1 ->
      let
        Tuple lvl1 fn' = go nextLvl fn
        Tuple lvl2 args1' = goNonEmpty lvl1 args1
      in
        case fn' of
          NeutralExpr (App fn0 args0) -> Tuple lvl2 (NeutralExpr (App fn0 (args0 <> args1')))
          _ -> Tuple lvl2 (NeutralExpr (App fn' args1'))
    _ ->
      let
        res = mapAccumL (\l e -> let Tuple l' e' = go l e in { accum: l', value: e' }) nextLvl expr
      in
        Tuple res.accum (NeutralExpr res.value)

  goNonEmpty :: Int -> NonEmptyArray NeutralExpr -> Tuple Int (NonEmptyArray NeutralExpr)
  goNonEmpty lvl xs =
    let
      res = mapAccumL (\l e -> let Tuple l' e' = go l e in { accum: l', value: e' }) lvl xs
    in
      Tuple res.accum res.value

  expandClosedUpdate :: Int -> ExprType -> NeutralExpr -> Maybe (Tuple Int NeutralExpr)
  expandClosedUpdate nextLvl outerTy inner = case peelTypedAndTypeApp outerTy inner of
    Tuple ty (NeutralExpr (Update base props)) -> do
      fields <- closedRecordFieldNames ty
      let fieldSet = Set.fromFoldable fields
      guard (all (\(Prop k _) -> Set.member k fieldSet) props)
      let
        Tuple lvl1 baseNorm = go nextLvl base
        Tuple lvl2 propsNorm =
          let
            r = mapAccumL
              ( \l (Prop k v) ->
                  let
                    Tuple l' v' = go l v
                  in
                    { accum: l', value: Prop k v' }
              )
              lvl1
              props
          in
            Tuple r.accum r.value
        updMap = foldl (\m (Prop k v) -> Map.insert k v m) Map.empty propsNorm
        mkRecord refExpr =
          NeutralExpr $ Lit $ LitRecord $
            map
              ( \k -> case Map.lookup k updMap of
                  Just v -> Prop k v
                  Nothing -> Prop k (NeutralExpr (Accessor refExpr (GetProp k)))
              )
              fields
      case baseNorm of
        NeutralExpr (Local _ _) ->
          Just (Tuple lvl2 (mkRecord baseNorm))
        _ ->
          let
            tmpLvl = Level lvl2
            tmpRef = NeutralExpr (Local Nothing tmpLvl)
          in
            Just (Tuple (lvl2 + 1) (NeutralExpr (Let Nothing tmpLvl baseNorm (mkRecord tmpRef))))
    _ -> Nothing

  expandClosedUnion :: Int -> NeutralExpr -> NeutralExpr -> Maybe (Tuple Int NeutralExpr)
  expandClosedUnion nextLvl l r = do
    fieldsL <- extractClosedRecordFields l
    fieldsR <- extractClosedRecordFields r
    let
      setL = Set.fromFoldable fieldsL
      allKeys = Array.sort (Array.nub (fieldsL <> fieldsR))
    guard (Array.length allKeys <= 64)
    let
      Tuple lvl1 lNorm = go nextLvl l
      Tuple lvl2 rNorm = go lvl1 r
      Tuple lvl3 { ref: lRef, wrap: wrapL } = bindIfNonLocal lvl2 lNorm
      Tuple lvl4 { ref: rRef, wrap: wrapR } = bindIfNonLocal lvl3 rNorm
      recExpr =
        NeutralExpr $ Lit $ LitRecord $
          map
            ( \k ->
                if Set.member k setL then
                  Prop k (NeutralExpr (Accessor lRef (GetProp k)))
                else
                  Prop k (NeutralExpr (Accessor rRef (GetProp k)))
            )
            allKeys
    Just (Tuple lvl4 (wrapL (wrapR recExpr)))

  bindIfNonLocal
    :: Int
    -> NeutralExpr
    -> Tuple Int { ref :: NeutralExpr, wrap :: NeutralExpr -> NeutralExpr }
  bindIfNonLocal lvl expr = case expr of
    NeutralExpr (Local _ _) -> Tuple lvl { ref: expr, wrap: identity }
    _ ->
      let
        tmpLvl = Level lvl
        tmpRef = NeutralExpr (Local Nothing tmpLvl)
      in
        Tuple (lvl + 1)
          { ref: tmpRef
          , wrap: \body -> NeutralExpr (Let Nothing tmpLvl expr body)
          }

peelTypedAndTypeApp :: ExprType -> NeutralExpr -> Tuple ExprType NeutralExpr
peelTypedAndTypeApp bestTy expr@(NeutralExpr syn) = case syn of
  Typed ty inner ->
    let
      nextTy = case closedRecordFieldNames ty of
        Just _ -> ty
        Nothing -> bestTy
    in
      peelTypedAndTypeApp nextTy inner
  TypeApp inner _ ->
    peelTypedAndTypeApp bestTy inner
  _ ->
    Tuple bestTy expr

extractClosedRecordFields :: NeutralExpr -> Maybe (Array String)
extractClosedRecordFields (NeutralExpr syn) = case syn of
  Typed ty inner ->
    case closedRecordFieldNames ty of
      Just fs -> Just fs
      Nothing -> extractClosedRecordFields inner
  TypeApp inner _ -> extractClosedRecordFields inner
  Lit (LitRecord props) ->
    let
      keys = Array.sort (Array.nub (map (\(Prop k _) -> k) props))
    in
      if Array.length keys <= 64 then Just keys else Nothing
  _ -> Nothing

closedRecordFieldNames :: ExprType -> Maybe (Array String)
closedRecordFieldNames = case _ of
  Record (Row fields Nothing) ->
    let
      names = Array.sort (Array.nub (map fst fields))
    in
      if Array.length names == Array.length fields && Array.length names <= 64 then Just names
      else Nothing
  _ -> Nothing

isUnsafeUnionFn :: NeutralExpr -> Boolean
isUnsafeUnionFn (NeutralExpr syn) = case syn of
  Typed _ inner -> isUnsafeUnionFn inner
  TypeApp inner _ -> isUnsafeUnionFn inner
  Var (Qualified (Just (ModuleName "Record.Unsafe.Union")) (Ident "unsafeUnionFn")) -> true
  _ -> false

maxExprLevel :: NeutralExpr -> Int
maxExprLevel (NeutralExpr expr) =
  let
    childMax = foldl (\acc e -> max acc (maxExprLevel e)) 0 expr
  in
    case expr of
      Local _ (Level n) -> max n childMax
      Abs args _ -> foldl (\acc (Tuple _ (Level n)) -> max acc n) childMax args
      UncurriedAbs args _ -> foldl (\acc (Tuple _ (Level n)) -> max acc n) childMax args
      UncurriedEffectAbs args _ -> foldl (\acc (Tuple _ (Level n)) -> max acc n) childMax args
      Let _ (Level n) _ _ -> max n childMax
      LetRec (Level n) _ _ -> max n childMax
      EffectBind _ (Level n) _ _ -> max n childMax
      _ -> childMax

codegenModule
  :: CodegenOptions -> CtorMetaMap -> FnArityMap -> Set ModuleName -> BackendModule -> CodegenResult
codegenModule options prevCtors prevArities verifiedContracts modOriginal =
  let
    mod = modOriginal
      { bindings = map (\g -> g { bindings = map (map (normalizeExpr options.devMode)) g.bindings })
          modOriginal.bindings
      }
    ctorMeta = Map.union (extractModuleCtors mod) prevCtors
    foreignIdents = Map.keys mod.foreign
    topLevelBound =
      foldl
        (\bs { bindings } -> foldr (flip Map.insert 1 <<< fst) bs bindings)
        (foldr (flip Map.insert 1) Map.empty foreignIdents)
        mod.bindings
    env0 = CodegenEnv
      { bound: topLevelBound
      , currentModule: mod.name
      , foreignIdents
      , ctorMeta
      , globalConvs: prevArities
      , localConvs: Map.empty
      , verifiedContracts
      , names: Map.empty
      , options
      }

    dataTypes :: Array (Tuple ProperName DataTypeMeta)
    dataTypes = Map.toUnfoldable mod.dataTypes
    ctors = if options.intTags then [] else map (uncurry (codegenCtorForType options)) dataTypes
    built =
      foldl
        ( \acc grp ->
            let
              res = codegenTopLevelBindingGroup acc.env grp
            in
              { env: res.env
              , decls: acc.decls <> res.stmts
              , workers: acc.workers <> res.workers
              , arities: Map.union res.arities acc.arities
              }
        )
        { env: env0, decls: [], workers: [], arities: Map.empty }
        mod.bindings
    decls = if options.devMode then built.decls else JsPass.optimizeDecls built.decls
    usage = collectStmtsUsage (ctors <> decls)
    localExportSet =
      Set.fromFoldable (map fst (mod.bindings >>= _.bindings))
    reExportsArr =
      ( foldl
          ( \acc (ReExport reMod reIdent) ->
              if Set.member reIdent acc.seen then
                acc
              else
                { seen: Set.insert reIdent acc.seen
                , items: Array.snoc acc.items { mod: reMod, ident: reIdent }
                }
          )
          { seen: Set.union localExportSet foreignIdents, items: [] }
          (Array.fromFoldable mod.reExports)
      ).items
    reExportDeps = Set.fromFoldable (map _.mod reExportsArr)
    imports =
      Array.sort
        ( Array.fromFoldable
            (Set.delete mod.name (Set.union usage.deps reExportDeps))
        )
    isPublicWorker = case _ of
      JsSuffixedIdent id _ -> not (Set.member id options.privateNames)
      JsUserIdent id -> not (Set.member id options.privateNames)
      JsGenIdent _ -> true
    localExports =
      (if options.intTags then [] else map (asCtorIdent <<< fst) dataTypes)
        <> map JsUserIdent
          ( Array.filter (\id -> not (Set.member id options.privateNames))
              (map fst (mod.bindings >>= _.bindings))
          )
        <> Array.filter isPublicWorker built.workers
    publicArities = Map.filterKeys (\(Qualified _ id) -> not (Set.member id options.privateNames))
      built.arities
    foreignExports = Array.fromFoldable foreignIdents
  in
    { jsModule:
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
    , arities: publicArities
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
pureMode =
  { effect: false
  , return: Return
  , tco: false
  , directTco: false
  , tcoScope: List.Nil
  , tcoJoins: Set.empty
  , effectTco: Nothing
  }

effectMode :: BlockMode
effectMode = pureMode { effect = true }

effectLoopMode :: BlockMode
effectLoopMode = effectMode { return = Continue }

pushTcoScope :: TcoScopeItem -> BlockMode -> BlockMode
pushTcoScope scopeItem mode = mode { tco = true, tcoScope = List.Cons scopeItem mode.tcoScope }

pushTcoJoin :: LocalRef -> BlockMode -> BlockMode
pushTcoJoin ref mode = mode { tcoJoins = Set.insert ref mode.tcoJoins }

noTco :: BlockMode -> BlockMode
noTco = _
  { tco = false, directTco = false, tcoScope = List.Nil, tcoJoins = Set.empty, effectTco = Nothing }

hasInnerTcoJoin :: NonEmptyArray TcoRef -> TcoExpr -> Boolean
hasInnerTcoJoin targetRefs = go
  where
  go (TcoExpr (TcoAnalysis { role }) expr) =
    let
      joinsHere = case expr of
        Let _ _ _ _ -> Array.any (\r -> NonEmptyArray.elem r targetRefs) role.joins
        LetRec _ _ _ -> Array.any (\r -> NonEmptyArray.elem r targetRefs) role.joins
        _ -> false
    in
      joinsHere || any go expr

type TopLevelGroupResult =
  { env :: CodegenEnv
  , stmts :: Array JsStmt
  , workers :: Array JsIdent
  , arities :: FnArityMap
  }

codegenTopLevelBindingGroup
  :: CodegenEnv -> BackendBindingGroup Ident NeutralExpr -> TopLevelGroupResult
codegenTopLevelBindingGroup env@(CodegenEnv { currentModule }) { bindings, recursive } =
  case recursive, NonEmptyArray.fromArray bindings of
    true, Just bindings' ->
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
              tcoRefArr = snd tcoRefs
              isDirect = not (any (hasInnerTcoJoin tcoRefArr <<< _.body) tco)
              mode = (pushTcoScope tcoRefs pureMode) { directTco = isDirect }
              env' = foldr boundTopLevel env tcoNames
              tcoArr = NonEmptyArray.toArray tco
              envWithWorkers = foldl registerTopPureTco env' tcoArr
              newWorkers = Array.mapMaybe
                ( \b ->
                    if NonEmptyArray.length b.arguments >= 2 then Just (asUncurriedIdent b.name)
                    else Nothing
                )
                tcoArr
              newArities = foldl
                ( \m b ->
                    let
                      n = NonEmptyArray.length b.arguments
                    in
                      if n >= 2 then
                        Map.insert (Qualified (Just currentModule) b.name) (FnPureUncurried n) m
                      else m
                )
                Map.empty
                tcoArr
              stmts = codegenTcoMutualLoopBindings true mode (boundTopLevel tcoIdent envWithWorkers)
                tcoIdent
                (NonEmptyArray.zip tcoNames tco)
            in
              { env: envWithWorkers, stmts, workers: newWorkers, arities: newArities }
          Nothing ->
            let
              group = CodegenTopLevel <<< fst <$> bindings
              lazyBindings = NonEmptyArray.partition (isLazyBinding currentModule group) bindings''
              envLazy = foldr (lazyTopLevel <<< fst) env lazyBindings.no
              isSingleRec = Array.length lazyBindings.yes == 1 && Array.null lazyBindings.no
              classified = map (\(Tuple id e) -> { ident: id, expr: e, conv: classifyFn envLazy e })
                lazyBindings.yes
              envReg = foldl registerTopClassified envLazy classified
              newWorkers = Array.mapMaybe (\c -> workerIdentFor c.ident <$> c.conv) classified
              newArities = foldl
                ( \m c -> case c.conv of
                    Just conv -> Map.insert (Qualified (Just currentModule) c.ident) conv m
                    Nothing -> m
                )
                Map.empty
                classified
              strictStmts = classified >>= \c ->
                codegenTopClassifiedBinding isSingleRec envReg c.ident c.expr c.conv
              stmts = fold
                [ strictStmts
                , codegenLazyBindings envReg lazyBindings.no
                , codegenLazyInits (fst <$> lazyBindings.no)
                ]
              envOut = foldl registerTopClassified env classified
            in
              { env: envOut, stmts, workers: newWorkers, arities: newArities }
    _, _ ->
      foldl
        ( \acc (Tuple ident expr) ->
            let
              tcoExpr = Tco.analyze [] expr
              conv = classifyFn acc.env tcoExpr
              stmts' = codegenTopClassifiedBinding false acc.env ident tcoExpr conv
              env' = case conv of
                Just c -> registerTopWorker ident c acc.env
                Nothing -> acc.env
              workers' = case conv of
                Just c -> Array.snoc acc.workers (workerIdentFor ident c)
                Nothing -> acc.workers
              arities' = case conv of
                Just c -> Map.insert (Qualified (Just currentModule) ident) c acc.arities
                Nothing -> acc.arities
            in
              { env: env'
              , stmts: acc.stmts <> stmts'
              , workers: workers'
              , arities: arities'
              }
        )
        { env, stmts: [], workers: [], arities: Map.empty }
        bindings
  where
  registerTopPureTco e b =
    let
      n = NonEmptyArray.length b.arguments
    in
      if n >= 2 then registerTopWorker b.name (FnPureUncurried n) e else e

  registerTopClassified e c = case c.conv of
    Just conv -> registerTopWorker c.ident conv e
    Nothing -> e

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
      let
        bsArr = NonEmptyArray.toArray bs
      in
        case a of
          TcoExpr _ (Var qual)
            | Just expr' <- inlineApp env qual (InlineApp bsArr) ->
                expr'
            | not (case env of CodegenEnv e -> e.options.devMode)
            , Just expr' <- ArrayLoops.tryInlineContractApp (mkLoopCtx env) qual bsArr ->
                expr'
          _ ->
            case lookupPureWorker env a of
              Just { expr: workerExpr, arity } | Array.length bsArr >= arity ->
                let
                  firstN = Array.take arity bsArr
                  rest = Array.drop arity bsArr
                  baseCall = JsCall workerExpr (JsArrayVal <<< codegenExpr env <$> firstN)
                in
                  foldl (applyCurriedArg env) baseCall rest
              _ ->
                foldl (applyCurriedArg env) (codegenExpr env a) bsArr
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
          | Just expr' <- ArrayLoops.tryInlineContractUncurriedApp (mkLoopCtx env) qual bs ->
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
                  stmts = codegenTcoMutualLoopBindings false mode' env'' tcoIdent
                    (NonEmptyArray.zip tcoNames tco)
                in
                  go (acc <> stmts) (foldr pushTcoJoin mode locals) env'' body
              else
                let
                  isDirect = not (any (hasInnerTcoJoin tcoRefs <<< _.body) tco)
                  mode' = (pushTcoScope (Tuple tcoIdent tcoRefs) (noTco mode))
                    { directTco = isDirect }
                in
                  case NonEmptyArray.toArray (NonEmptyArray.zip tcoNames tco) of
                    [ Tuple singleIdent singleTco ]
                      | n <- NonEmptyArray.length singleTco.arguments
                      , n >= 2 ->
                          let
                            ref = CodegenLocal (Just singleTco.name) lvl
                            tcoRef = TcoLocal (Just singleTco.name) lvl
                            satOnly = onlySaturatedCalls tcoRef n (tcoAnalysisOf body)
                            workerId =
                              if satOnly then JsUserIdent singleIdent
                              else asUncurriedIdent singleIdent
                            envBody = registerLocalWorker ref workerId (FnPureUncurried n) env''
                            workerStmt = codegenTcoWorkerStmt workerId mode' env'' singleIdent
                              singleTco
                            stmts =
                              if satOnly then [ workerStmt ]
                              else
                                [ workerStmt
                                , codegenCurriedWrapperStmt singleIdent workerId n env''
                                ]
                          in
                            go (acc <> stmts) mode envBody body
                    _ ->
                      let
                        stmts = codegenTcoMutualLoopBindings false mode' env'' tcoIdent
                          (NonEmptyArray.zip tcoNames tco)
                      in
                        go (acc <> stmts) mode env'' body
        | otherwise ->
            let
              group = NonEmptyArray.toArray (flip CodegenLocal lvl <<< Just <<< fst <$> bindings)
              lazyBindings = NonEmptyArray.partition (isLazyBinding currentModule group) bindings
              result1 = freshBindingGroup RefLazy lvl env lazyBindings.no
              result2 = freshBindingGroup RefStrict lvl result1.accum lazyBindings.yes
              origYes = lazyBindings.yes
              isSingleRec = Array.length origYes == 1 && Array.null lazyBindings.no
              classifiedYes = Array.zipWith
                ( \(Tuple origId _) (Tuple freshId e) ->
                    { origId, freshId, expr: e, conv: classifyFn result2.accum e }
                )
                origYes
                result2.value
              envWithWorkers = foldl
                ( \e c -> case c.conv of
                    Just conv ->
                      registerLocalWorker (CodegenLocal (Just c.origId) lvl)
                        (workerIdentFor c.freshId conv)
                        conv
                        e
                    Nothing -> e
                )
                result2.accum
                classifiedYes
              strictStmts = classifiedYes >>= \c ->
                codegenLocalRecClassifiedBinding isSingleRec lvl envWithWorkers c.origId c.freshId
                  c.expr
                  c.conv
              stmts = fold
                [ strictStmts
                , codegenLazyBindings envWithWorkers result1.value
                , codegenLazyInits (fst <$> result1.value)
                ]
            in
              go (acc <> stmts) mode (foldr strictCodegenRef envWithWorkers group) body
      Let ident lvl binding body
        | Just tco <- toTcoJoin mode.tcoScope analysis.role binding ->
            let
              Tuple tcoIdent env' = freshName RefStrict ident lvl env
              stmt = codegenTcoJoinBinding mode env tcoIdent tco
            in
              go (Array.snoc acc stmt) (pushTcoJoin (Tuple ident lvl) mode) env' body
        | TcoExpr _ (Local ident2 lvl2) <- body
        , ident == ident2 && lvl == lvl2 ->
            go acc mode env binding
        | mode.effect
        , TcoExpr a1 (EffectBind ident2 lvl2 (TcoExpr _ (Local ident3 lvl3)) next) <- body
        , ident == ident3 && lvl == lvl3
        , totalUsagesOf (TcoLocal ident lvl) (tcoAnalysisOf body) == 1 ->
            go acc mode env (TcoExpr a1 (EffectBind ident2 lvl2 binding next))
        | otherwise ->
            let
              Tuple ident' env' = freshName RefStrict ident lvl env
              ref = CodegenLocal ident lvl
            in
              case classifyFn env binding of
                Just conv@(FnPureUncurried n)
                  | TcoExpr _ (Abs args absBody) <- binding ->
                      let
                        satOnly = onlySaturatedCalls (TcoLocal ident lvl) n (tcoAnalysisOf body)
                        workerId = if satOnly then JsUserIdent ident' else asUncurriedIdent ident'
                        workerStmt = codegenPureWorkerStmt workerId env args absBody
                        stmts =
                          if satOnly then [ workerStmt ]
                          else [ workerStmt, codegenCurriedWrapperStmt ident' workerId n env ]
                        env'' = registerLocalWorker ref workerId conv env'
                      in
                        go (acc <> stmts) mode env'' body
                Just conv@(FnEffectDirect n)
                  | TcoExpr _ (Abs args absBody) <- binding ->
                      let
                        workerId = asEffectIdent ident'
                        workerStmt = codegenEffectWorkerStmt Nothing workerId env args absBody
                        wrapperStmt = codegenEffectWrapperStmt ident' workerId n env binding absBody
                        env'' = registerLocalWorker ref workerId conv env'
                      in
                        go (acc <> [ workerStmt, wrapperStmt ]) mode env'' body
                _ ->
                  let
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
                  stmts = codegenBlockBranches (mode { return = Discard, effectTco = Nothing }) env
                    bs
                    def
                in
                  go (acc <> stmts) mode env body
              TcoExpr _
                ( UncurriedEffectApp
                    ( TcoExpr _
                        (Var (Qualified (Just (ModuleName "Data.Array.ST")) (Ident "pokeImpl")))
                    )
                    [ ix, val, arr ]
                ) ->
                let
                  Tuple pokeStmts env' = codegenDiscardedPoke env ix val arr
                in
                  go (acc <> pokeStmts) mode env' body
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
            acc <> codegenBlockReturn (mode { effect = false, effectTco = Nothing }) env expr'
      EffectDefer expr'
        | mode.effect ->
            go acc mode env expr'
      App (TcoExpr _ (Local ident lvl)) bs
        | mode.effect && mode.return == Return
        , Just etco <- mode.effectTco
        , TcoLocal ident lvl == etco.ref
        , NonEmptyArray.length bs == etco.arity ->
            acc <> codegenEffectTcoJump env etco.ident (NonEmptyArray.toArray bs)
        | Just tco <- Tco.popTcoScope (TcoLocal ident lvl) mode.tcoScope ->
            acc <> codegenTcoJump mode tco (codegenExpr env <$> NonEmptyArray.toArray bs)
        | Set.member (Tuple ident lvl) mode.tcoJoins ->
            acc <> codegenTcoJoin mode (codegenExpr env tcoExpr)
      App (TcoExpr _ (Var qual)) bs
        | mode.effect && mode.return == Return
        , Just etco <- mode.effectTco
        , TcoTopLevel qual == etco.ref
        , NonEmptyArray.length bs == etco.arity ->
            acc <> codegenEffectTcoJump env etco.ident (NonEmptyArray.toArray bs)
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
  | mode.directTco =
      [ JsReturn (Just (codegenExpr env tcoExpr)) ]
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
          UntilBreak -> case expr of
            JsBool true -> [ JsBreak ]
            JsBool false -> [ JsContinue ]
            _ -> [ JsIf expr [ JsBreak ] [], JsContinue ]
          TailRecMStep stateId ->
            codegenTailRecMStepFallback env stateId expr
  | otherwise =
      case mode.return of
        Continue -> [ JsContinue ]
        Discard -> []
        Return -> [ JsReturn (Just (codegenExpr env tcoExpr)) ]
        UntilBreak -> case codegenExpr env tcoExpr of
          JsBool true -> [ JsBreak ]
          JsBool false -> [ JsContinue ]
          expr -> [ JsIf expr [ JsBreak ] [], JsContinue ]
        TailRecMStep stateId ->
          codegenTailRecMStepPure env stateId tcoExpr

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
  EffectPure a ->
    codegenExpr env a
  Branch _ _ ->
    JsCall (JsArrow [] (codegenBlockStatements effectMode env tcoExpr)) []
  App a bs
    | Just { expr: workerExpr, arity } <- lookupEffectWorker env a
    , NonEmptyArray.length bs == arity ->
        JsCall workerExpr (JsArrayVal <<< codegenExpr env <$> NonEmptyArray.toArray bs)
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
  :: Boolean
  -> BlockMode
  -> CodegenEnv
  -> Ident
  -> NonEmptyArray (Tuple Ident TcoBinding)
  -> Array JsStmt
codegenTcoMutualLoopBindings emitWorkers mode env tcoIdent bindings =
  case NonEmptyArray.toArray bindings of
    [ Tuple ident tco ] ->
      let
        n = NonEmptyArray.length tco.arguments
      in
        if emitWorkers && n >= 2 then
          let
            workerId = asUncurriedIdent ident
          in
            [ codegenTcoWorkerStmt workerId mode env ident tco
            , codegenCurriedWrapperStmt ident workerId n env
            ]
        else
          [ codegenTcoLoopBinding mode env ident tco ]
    bindings' ->
      let
        maxArgs = maximum (NonEmptyArray.length <<< _.arguments <<< snd <$> bindings)
        argIdents = flip asTcoArgIdent tcoIdent <$> NonEmptyArray.range 0 (maxArgs - 1)
        branchIdent = asTcoBranchIdent tcoIdent
        dispatcher =
          Tuple (JsUserIdent tcoIdent) $
            codegenMutualTcoFunction mode.directTco tcoIdent
              (NonEmptyArray.cons branchIdent argIdents)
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
        workerStmts =
          if not emitWorkers then []
          else
            Array.catMaybes $ mapWithIndex
              ( \ix (Tuple ident { arguments: args }) ->
                  if NonEmptyArray.length args < 2 then Nothing
                  else
                    let
                      { value: idents } = freshNames RefStrict env args
                      params = JsUserIdent <$> NonEmptyArray.toArray idents
                    in
                      Just $ jsConst (asUncurriedIdent ident) $
                        JsArrow params
                          [ JsReturn $ Just $
                              JsCall (JsVar (Qualified Nothing (JsUserIdent tcoIdent)))
                                ( Array.cons (JsArrayVal (JsInt ix))
                                    (JsArrayVal <<< JsVar <<< Qualified Nothing <$> params)
                                )
                          ]
              )
              bindings'
      in
        Array.cons (JsConst (NonEmptyArray.cons' dispatcher wrappers)) workerStmts

codegenTcoWorkerStmt :: JsIdent -> BlockMode -> CodegenEnv -> Ident -> TcoBinding -> JsStmt
codegenTcoWorkerStmt workerId mode env tcoIdent tco =
  let
    { value: argNames, accum: env' } = freshNames RefStrict env tco.arguments
    argIdents = mapWithIndex (Tuple <<< flip asTcoArgIdent tcoIdent) argNames
    head = JsConst
      ((\(Tuple arg var) -> Tuple (JsUserIdent var) (JsVar (Qualified Nothing arg))) <$> argIdents)
    argJsIdents = fst <$> argIdents
  in
    jsConst workerId $
      JsArrow (asTcoCopyIdent <$> NonEmptyArray.toArray argJsIdents)
        ( codegenTcoFunctionBody mode.directTco tcoIdent argJsIdents
            (Array.cons head (codegenBlockStatements (mode { tco = true }) env' tco.body))
        )

codegenTcoLoopBinding :: BlockMode -> CodegenEnv -> Ident -> TcoBinding -> JsStmt
codegenTcoLoopBinding mode env tcoIdent tco =
  let
    { value: argNames, accum: env' } = freshNames RefStrict env tco.arguments
    argIdents = mapWithIndex (Tuple <<< flip asTcoArgIdent tcoIdent) argNames
    head = JsConst
      ((\(Tuple arg var) -> Tuple (JsUserIdent var) (JsVar (Qualified Nothing arg))) <$> argIdents)
  in
    jsConst (JsUserIdent tcoIdent) $
      codegenTcoFunction mode.directTco tcoIdent (fst <$> argIdents)
        (Array.cons head (codegenBlockStatements (mode { tco = true }) env' tco.body))

codegenMutualTcoFunction :: Boolean -> Ident -> NonEmptyArray JsIdent -> Array JsStmt -> JsExpr
codegenMutualTcoFunction directTco tcoIdent args body =
  JsArrow (asTcoCopyIdent <$> NonEmptyArray.toArray args)
    (codegenTcoFunctionBody directTco tcoIdent args body)

codegenTcoFunction :: Boolean -> Ident -> NonEmptyArray JsIdent -> Array JsStmt -> JsExpr
codegenTcoFunction directTco tcoIdent args body =
  jsCurriedFunction (asTcoCopyIdent <$> NonEmptyArray.toArray args)
    (codegenTcoFunctionBody directTco tcoIdent args body)

codegenTcoFunctionBody :: Boolean -> Ident -> NonEmptyArray JsIdent -> Array JsStmt -> Array JsStmt
codegenTcoFunctionBody directTco tcoIdent args body =
  if directTco then
    [ JsLet bindings
    , JsWhile (JsBool true) body
    ]
  else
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
      else if options.intTags then
        case info.nullarySingleton of
          Just nullId
            | tag == nullId && Array.null values -> JsObject []
            | otherwise -> JsObject fieldProps
          Nothing ->
            JsObject (Array.cons (JsObjProp "tag" (codegenTagInt options tag info.tag)) fieldProps)
      else
        JsCall ctorName (Array.cons (JsArrayVal (codegenTagInt options tag info.tag)) ctorValues)
  ProductType ->
    if options.intTags then JsObject fieldProps
    else JsCall ctorName ctorValues
  where
  ctorName = JsVar (Qualified ctorModule (asCtorIdent name))
  ctorModule = if mod == currentModule then Nothing else Just mod
  ctorValues = JsArrayVal <$> values
  fieldProps = Array.mapWithIndex (\i v -> JsObjProp ("_" <> show (i + 1)) v) values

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
codegenPrimOp env@(CodegenEnv { currentModule: envMod, options }) = case _ of
  Op1 op a ->
    let
      expr = codegenExpr env a
    in
      case op of
        OpBooleanNot -> JsUnary JsNot expr
        OpIntBitNot -> JsUnary JsBitNot expr
        OpIntNegate -> JsBinary JsBitOr (JsUnary JsNegate expr) (JsInt 0)
        OpNumberNegate -> JsUnary JsNegate expr
        OpArrayLength -> ArrayLoops.codegenArrayLength (not options.devMode) (mkLoopCtx env) a expr
        OpIsTag qual@(Qualified mbMod tag) ->
          case lookupCtorInfo env qual of
            { size, tag: tagInt, nullarySingleton }
              | size == 0 ->
                  JsBinary JsEq expr (codegenTagInt options tag tagInt)
              | options.intTags, Just nullId <- nullarySingleton ->
                  let
                    nullMod = case mbMod of
                      Just m | m == envMod -> Nothing
                      other -> other
                    nullRef = JsVar (Qualified nullMod (JsUserIdent nullId))
                  in
                    if tag == nullId then JsBinary JsEq expr nullRef
                    else JsBinary JsNotEq expr nullRef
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
          OpDivide -> codegenIntDiv e1 b e2
          OpMod -> codegenIntMod e1 b e2
          OpMultiply -> codegenIntMul a e1 b e2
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

-- | Exact 32-bit PureScript `Int` multiplication.
-- | Official PureScript `Data.Semiring.intMul` computes `(a * b) | 0` via IEEE-754
-- | float64 multiply then ToInt32. When either operand is a literal integer `k`
-- | with `|k| <= 4194303` (`2^22 - 1`), `|a * k| <= 2^31 * (2^22 - 1) < 2^53`,
-- | so IEEE-754 multiplication is mathematically exact (zero rounding across all
-- | 2^32 signed Int32 values) and `Math.imul(a, k)` is bit-for-bit identical while
-- | compiling to a single native `imul` instruction in V8/JSC.
codegenIntMul :: TcoExpr -> JsExpr -> TcoExpr -> JsExpr -> JsExpr
codegenIntMul a e1 b e2 =
  if isExactImulConst a || isExactImulConst b then
    JsCall (JsProp (JsGlobal "Math") "imul") [ JsArrayVal e1, JsArrayVal e2 ]
  else
    JsBinary JsBitOr (JsBinary JsMul e1 e2) (JsInt 0)
  where
  isExactImulConst = case _ of
    TcoExpr _ (Lit (LitInt k)) -> k >= (-4194303) && k <= 4194303
    _ -> false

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
inlineApp
  env@(CodegenEnv { currentModule, verifiedContracts })
  (Qualified (Just (ModuleName mn)) (Ident fn))
  spine = case mn, fn, spine of
  "Data.Ord", ordFn, InlineApp [ lt, eq_, gt ]
    | currentModule == ModuleName "Data.Ord"
    , Set.member (ModuleName "Data.Ord") verifiedContracts
    , ordFn == "ordIntImpl" || ordFn == "ordNumberImpl" || ordFn == "ordStringImpl"
        || ordFn == "ordCharImpl"
        || ordFn == "ordBooleanImpl" ->
        let
          xId = JsGenIdent "$x"
          yId = JsGenIdent "$y"
          xVar = JsVar (Qualified Nothing xId)
          yVar = JsVar (Qualified Nothing yId)
          ltE = codegenExpr env lt
          eqE = codegenExpr env eq_
          gtE = codegenExpr env gt
        in
          Just $ JsArrow [ xId ]
            [ JsReturn $ Just $ JsArrow [ yId ]
                [ JsReturn $ Just $ JsTernary (JsBinary JsLt xVar yVar) ltE
                    (JsTernary (JsBinary JsEq xVar yVar) eqE gtE)
                ]
            ]
  "Control.Monad.ST.Internal", "run", InlineApp [ eff ] ->
    Just (codegenBindEffect env eff)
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
  "Effect", "untilE", InlineApp [ body ] ->
    Just $ JsArrow []
      [ JsWhile (JsBool true) (codegenBlockStatements (effectMode { return = UntilBreak }) env body)
      ]
  "$purjs", "tailRecMEffect", InlineApp [ fnExpr, initExpr ] ->
    Just (inlineTailRecMEffect env fnExpr initExpr)
  "Effect.Unsafe", "unsafePerformEffect", InlineApp [ eff ] ->
    Just (codegenBindEffect env eff)
  "Data.Array.ST", "new", InlineApp [] ->
    Just (JsArrow [] [ JsReturn (Just (JsArray [])) ])
  "Data.Array.ST", "lengthImpl", InlineEffectApp [ a ] ->
    Just (JsProp (codegenExpr env a) "length")
  "Data.Array.ST", "cloneImpl", InlineEffectApp [ a ] ->
    Just (JsCall (JsProp (codegenExpr env a) "slice") [])
  "Data.Array.ST", "freezeImpl", InlineEffectApp [ a ] ->
    Just (JsCall (JsProp (codegenExpr env a) "slice") [])
  "Data.Array.ST", "thawImpl", InlineEffectApp [ a ] ->
    Just (JsCall (JsProp (codegenExpr env a) "slice") [])
  "Data.Array.ST", "unsafeFreezeImpl", InlineEffectApp [ a ] ->
    Just (codegenExpr env a)
  "Data.Array.ST", "unsafeThawImpl", InlineEffectApp [ TcoExpr _ (Lit (LitArray arr)) ] ->
    Just (JsArray (JsArrayVal <<< codegenExpr env <$> arr))
  "Data.Array.ST", "unsafeThawImpl", InlineEffectApp [ a ] ->
    Just (codegenExpr env a)
  "Data.Array.ST", "peekImpl", InlineEffectApp [ just, nothing, ix, arr ] ->
    Just (inlineArraySTPeek env just nothing ix arr)
  "Data.Array.ST", "pokeImpl", InlineEffectApp [ ix, val, arr ] ->
    Just (inlineArraySTPoke env ix val arr)
  "Data.Array.ST", "popImpl", InlineEffectApp [ just, nothing, arr ] ->
    Just (inlineArraySTPopShift env "pop" just nothing arr)
  "Data.Array.ST", "shiftImpl", InlineEffectApp [ just, nothing, arr ] ->
    Just (inlineArraySTPopShift env "shift" just nothing arr)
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
    Just (codegenBindEffect env eff)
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

-- | Fast exact Euclidean integer division when divisor is a known positive constant.
-- | Power-of-two divisors lower directly to arithmetic shift (`x >> k`), which matches
-- | Euclidean floor division across the entire signed 32-bit Int range including MIN_INT.
codegenIntDiv :: JsExpr -> TcoExpr -> JsExpr -> JsExpr
codegenIntDiv e1 rhsTco e2 = case rhsTco of
  TcoExpr _ (Lit (LitInt c))
    | c == 0 -> JsInt 0
    | c == 1 -> e1
    | Just shift <- powerOfTwoShift c -> JsBinary JsShr e1 (JsInt shift)
    | c > 0 ->
        JsBinary JsBitOr
          (JsCall (JsProp (JsGlobal "Math") "floor") [ JsArrayVal (JsBinary JsDiv e1 (JsInt c)) ])
          (JsInt 0)
  _ -> JsRuntimeCall RN.intDivHelper [ e1, e2 ]

-- | Fast exact Euclidean integer modulo when divisor is a known positive constant.
-- | Power-of-two divisors lower directly to bitmask (`x & (c - 1)`), exact for all 32-bit Ints.
codegenIntMod :: JsExpr -> TcoExpr -> JsExpr -> JsExpr
codegenIntMod e1 rhsTco e2 = case rhsTco of
  TcoExpr _ (Lit (LitInt c))
    | c == 0 || c == 1 -> JsInt 0
    | Just _ <- powerOfTwoShift c -> JsBinary JsBitAnd e1 (JsInt (c - 1))
    | c > 0 ->
        JsBinary JsBitOr
          (JsBinary JsRem (JsBinary JsAdd (JsBinary JsRem e1 (JsInt c)) (JsInt c)) (JsInt c))
          (JsInt 0)
  _ -> JsRuntimeCall RN.intModHelper [ e1, e2 ]

powerOfTwoShift :: Int -> Maybe Int
powerOfTwoShift c =
  if c > 1 && Bits.and c (c - 1) == 0 then Just (go 0 c)
  else Nothing
  where
  go acc n
    | n <= 1 = acc
    | otherwise = go (acc + 1) (Bits.zshr n 1)

isSimpleTco :: TcoExpr -> Boolean
isSimpleTco (TcoExpr _ syn) = case syn of
  Local _ _ -> true
  Lit (LitInt _) -> true
  _ -> false

wrapJustCall :: CodegenEnv -> TcoExpr -> JsExpr -> JsExpr
wrapJustCall env justTco valExpr = case justTco of
  TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just"))) ->
    codegenCtor env (ModuleName "Data.Maybe") SumType (ProperName "Maybe") (Ident "Just")
      [ valExpr ]
  _ ->
    JsCall (codegenExpr env justTco) [ JsArrayVal valExpr ]

codegenDiscardedPoke
  :: CodegenEnv -> TcoExpr -> TcoExpr -> TcoExpr -> Tuple (Array JsStmt) CodegenEnv
codegenDiscardedPoke env ixTco valTco arrTco =
  let
    Tuple ixSetup env1 = bindIfComplex env "ix" ixTco
    Tuple arrSetup env2 = bindIfComplex env1 "arr" arrTco
    cond = JsBinary JsAnd
      (JsBinary JsGte ixSetup.expr (JsInt 0))
      (JsBinary JsLt ixSetup.expr (JsProp arrSetup.expr "length"))
    assignStmt = JsExprStmt
      (JsAssign (JsIndex arrSetup.expr ixSetup.expr) (codegenExpr env2 valTco))
  in
    Tuple (ixSetup.stmts <> arrSetup.stmts <> [ JsIf cond [ assignStmt ] [] ]) env2

inlineArraySTPeek :: CodegenEnv -> TcoExpr -> TcoExpr -> TcoExpr -> TcoExpr -> JsExpr
inlineArraySTPeek env justTco nothingTco ixTco arrTco =
  let
    Tuple ixSetup env1 = bindIfComplex env "ix" ixTco
    Tuple arrSetup env2 = bindIfComplex env1 "arr" arrTco
    cond = JsBinary JsAnd
      (JsBinary JsGte ixSetup.expr (JsInt 0))
      (JsBinary JsLt ixSetup.expr (JsProp arrSetup.expr "length"))
    res = JsTernary cond (wrapJustCall env2 justTco (JsIndex arrSetup.expr ixSetup.expr))
      (codegenExpr env2 nothingTco)
  in
    if Array.null ixSetup.stmts && Array.null arrSetup.stmts then res
    else JsCall (JsArrow [] (ixSetup.stmts <> arrSetup.stmts <> [ JsReturn (Just res) ])) []

inlineArraySTPoke :: CodegenEnv -> TcoExpr -> TcoExpr -> TcoExpr -> JsExpr
inlineArraySTPoke env ixTco valTco arrTco =
  let
    Tuple ixSetup env1 = bindIfComplex env "ix" ixTco
    Tuple arrSetup env2 = bindIfComplex env1 "arr" arrTco
    cond = JsBinary JsAnd
      (JsBinary JsGte ixSetup.expr (JsInt 0))
      (JsBinary JsLt ixSetup.expr (JsProp arrSetup.expr "length"))
    body = JsIf cond
      [ JsExprStmt (JsAssign (JsIndex arrSetup.expr ixSetup.expr) (codegenExpr env2 valTco))
      , JsReturn (Just (JsBool true))
      ]
      [ JsReturn (Just (JsBool false)) ]
  in
    if Array.null ixSetup.stmts && Array.null arrSetup.stmts then
      JsTernary cond
        ( JsSeq
            [ JsAssign (JsIndex arrSetup.expr ixSetup.expr) (codegenExpr env2 valTco), JsBool true ]
        )
        (JsBool false)
    else
      JsCall (JsArrow [] (ixSetup.stmts <> arrSetup.stmts <> [ body ])) []

inlineArraySTPopShift :: CodegenEnv -> String -> TcoExpr -> TcoExpr -> TcoExpr -> JsExpr
inlineArraySTPopShift env method justTco nothingTco arrTco =
  let
    Tuple arrSetup env1 = bindIfComplex env "arr" arrTco
    cond = JsBinary JsGt (JsProp arrSetup.expr "length") (JsInt 0)
    res = JsTernary cond
      (wrapJustCall env1 justTco (JsCall (JsProp arrSetup.expr method) []))
      (codegenExpr env1 nothingTco)
  in
    if Array.null arrSetup.stmts then res
    else JsCall (JsArrow [] (arrSetup.stmts <> [ JsReturn (Just res) ])) []

bindIfComplex
  :: CodegenEnv -> String -> TcoExpr -> Tuple { stmts :: Array JsStmt, expr :: JsExpr } CodegenEnv
bindIfComplex env base tcoExpr
  | isSimpleTco tcoExpr =
      Tuple { stmts: [], expr: codegenExpr env tcoExpr } env
  | otherwise =
      let
        Tuple tmpIdent env' = genFresh base env
      in
        Tuple
          { stmts: [ jsConst tmpIdent (codegenExpr env tcoExpr) ]
          , expr: JsVar (Qualified Nothing tmpIdent)
          }
          env'

asUncurriedIdent :: Ident -> JsIdent
asUncurriedIdent ident = JsSuffixedIdent ident "u"

asEffectIdent :: Ident -> JsIdent
asEffectIdent ident = JsSuffixedIdent ident "e"

workerIdentFor :: Ident -> FnConv -> JsIdent
workerIdentFor ident = case _ of
  FnPureUncurried _ -> asUncurriedIdent ident
  FnEffectDirect _ -> asEffectIdent ident

registerTopWorker :: Ident -> FnConv -> CodegenEnv -> CodegenEnv
registerTopWorker ident conv (CodegenEnv env) =
  CodegenEnv env
    { localConvs = Map.insert (CodegenTopLevel ident)
        { worker: workerIdentFor ident conv, conv }
        env.localConvs
    }

registerLocalWorker :: CodegenRef -> JsIdent -> FnConv -> CodegenEnv -> CodegenEnv
registerLocalWorker ref worker conv (CodegenEnv env) =
  CodegenEnv env { localConvs = Map.insert ref { worker, conv } env.localConvs }

applyCurriedArg :: CodegenEnv -> JsExpr -> TcoExpr -> JsExpr
applyCurriedArg env hd = case _ of
  TcoExpr _ PrimUndefined -> JsCall hd []
  arg -> JsCall hd [ JsArrayVal (codegenExpr env arg) ]

lookupPureWorker :: CodegenEnv -> TcoExpr -> Maybe { expr :: JsExpr, arity :: Int }
lookupPureWorker (CodegenEnv env) = case _ of
  TcoExpr _ (Local ident lvl) ->
    case Map.lookup (CodegenLocal ident lvl) env.localConvs of
      Just { worker, conv: FnPureUncurried arity } ->
        Just { expr: JsVar (Qualified Nothing worker), arity }
      _ -> Nothing
  TcoExpr _ (Var qual@(Qualified (Just mn) ident))
    | mn == env.currentModule ->
        if Set.member ident env.foreignIdents then Nothing
        else case Map.lookup (CodegenTopLevel ident) env.localConvs of
          Just { worker, conv: FnPureUncurried arity } ->
            Just { expr: JsVar (Qualified Nothing worker), arity }
          _ -> Nothing
    | otherwise ->
        case Map.lookup qual env.globalConvs of
          Just (FnPureUncurried arity) ->
            Just { expr: JsVar (Qualified (Just mn) (asUncurriedIdent ident)), arity }
          _ -> Nothing
  _ -> Nothing

lookupEffectWorker :: CodegenEnv -> TcoExpr -> Maybe { expr :: JsExpr, arity :: Int }
lookupEffectWorker (CodegenEnv env) = case _ of
  TcoExpr _ (Local ident lvl) ->
    case Map.lookup (CodegenLocal ident lvl) env.localConvs of
      Just { worker, conv: FnEffectDirect arity } ->
        Just { expr: JsVar (Qualified Nothing worker), arity }
      _ -> Nothing
  TcoExpr _ (Var qual@(Qualified (Just mn) ident))
    | mn == env.currentModule ->
        if Set.member ident env.foreignIdents then Nothing
        else case Map.lookup (CodegenTopLevel ident) env.localConvs of
          Just { worker, conv: FnEffectDirect arity } ->
            Just { expr: JsVar (Qualified Nothing worker), arity }
          _ -> Nothing
    | otherwise ->
        case Map.lookup qual env.globalConvs of
          Just (FnEffectDirect arity) ->
            Just { expr: JsVar (Qualified (Just mn) (asEffectIdent ident)), arity }
          _ -> Nothing
  _ -> Nothing

classifyFn :: CodegenEnv -> TcoExpr -> Maybe FnConv
classifyFn env = case _ of
  TcoExpr _ (Abs args body) ->
    let
      n = NonEmptyArray.length args
    in
      if isEffectBody env body then Just (FnEffectDirect n)
      else if n >= 2 then Just (FnPureUncurried n)
      else Nothing
  _ -> Nothing

isEffectBody :: CodegenEnv -> TcoExpr -> Boolean
isEffectBody env = go
  where
  go (TcoExpr _ syn) = case syn of
    EffectBind _ _ _ _ -> true
    EffectPure _ -> true
    EffectDefer _ -> true
    PrimEffect _ -> true
    UncurriedEffectApp _ _ -> true
    Let _ _ _ body -> go body
    LetRec _ _ body -> go body
    Branch bs def -> any (\(Pair _ rhs) -> go rhs) bs || go def
    App fn args ->
      case lookupEffectWorker env fn of
        Just { arity } -> NonEmptyArray.length args == arity
        Nothing -> false
    _ -> false

-- | True when evaluating the body up to its Effect/ST action performs no
-- | staged pure `Let` computations, so the curried wrapper can simply emit
-- | `() => worker(args...)` without altering partial-application staging.
isDirectlyEffectful :: TcoExpr -> Boolean
isDirectlyEffectful (TcoExpr _ syn) = case syn of
  EffectBind _ _ _ _ -> true
  EffectPure _ -> true
  EffectDefer _ -> true
  PrimEffect _ -> true
  UncurriedEffectApp _ _ -> true
  Branch bs def -> all (\(Pair _ rhs) -> isDirectlyEffectful rhs) bs && isDirectlyEffectful def
  Fail _ -> true
  _ -> false

hasEffectSelfTailCall :: TcoRef -> Int -> TcoExpr -> Boolean
hasEffectSelfTailCall target arity = go
  where
  go (TcoExpr _ syn) = case syn of
    Branch bs def -> any (\(Pair _ rhs) -> go rhs) bs || go def
    Let _ _ _ next -> go next
    LetRec _ _ next -> go next
    EffectBind _ _ _ next -> go next
    EffectDefer inner -> go inner
    App (TcoExpr _ (Local id lvl)) bs ->
      TcoLocal id lvl == target && NonEmptyArray.length bs == arity
    App (TcoExpr _ (Var qual)) bs ->
      TcoTopLevel qual == target && NonEmptyArray.length bs == arity
    _ -> false

onlySaturatedCalls :: TcoRef -> Int -> TcoAnalysis -> Boolean
onlySaturatedCalls ref arity (TcoAnalysis { usages }) = case Map.lookup ref usages of
  Nothing -> true
  Just (TcoUsage { total, call, arities }) ->
    total == call && all (\a -> a >= arity) arities

codegenTopClassifiedBinding
  :: Boolean -> CodegenEnv -> Ident -> TcoExpr -> Maybe FnConv -> Array JsStmt
codegenTopClassifiedBinding isSingleRec env@(CodegenEnv { currentModule, options }) ident expr conv =
  case conv, expr of
    Just (FnPureUncurried n), TcoExpr _ (Abs args body) ->
      let
        workerId = asUncurriedIdent ident
      in
        [ codegenPureWorkerStmt workerId env args body
        , codegenCurriedWrapperStmt ident workerId n env
        ]
    Just (FnEffectDirect n), TcoExpr _ (Abs args body) ->
      let
        workerId = asEffectIdent ident
        targetRef = TcoTopLevel (Qualified (Just currentModule) ident)
        mbEffTco =
          if isSingleRec && hasEffectSelfTailCall targetRef n body then
            Just { ref: targetRef, ident, arity: n }
          else Nothing
      in
        [ codegenEffectWorkerStmt mbEffTco workerId env args body
        , codegenEffectWrapperStmt ident workerId n env expr body
        ]
    _, _ ->
      [ jsConst (JsUserIdent ident) (maybePure options (codegenExpr env expr)) ]

codegenLocalRecClassifiedBinding
  :: Boolean -> Level -> CodegenEnv -> Ident -> Ident -> TcoExpr -> Maybe FnConv -> Array JsStmt
codegenLocalRecClassifiedBinding
  isSingleRec
  lvl
  env@(CodegenEnv { options })
  origId
  freshId
  expr
  conv =
  case conv, expr of
    Just (FnPureUncurried n), TcoExpr _ (Abs args body) ->
      let
        workerId = asUncurriedIdent freshId
      in
        [ codegenPureWorkerStmt workerId env args body
        , codegenCurriedWrapperStmt freshId workerId n env
        ]
    Just (FnEffectDirect n), TcoExpr _ (Abs args body) ->
      let
        workerId = asEffectIdent freshId
        targetRef = TcoLocal (Just origId) lvl
        mbEffTco =
          if isSingleRec && hasEffectSelfTailCall targetRef n body then
            Just { ref: targetRef, ident: freshId, arity: n }
          else Nothing
      in
        [ codegenEffectWorkerStmt mbEffTco workerId env args body
        , codegenEffectWrapperStmt freshId workerId n env expr body
        ]
    _, _ ->
      [ jsConst (JsUserIdent freshId) (maybePure options (codegenExpr env expr)) ]

codegenPureWorkerStmt
  :: JsIdent
  -> CodegenEnv
  -> NonEmptyArray (Tuple (Maybe Ident) Level)
  -> TcoExpr
  -> JsStmt
codegenPureWorkerStmt workerId env args body =
  let
    result = freshNames RefStrict env args
  in
    jsConst workerId $
      JsArrow (JsUserIdent <$> NonEmptyArray.toArray result.value)
        (codegenBlockStatements pureMode result.accum body)

codegenCurriedWrapperStmt :: Ident -> JsIdent -> Int -> CodegenEnv -> JsStmt
codegenCurriedWrapperStmt ident workerId arity _ =
  let
    params = map (\ix -> JsGenIdent ("$a" <> show ix)) (Array.range 0 (arity - 1))
    call = JsCall (JsVar (Qualified Nothing workerId))
      (map (JsArrayVal <<< JsVar <<< Qualified Nothing) params)
  in
    jsConst (JsUserIdent ident) (jsCurriedFunction params [ JsReturn (Just call) ])

codegenEffectWorkerStmt
  :: Maybe EffectTcoTarget
  -> JsIdent
  -> CodegenEnv
  -> NonEmptyArray (Tuple (Maybe Ident) Level)
  -> TcoExpr
  -> JsStmt
codegenEffectWorkerStmt mbEffTco workerId env args body = case mbEffTco of
  Nothing ->
    let
      result = freshNames RefStrict env args
    in
      jsConst workerId $
        JsArrow (JsUserIdent <$> NonEmptyArray.toArray result.value)
          (codegenBlockStatements effectMode result.accum body)
  Just etco ->
    let
      { value: argNames, accum: env' } = freshNames RefStrict env args
      argIdents = mapWithIndex (Tuple <<< flip asTcoArgIdent etco.ident) argNames
      head = JsConst
        ( (\(Tuple arg var) -> Tuple (JsUserIdent var) (JsVar (Qualified Nothing arg))) <$>
            argIdents
        )
      argJsIdents = fst <$> argIdents
      bindings = (\arg -> Tuple arg (Just (JsVar (Qualified Nothing (asTcoCopyIdent arg))))) <$>
        argJsIdents
      loopMode = effectMode { effectTco = Just etco }
      loopBody = Array.cons head (codegenBlockStatements loopMode env' body)
    in
      jsConst workerId $
        JsArrow (asTcoCopyIdent <$> NonEmptyArray.toArray argJsIdents)
          [ JsLet bindings
          , JsWhile (JsBool true) loopBody
          ]

codegenEffectWrapperStmt
  :: Ident -> JsIdent -> Int -> CodegenEnv -> TcoExpr -> TcoExpr -> JsStmt
codegenEffectWrapperStmt ident workerId arity env fullExpr body =
  if isDirectlyEffectful body then
    let
      params = map (\ix -> JsGenIdent ("$a" <> show ix)) (Array.range 0 (arity - 1))
      call = JsCall (JsVar (Qualified Nothing workerId))
        (map (JsArrayVal <<< JsVar <<< Qualified Nothing) params)
      thunk = JsArrow [] [ JsReturn (Just call) ]
    in
      jsConst (JsUserIdent ident) (jsCurriedFunction params [ JsReturn (Just thunk) ])
  else
    jsConst (JsUserIdent ident) (codegenExpr env fullExpr)

codegenEffectTcoJump :: CodegenEnv -> Ident -> Array TcoExpr -> Array JsStmt
codegenEffectTcoJump env tcoIdent args =
  Array.snoc
    (mapWithIndex (\ix e -> jsAssignStmt (asTcoArgIdent ix tcoIdent) (codegenExpr env e)) args)
    JsContinue

inlineTailRecMEffect :: CodegenEnv -> TcoExpr -> TcoExpr -> JsExpr
inlineTailRecMEffect env fnExpr initExpr =
  let
    Tuple stateId env1 = genFresh "trm" env
    initLet = JsLet (NonEmptyArray.singleton (Tuple stateId (Just (codegenExpr env initExpr))))
    stateVar = JsVar (Qualified Nothing stateId)
  in
    case fnExpr of
      TcoExpr _ (Abs args body) | [ Tuple ident lvl ] <- NonEmptyArray.toArray args ->
        let
          Tuple paramId env2 = freshName RefStrict ident lvl env1
          paramBind = jsConst (JsUserIdent paramId) stateVar
          loopBody = Array.cons paramBind
            (codegenBlockStatements (effectMode { return = TailRecMStep stateId }) env2 body)
        in
          JsArrow [] [ initLet, JsWhile (JsBool true) loopBody ]
      _ ->
        let
          Tuple fnId env2 = genFresh "trmFn" env1
          fnBind = jsConst fnId (codegenExpr env fnExpr)
          stepExpr = JsCall (JsCall (JsVar (Qualified Nothing fnId)) [ JsArrayVal stateVar ]) []
          loopBody = codegenTailRecMStepFallback env2 stateId stepExpr
        in
          JsArrow [] [ fnBind, initLet, JsWhile (JsBool true) loopBody ]

codegenTailRecMStepPure :: CodegenEnv -> JsIdent -> TcoExpr -> Array JsStmt
codegenTailRecMStepPure env stateId tcoExpr = case tcoExpr of
  TcoExpr _
    ( CtorSaturated (Qualified (Just (ModuleName "Control.Monad.Rec.Class")) (Ident "Loop")) _ _ _
        [ Tuple _ next ]
    ) ->
    [ jsAssignStmt stateId (codegenExpr env next), JsContinue ]
  TcoExpr _
    ( CtorSaturated (Qualified (Just (ModuleName "Control.Monad.Rec.Class")) (Ident "Done")) _ _ _
        [ Tuple _ res ]
    ) ->
    [ JsReturn (Just (codegenExpr env res)) ]
  _ ->
    codegenTailRecMStepFallback env stateId (codegenExpr env tcoExpr)

codegenTailRecMStepFallback :: CodegenEnv -> JsIdent -> JsExpr -> Array JsStmt
codegenTailRecMStepFallback env@(CodegenEnv { ctorMeta }) stateId stepExpr =
  let
    Tuple stepId _ = genFresh "step" env
    stepVar = JsVar (Qualified Nothing stepId)
    loopTag = maybe 0 _.tag
      (Map.lookup (Qualified (Just (ModuleName "Control.Monad.Rec.Class")) (Ident "Loop")) ctorMeta)
  in
    [ jsConst stepId stepExpr
    , JsIf (JsBinary JsEq (JsProp stepVar "tag") (JsInt loopTag))
        [ jsAssignStmt stateId (JsProp stepVar "_1"), JsContinue ]
        []
    , JsReturn (Just (JsProp stepVar "_1"))
    ]

mkLoopCtx :: CodegenEnv -> ArrayLoops.LoopCtx CodegenEnv
mkLoopCtx env@(CodegenEnv { currentModule, verifiedContracts }) =
  { env
  , hasContract: \mn -> Set.member (ModuleName mn) verifiedContracts
  , genFresh
  , freshName: freshName RefStrict
  , codegenExpr
  , codegenBlockPure: codegenBlockStatements pureMode
  , codegenBindEffect
  , lookupPureWorker
  , lookupEffectWorker
  , ctorJust: \e val -> codegenCtor e (ModuleName "Data.Maybe") SumType (ProperName "Maybe")
      (Ident "Just")
      [ val ]
  , ctorNothing:
      JsVar
        ( Qualified
            ( if currentModule == ModuleName "Data.Maybe" then Nothing
              else Just (ModuleName "Data.Maybe")
            )
            (JsUserIdent (Ident "Nothing"))
        )
  , ctorRight: \e val -> codegenCtor e (ModuleName "Data.Either") SumType (ProperName "Either")
      (Ident "Right")
      [ val ]
  , ctorTuple: \e a b -> codegenCtor e (ModuleName "Data.Tuple") ProductType (ProperName "Tuple")
      (Ident "Tuple")
      [ a, b ]
  }
