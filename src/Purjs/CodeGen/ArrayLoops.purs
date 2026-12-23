-- | Contractual SHA-256-verified monomorphic JS loop lowering and array pipeline
-- | fusion (`Data.Functor`, `Data.Foldable`, `Data.FunctorWithIndex`, `Data.Array`,
-- | `Data.Traversable`, `Data.Eq`, `Data.String.CodeUnits`, `Data.String.Common`).
-- |
-- | Every intrinsic is gated on `ctx.hasContract "<ModuleName>"` (verified via
-- | SHA-256 in `Purjs.Foreign.Contracts`), automatically falling back to the
-- | module's `foreign.js` whenever a user supplies a custom implementation.
-- |
-- | Why this matters for V8/JSC JITs:
-- | 1. Shared FFI HOFs (`arrayMap`, `foldlArray`, `filterImpl`, `sortByImpl`) turn
-- |    megamorphic across >4 call sites, blocking TurboFan callback inlining and
-- |    forcing slow polymorphic KeyedLoadIC/KeyedStoreIC stubs. Emitting a
-- |    dedicated call-site `for` loop keeps every IC monomorphic to the exact
-- |    V8 ElementsKind (`PACKED_SMI`, `PACKED_DOUBLE`, `PACKED_ELEMENTS`) and
-- |    inlines lambda callbacks with zero closures.
-- | 2. Producer-consumer pipeline fusion (`foldl f z (mapWithIndex g xs)`,
-- |    `foldl f z (map g (range a b))`, `map f (filter p xs)`, etc.) eliminates
-- |    intermediate array allocations completely across arbitrary element types.
module Purjs.CodeGen.ArrayLoops
  ( LoopCtx
  , codegenArrayLength
  , tryInlineContractApp
  , tryInlineContractUncurriedApp
  ) where

import Prelude

import Data.Array.NonEmpty as NonEmptyArray
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Tuple (Tuple(..))
import Purjs.CodeGen.ContractIntrinsics as ContractIntrinsics
import Purjs.CodeGen.ContractIntrinsics.Strings as Strings
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import PureScript.Backend.Optimizer.Codegen.Tco (TcoExpr(..))
import PureScript.Backend.Optimizer.CoreFn (Ident(..), Literal(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Syntax
  ( BackendAccessor(..)
  , BackendOperator(..)
  , BackendOperator2(..)
  , BackendOperatorNum(..)
  , BackendOperatorOrd(..)
  , BackendSyntax(..)
  , Level
  )

type LoopCtx env =
  { env :: env
  , hasContract :: String -> Boolean
  , genFresh :: String -> env -> Tuple JsIdent env
  , freshName :: Maybe Ident -> Level -> env -> Tuple Ident env
  , codegenExpr :: env -> TcoExpr -> JsExpr
  , codegenBlockPure :: env -> TcoExpr -> Array JsStmt
  , codegenBindEffect :: env -> TcoExpr -> JsExpr
  , lookupPureWorker :: env -> TcoExpr -> Maybe { expr :: JsExpr, arity :: Int }
  , lookupEffectWorker :: env -> TcoExpr -> Maybe { expr :: JsExpr, arity :: Int }
  , ctorJust :: env -> JsExpr -> JsExpr
  , ctorNothing :: JsExpr
  , ctorRight :: env -> JsExpr -> JsExpr
  , ctorTuple :: env -> JsExpr -> JsExpr -> JsExpr
  }

data ArraySource
  = SrcArray TcoExpr
  | SrcJsExpr JsExpr
  | SrcCodePoints TcoExpr
  | SrcRange TcoExpr TcoExpr
  | SrcReplicate TcoExpr TcoExpr
  | SrcMap TcoExpr ArraySource
  | SrcMapWithIndex TcoExpr ArraySource
  | SrcFilter TcoExpr ArraySource

codegenArrayLength :: forall env. Boolean -> LoopCtx env -> TcoExpr -> JsExpr -> JsExpr
codegenArrayLength isRelease ctx argTco fallbackExpr
  | isRelease
  , ctx.hasContract "Data.String.CodePoints"
  , Just sTco <- Strings.matchCodePointsSource argTco =
      Strings.emitCodePointsLength ctx.genFresh ctx.codegenExpr ctx.env sTco
  | otherwise =
      JsProp fallbackExpr "length"

tryInlineContractApp :: forall env. LoopCtx env -> Qualified Ident -> Array TcoExpr -> Maybe JsExpr
tryInlineContractApp ctx (Qualified (Just (ModuleName mn)) (Ident fn)) args =
  case mn, fn, args of
    "Data.Foldable", "foldlArray", [ f, z, xs ] | ctx.hasContract "Data.Foldable" ->
      Just (emitFoldl ctx f z (extractSource ctx.hasContract xs))
    "Data.Array", "foldl", [ f, z, xs ] | ctx.hasContract "Data.Foldable" ->
      Just (emitFoldl ctx f z (extractSource ctx.hasContract xs))
    "Data.Foldable", "foldrArray", [ f, z, xs ] | ctx.hasContract "Data.Foldable" ->
      emitFoldr ctx f z (extractSource ctx.hasContract xs)
    "Data.Array", "foldr", [ f, z, xs ] | ctx.hasContract "Data.Foldable" ->
      emitFoldr ctx f z (extractSource ctx.hasContract xs)
    "Data.Functor", "arrayMap", [ f, xs ] | ctx.hasContract "Data.Functor" ->
      Just (emitMap ctx f (extractSource ctx.hasContract xs))
    "Data.FunctorWithIndex", "mapWithIndexArray", [ f, xs ]
      | ctx.hasContract "Data.FunctorWithIndex" ->
          Just (emitMapWithIndex ctx f (extractSource ctx.hasContract xs))
    "Data.Array", "mapWithIndex", [ f, xs ] | ctx.hasContract "Data.FunctorWithIndex" ->
      Just (emitMapWithIndex ctx f (extractSource ctx.hasContract xs))
    "Data.Array", "filter", [ p, xs ] | ctx.hasContract "Data.Array" ->
      Just (emitFilter ctx p (extractSource ctx.hasContract xs))
    "Data.Array", "zipWith", [ f, xs, ys ] | ctx.hasContract "Data.Array" ->
      Just (emitZipWith ctx f xs ys)
    "Data.Array", "any", [ p, xs ] | ctx.hasContract "Data.Array" ->
      Just (emitAnyAll ctx true p (extractSource ctx.hasContract xs))
    "Data.Array", "all", [ p, xs ] | ctx.hasContract "Data.Array" ->
      Just (emitAnyAll ctx false p (extractSource ctx.hasContract xs))
    "Data.Array", "slice", [ s, e, xs ] | ctx.hasContract "Data.Array" ->
      Just
        ( JsCall (JsProp (ctx.codegenExpr ctx.env xs) "slice")
            [ JsArrayVal (ctx.codegenExpr ctx.env s), JsArrayVal (ctx.codegenExpr ctx.env e) ]
        )
    "Data.Array", "reverse", [ xs ] | ctx.hasContract "Data.Array" ->
      Just (JsCall (JsProp (JsCall (JsProp (ctx.codegenExpr ctx.env xs) "slice") []) "reverse") [])
    "Data.Array", "sortBy", [ comp, xs ] | ctx.hasContract "Data.Array" ->
      Just (emitSortBy ctx comp xs)
    "Data.Eq", "eqArrayImpl", [ eqFn, xs, ys ] | ctx.hasContract "Data.Eq" ->
      Just (emitEqArray ctx eqFn xs ys)
    "Data.Traversable", "traverseArrayImpl", [ applyFn, mapFn, pureFn, f, xs ]
      | ctx.hasContract "Data.Traversable" ->
          emitTraverseArray ctx applyFn mapFn pureFn f (extractSource ctx.hasContract xs)
    "Data.Traversable", "traverseArrayImpl", [ applyFn, mapFn, pureFn, f ]
      | ctx.hasContract "Data.Traversable" ->
          emitTraverseArrayPartial ctx applyFn mapFn pureFn f
    "Data.String.CodeUnits", "length", [ s ] | ctx.hasContract "Data.String.CodeUnits" ->
      Just (JsProp (ctx.codegenExpr ctx.env s) "length")
    "Data.String.CodeUnits", "fromCharArray", [ a ] | ctx.hasContract "Data.String.CodeUnits" ->
      Just (JsCall (JsProp (ctx.codegenExpr ctx.env a) "join") [ JsArrayVal (JsString "") ])
    "Data.String.CodeUnits", "toCharArray", [ s ] | ctx.hasContract "Data.String.CodeUnits" ->
      Just (JsCall (JsProp (ctx.codegenExpr ctx.env s) "split") [ JsArrayVal (JsString "") ])
    "Data.String.CodeUnits", "singleton", [ c ] | ctx.hasContract "Data.String.CodeUnits" ->
      Just (ctx.codegenExpr ctx.env c)
    "Data.String.CodeUnits", "charAt", [ i, s ] | ctx.hasContract "Data.String.CodeUnits" ->
      Just (emitStringCharAt ctx i s)
    "Data.String.CodeUnits", "_charAt", [ justFn, nothingVal, i, s ]
      | ctx.hasContract "Data.String.CodeUnits"
      , isMaybeJustFn justFn && isMaybeNothingVal nothingVal ->
          Just (emitStringCharAt ctx i s)
    "Data.String.CodeUnits", "_indexOf", [ justFn, nothingVal, x, s ]
      | ctx.hasContract "Data.String.CodeUnits"
      , isMaybeJustFn justFn && isMaybeNothingVal nothingVal ->
          Just (emitStringIndexOf ctx x s)
    "Data.String.CodeUnits", "take", [ n, s ] | ctx.hasContract "Data.String.CodeUnits" ->
      Just
        ( JsCall (JsProp (ctx.codegenExpr ctx.env s) "substr")
            [ JsArrayVal (JsInt 0), JsArrayVal (ctx.codegenExpr ctx.env n) ]
        )
    "Data.String.CodeUnits", "drop", [ n, s ] | ctx.hasContract "Data.String.CodeUnits" ->
      Just
        ( JsCall (JsProp (ctx.codegenExpr ctx.env s) "substring")
            [ JsArrayVal (ctx.codegenExpr ctx.env n) ]
        )
    "Data.String.CodeUnits", "slice", [ b, e, s ] | ctx.hasContract "Data.String.CodeUnits" ->
      Just
        ( JsCall (JsProp (ctx.codegenExpr ctx.env s) "slice")
            [ JsArrayVal (ctx.codegenExpr ctx.env b), JsArrayVal (ctx.codegenExpr ctx.env e) ]
        )
    "Data.Enum", "toCharCode", [ c ] | ctx.hasContract "Data.Enum" ->
      Just (JsCall (JsProp (ctx.codegenExpr ctx.env c) "charCodeAt") [ JsArrayVal (JsInt 0) ])
    "Data.Enum", "fromCharCode", [ n ] | ctx.hasContract "Data.Enum" ->
      Just
        ( JsCall (JsProp (JsGlobal "String") "fromCharCode")
            [ JsArrayVal (ctx.codegenExpr ctx.env n) ]
        )
    "Foreign.Object", "union", [ l, r ] | ctx.hasContract "Foreign.Object" ->
      Just (emitObjUnion ctx l r)
    "Foreign.Object", "size", [ m ] | ctx.hasContract "Foreign.Object" ->
      Just
        ( JsProp
            (JsCall (JsProp (JsGlobal "Object") "keys") [ JsArrayVal (ctx.codegenExpr ctx.env m) ])
            "length"
        )
    "Foreign.Object", "fold", [ f, z, m ] | ctx.hasContract "Foreign.Object" ->
      Just (emitObjFold ctx f z m)
    "Foreign.Object", "_foldM", [ bindFn, f, mz, m ] | ctx.hasContract "Foreign.Object" ->
      emitObjFoldM ctx bindFn f mz m
    "Foreign.Object", "mapWithKey", [ f, m ] | ctx.hasContract "Foreign.Object" ->
      Just (emitObjMapWithKey ctx f m)
    "Foreign.Object", "filterWithKey", [ p, m ] | ctx.hasContract "Foreign.Object" ->
      Just (emitObjFilterWithKey ctx p m)
    "Foreign.Object", "filter", [ p, m ] | ctx.hasContract "Foreign.Object" ->
      Just (emitObjFilter ctx p m)
    "Foreign.Object", "all", [ p, m ] | ctx.hasContract "Foreign.Object" ->
      Just (emitObjAll ctx p m)
    "Foreign.Object", "toArrayWithKey", [ f, m ] | ctx.hasContract "Foreign.Object" ->
      Just (emitObjToArrayWithKey ctx f m)
    "Data.String.Common", "split", [ sep, s ] | ctx.hasContract "Data.String.Common" ->
      Just
        ( JsCall (JsProp (ctx.codegenExpr ctx.env s) "split")
            [ JsArrayVal (ctx.codegenExpr ctx.env sep) ]
        )
    "Data.String.Common", "toLower", [ s ] | ctx.hasContract "Data.String.Common" ->
      Just (JsCall (JsProp (ctx.codegenExpr ctx.env s) "toLowerCase") [])
    "Data.String.Common", "toUpper", [ s ] | ctx.hasContract "Data.String.Common" ->
      Just (JsCall (JsProp (ctx.codegenExpr ctx.env s) "toUpperCase") [])
    "Data.String.Common", "trim", [ s ] | ctx.hasContract "Data.String.Common" ->
      Just (JsCall (JsProp (ctx.codegenExpr ctx.env s) "trim") [])
    "Data.String.Common", "joinWith", [ sep, xs ] | ctx.hasContract "Data.String.Common" ->
      Just
        ( JsCall (JsProp (ctx.codegenExpr ctx.env xs) "join")
            [ JsArrayVal (ctx.codegenExpr ctx.env sep) ]
        )
    "Data.String.Common", "replace", [ a, b, s ] | ctx.hasContract "Data.String.Common" ->
      Just
        ( JsCall (JsProp (ctx.codegenExpr ctx.env s) "replace")
            [ JsArrayVal (ctx.codegenExpr ctx.env a), JsArrayVal (ctx.codegenExpr ctx.env b) ]
        )
    "Data.String.Common", "replaceAll", [ a, b, s ] | ctx.hasContract "Data.String.Common" ->
      Just
        ( JsCall (JsProp (ctx.codegenExpr ctx.env s) "replaceAll")
            [ JsArrayVal (ctx.codegenExpr ctx.env a), JsArrayVal (ctx.codegenExpr ctx.env b) ]
        )
    "Effect.Exception", "error", [ msg ] | ctx.hasContract "Effect.Exception" ->
      Just (JsNew (JsGlobal "Error") [ JsArrayVal (ctx.codegenExpr ctx.env msg) ])
    "Effect.Exception", "message", [ err ] | ctx.hasContract "Effect.Exception" ->
      Just (JsProp (ctx.codegenExpr ctx.env err) "message")
    "Effect.Exception", "name", [ err ] | ctx.hasContract "Effect.Exception" ->
      Just (JsBinary JsOr (JsProp (ctx.codegenExpr ctx.env err) "name") (JsString "Error"))
    _, _, _ -> ContractIntrinsics.tryInlineExtraApp (mkExtraCtx ctx)
      (Qualified (Just (ModuleName mn)) (Ident fn))
      args
tryInlineContractApp _ _ _ = Nothing

tryInlineContractUncurriedApp
  :: forall env. LoopCtx env -> Qualified Ident -> Array TcoExpr -> Maybe JsExpr
tryInlineContractUncurriedApp ctx (Qualified (Just (ModuleName mn)) (Ident fn)) args =
  case mn, fn, args of
    "Data.Array", "filterImpl", [ p, xs ] | ctx.hasContract "Data.Array" ->
      Just (emitFilter ctx p (extractSource ctx.hasContract xs))
    "Data.Array", "zipWithImpl", [ f, xs, ys ] | ctx.hasContract "Data.Array" ->
      Just (emitZipWith ctx f xs ys)
    "Data.Array", "anyImpl", [ p, xs ] | ctx.hasContract "Data.Array" ->
      Just (emitAnyAll ctx true p (extractSource ctx.hasContract xs))
    "Data.Array", "allImpl", [ p, xs ] | ctx.hasContract "Data.Array" ->
      Just (emitAnyAll ctx false p (extractSource ctx.hasContract xs))
    "Data.Array", "sliceImpl", [ s, e, xs ] | ctx.hasContract "Data.Array" ->
      Just
        ( JsCall (JsProp (ctx.codegenExpr ctx.env xs) "slice")
            [ JsArrayVal (ctx.codegenExpr ctx.env s), JsArrayVal (ctx.codegenExpr ctx.env e) ]
        )
    "Data.Array", "sortByImpl", [ comp, _, xs ] | ctx.hasContract "Data.Array" ->
      Just (emitSortBy ctx comp xs)
    "Foreign.Object", "_fmapObject", [ m, f ] | ctx.hasContract "Foreign.Object" ->
      Just (emitObjFmap ctx m f)
    "Foreign.Object", "_mapWithKey", [ m, f ] | ctx.hasContract "Foreign.Object" ->
      Just (emitObjMapWithKey ctx f m)
    _, _, _ -> ContractIntrinsics.tryInlineExtraUncurriedApp (mkExtraCtx ctx)
      (Qualified (Just (ModuleName mn)) (Ident fn))
      args
tryInlineContractUncurriedApp _ _ _ = Nothing

mkExtraCtx :: forall env. LoopCtx env -> ContractIntrinsics.ExtraCtx env
mkExtraCtx ctx =
  { env: ctx.env
  , hasContract: ctx.hasContract
  , genFresh: ctx.genFresh
  , codegenExpr: ctx.codegenExpr
  , ctorJust: ctx.ctorJust
  , ctorNothing: ctx.ctorNothing
  , ctorRight: ctx.ctorRight
  , applyPure1: \e fn arg -> applyCb1 ctx e (CbExpr fn) arg
  , hoistFn: \e pfx fn ->
      let
        Tuple h e' = hoistCb ctx e pfx fn
      in
        Tuple
          { setup: h.setup
          , call1: \e1 a -> applyCb1 ctx e1 h.cb a
          , call2: \e1 a b -> applyCb2 ctx e1 h.cb a b
          }
          e'
  }

extractSource :: (String -> Boolean) -> TcoExpr -> ArraySource
extractSource hasContract expr@(TcoExpr _ syn) = case syn of
  App (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Array")) (Ident "range")))) bs
    | [ s, e ] <- NonEmptyArray.toArray bs
    , hasContract "Data.Array" ->
        SrcRange s e
  UncurriedApp (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Array")) (Ident "rangeImpl"))))
    [ s, e ]
    | hasContract "Data.Array" ->
        SrcRange s e
  App (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Array")) (Ident "replicate")))) bs
    | [ n, v ] <- NonEmptyArray.toArray bs
    , hasContract "Data.Array" ->
        SrcReplicate n v
  UncurriedApp
    (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Array")) (Ident "replicateImpl"))))
    [ n, v ]
    | hasContract "Data.Array" ->
        SrcReplicate n v
  App (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Functor")) (Ident "arrayMap")))) bs
    | [ f, inner ] <- NonEmptyArray.toArray bs
    , hasContract "Data.Functor" ->
        SrcMap f (extractSource hasContract inner)
  App
    ( TcoExpr _
        (Var (Qualified (Just (ModuleName "Data.FunctorWithIndex")) (Ident "mapWithIndexArray")))
    )
    bs
    | [ f, inner ] <- NonEmptyArray.toArray bs
    , hasContract "Data.FunctorWithIndex" ->
        SrcMapWithIndex f (extractSource hasContract inner)
  App (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Array")) (Ident "mapWithIndex")))) bs
    | [ f, inner ] <- NonEmptyArray.toArray bs
    , hasContract "Data.FunctorWithIndex" ->
        SrcMapWithIndex f (extractSource hasContract inner)
  UncurriedApp (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Array")) (Ident "filterImpl"))))
    [ p, inner ]
    | hasContract "Data.Array" ->
        SrcFilter p (extractSource hasContract inner)
  App (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Array")) (Ident "filter")))) bs
    | [ p, inner ] <- NonEmptyArray.toArray bs
    , hasContract "Data.Array" ->
        SrcFilter p (extractSource hasContract inner)
  _
    | hasContract "Data.String.CodePoints"
    , Just sTco <- Strings.matchCodePointsSource expr ->
        SrcCodePoints sTco
    | otherwise ->
        SrcArray expr

sourceHasFilter :: ArraySource -> Boolean
sourceHasFilter = case _ of
  SrcArray _ -> false
  SrcJsExpr _ -> false
  SrcCodePoints _ -> true
  SrcRange _ _ -> false
  SrcReplicate _ _ -> false
  SrcMap _ inner -> sourceHasFilter inner
  SrcMapWithIndex _ inner -> sourceHasFilter inner
  SrcFilter _ _ -> true

-- | Emit a fused forward producer loop, providing both the current element
-- | expression and (when known statically with no filter) an optional `lenExpr`
-- | and current 0-based loop index `idxExpr` to the consumer.
type PipelineOutput env =
  { setup :: Array JsStmt
  , lenExpr :: Maybe JsExpr
  , buildLoop :: (env -> JsExpr -> Maybe JsExpr -> Array JsStmt) -> Array JsStmt
  }

buildForwardPipeline
  :: forall env. LoopCtx env -> env -> ArraySource -> Tuple (PipelineOutput env) env
buildForwardPipeline ctx env0 src = case src of
  SrcJsExpr arrExpr ->
    let
      Tuple arrId env1 = ctx.genFresh "arr" env0
      Tuple idxId env2 = ctx.genFresh "i" env1
      Tuple lenId env3 = ctx.genFresh "len" env2
      arrVar = JsVar (Qualified Nothing arrId)
      idxVar = JsVar (Qualified Nothing idxId)
      lenVar = JsVar (Qualified Nothing lenId)
      setup =
        [ mkConst arrId arrExpr
        , mkConst lenId (JsProp arrVar "length")
        ]
      buildLoop mkBody =
        [ JsFor
            { initIdent: idxId
            , initExpr: JsInt 0
            , endIdent: Nothing
            , cond: JsBinary JsLt idxVar lenVar
            , step: JsAssign idxVar (JsBinary JsAdd idxVar (JsInt 1))
            , body: mkBody env3 (JsIndex arrVar idxVar) (Just idxVar)
            }
        ]
    in
      Tuple { setup, lenExpr: Just lenVar, buildLoop } env3

  SrcArray arrTco ->
    buildForwardPipeline ctx env0 (SrcJsExpr (ctx.codegenExpr env0 arrTco))

  SrcCodePoints sTco ->
    Strings.buildCodePointsPipe ctx.genFresh ctx.codegenExpr env0 sTco

  SrcRange startTco endTco ->
    case startTco, endTco of
      TcoExpr _ (Lit (LitInt s)), TcoExpr _ (Lit (LitInt e)) | s <= e ->
        let
          Tuple idxId env1 = ctx.genFresh "i" env0
          idxVar = JsVar (Qualified Nothing idxId)
          lenVal = JsInt (e - s + 1)
          elExpr =
            if s == 0 then idxVar else JsBinary JsBitOr (JsBinary JsAdd idxVar (JsInt s)) (JsInt 0)
          buildLoop mkBody =
            [ JsFor
                { initIdent: idxId
                , initExpr: JsInt 0
                , endIdent: Nothing
                , cond: JsBinary JsLt idxVar lenVal
                , step: JsAssign idxVar (JsBinary JsAdd idxVar (JsInt 1))
                , body: mkBody env1 elExpr (Just idxVar)
                }
            ]
        in
          Tuple { setup: [], lenExpr: Just lenVal, buildLoop } env1
      _, _ ->
        let
          Tuple sId env1 = ctx.genFresh "rs" env0
          Tuple eId env2 = ctx.genFresh "re" env1
          Tuple stepId env3 = ctx.genFresh "rstep" env2
          Tuple lenId env4 = ctx.genFresh "len" env3
          Tuple idxId env5 = ctx.genFresh "i" env4
          Tuple curId env6 = ctx.genFresh "rv" env5
          sVar = JsVar (Qualified Nothing sId)
          eVar = JsVar (Qualified Nothing eId)
          stepVar = JsVar (Qualified Nothing stepId)
          lenVar = JsVar (Qualified Nothing lenId)
          idxVar = JsVar (Qualified Nothing idxId)
          curVar = JsVar (Qualified Nothing curId)
          stepExpr = JsTernary (JsBinary JsGt sVar eVar) (JsInt (-1)) (JsInt 1)
          lenExpr = JsBinary JsBitOr
            ( JsBinary JsAdd
                (JsBinary JsBitOr (JsBinary JsMul stepVar (JsBinary JsSub eVar sVar)) (JsInt 0))
                (JsInt 1)
            )
            (JsInt 0)
          setup =
            [ mkConst sId (ctx.codegenExpr env0 startTco)
            , mkConst eId (ctx.codegenExpr env0 endTco)
            , mkConst stepId stepExpr
            , mkConst lenId lenExpr
            , JsLet (NonEmptyArray.singleton (Tuple curId (Just sVar)))
            ]
          buildLoop mkBody =
            [ JsFor
                { initIdent: idxId
                , initExpr: JsInt 0
                , endIdent: Nothing
                , cond: JsBinary JsLt idxVar lenVar
                , step: JsAssign idxVar (JsBinary JsAdd idxVar (JsInt 1))
                , body:
                    let
                      elVar = curVar
                    in
                      mkBody env6 elVar (Just idxVar)
                        <>
                          [ JsExprStmt
                              ( JsAssign curVar
                                  (JsBinary JsBitOr (JsBinary JsAdd curVar stepVar) (JsInt 0))
                              )
                          ]
                }
            ]
        in
          Tuple { setup, lenExpr: Just lenVar, buildLoop } env6

  SrcReplicate countTco valTco ->
    let
      Tuple nId env1 = ctx.genFresh "rn" env0
      Tuple lenId env2 = ctx.genFresh "len" env1
      Tuple valId env3 = ctx.genFresh "rval" env2
      Tuple idxId env4 = ctx.genFresh "i" env3
      nVar = JsVar (Qualified Nothing nId)
      lenVar = JsVar (Qualified Nothing lenId)
      valVar = JsVar (Qualified Nothing valId)
      idxVar = JsVar (Qualified Nothing idxId)
      setup =
        [ mkConst nId (ctx.codegenExpr env0 countTco)
        , mkConst lenId (JsTernary (JsBinary JsLt nVar (JsInt 1)) (JsInt 0) nVar)
        , mkConst valId (ctx.codegenExpr env0 valTco)
        ]
      buildLoop mkBody =
        [ JsFor
            { initIdent: idxId
            , initExpr: JsInt 0
            , endIdent: Nothing
            , cond: JsBinary JsLt idxVar lenVar
            , step: JsAssign idxVar (JsBinary JsAdd idxVar (JsInt 1))
            , body: mkBody env4 valVar (Just idxVar)
            }
        ]
    in
      Tuple { setup, lenExpr: Just lenVar, buildLoop } env4

  SrcMap fnTco inner ->
    let
      Tuple cbHoist env1 = hoistCb ctx env0 "mf" fnTco
      Tuple innerPipe env2 = buildForwardPipeline ctx env1 inner
      buildLoop mkBody =
        innerPipe.buildLoop \envIn el mbIdx ->
          let
            applied = applyCb1 ctx envIn cbHoist.cb el
          in
            applied.prefix <> mkBody applied.env applied.expr mbIdx
    in
      Tuple
        { setup: cbHoist.setup <> innerPipe.setup
        , lenExpr: innerPipe.lenExpr
        , buildLoop
        }
        env2

  SrcMapWithIndex fnTco inner ->
    let
      Tuple cbHoist env1 = hoistCb ctx env0 "mwif" fnTco
      Tuple innerPipe env2 = buildForwardPipeline ctx env1 inner
      needsCounter = sourceHasFilter inner
      Tuple ctrSetup env3 =
        if needsCounter then
          let
            Tuple cId e' = ctx.genFresh "mwi" env2
          in
            Tuple
              { setup: [ JsLet (NonEmptyArray.singleton (Tuple cId (Just (JsInt 0)))) ]
              , mbCtr: Just cId
              }
              e'
        else
          Tuple { setup: [], mbCtr: Nothing } env2
      buildLoop mkBody =
        innerPipe.buildLoop \envIn el mbIdx -> case ctrSetup.mbCtr of
          Just cId ->
            let
              cVar = JsVar (Qualified Nothing cId)
              applied = applyCb2 ctx envIn cbHoist.cb cVar el
            in
              applied.prefix
                <> [ JsExprStmt (JsAssign cVar (JsBinary JsAdd cVar (JsInt 1))) ]
                <> mkBody applied.env applied.expr Nothing
          Nothing ->
            let
              idxExpr = case mbIdx of
                Just ix -> ix
                Nothing -> JsInt 0
              applied = applyCb2 ctx envIn cbHoist.cb idxExpr el
            in
              applied.prefix <> mkBody applied.env applied.expr mbIdx
    in
      Tuple
        { setup: cbHoist.setup <> innerPipe.setup <> ctrSetup.setup
        , lenExpr: innerPipe.lenExpr
        , buildLoop
        }
        env3

  SrcFilter predTco inner ->
    let
      Tuple cbHoist env1 = hoistCb ctx env0 "fp" predTco
      Tuple innerPipe env2 = buildForwardPipeline ctx env1 inner
      Tuple elId env3 = ctx.genFresh "fe" env2
      elVar = JsVar (Qualified Nothing elId)
      buildLoop mkBody =
        innerPipe.buildLoop \envIn el _ ->
          let
            needBind = not (isAtomJs el)
            bindStmts = if needBind then [ mkConst elId el ] else []
            elUse = if needBind then elVar else el
            applied = applyCb1 ctx envIn cbHoist.cb elUse
          in
            bindStmts <> applied.prefix <>
              [ JsIf applied.expr (mkBody applied.env elUse Nothing) [] ]
    in
      Tuple
        { setup: cbHoist.setup <> innerPipe.setup
        , lenExpr: Nothing
        , buildLoop
        }
        env3

-- | Consumer: `Data.Foldable.foldlArray(f)(z)(src)`
emitFoldl :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> ArraySource -> JsExpr
emitFoldl ctx fnTco initTco src =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "fl" fnTco
    Tuple accId env2 = ctx.genFresh "acc" env1
    accVar = JsVar (Qualified Nothing accId)
    Tuple pipe _ = buildForwardPipeline ctx env2 src
    accInit = JsLet (NonEmptyArray.singleton (Tuple accId (Just (ctx.codegenExpr ctx.env initTco))))
    loopStmts = pipe.buildLoop \envIn el _ ->
      let
        applied = applyCb2 ctx envIn cbHoist.cb accVar el
      in
        applied.prefix <> [ JsExprStmt (JsAssign accVar applied.expr) ]
  in
    JsCall
      ( JsArrow []
          (cbHoist.setup <> pipe.setup <> [ accInit ] <> loopStmts <> [ JsReturn (Just accVar) ])
      )
      []

-- | Consumer: `Data.Foldable.foldrArray(f)(z)(src)` (for non-filtered sources)
emitFoldr :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> ArraySource -> Maybe JsExpr
emitFoldr ctx fnTco initTco src = case src of
  SrcArray arrTco ->
    let
      Tuple cbHoist env1 = hoistCb ctx ctx.env "fr" fnTco
      Tuple arrId env2 = ctx.genFresh "arr" env1
      Tuple accId env3 = ctx.genFresh "acc" env2
      Tuple idxId env4 = ctx.genFresh "i" env3
      arrVar = JsVar (Qualified Nothing arrId)
      accVar = JsVar (Qualified Nothing accId)
      idxVar = JsVar (Qualified Nothing idxId)
      applied = applyCb2 ctx env4 cbHoist.cb (JsIndex arrVar idxVar) accVar
      stmts =
        cbHoist.setup
          <>
            [ mkConst arrId (ctx.codegenExpr ctx.env arrTco)
            , JsLet (NonEmptyArray.singleton (Tuple accId (Just (ctx.codegenExpr ctx.env initTco))))
            , JsFor
                { initIdent: idxId
                , initExpr: JsBinary JsSub (JsProp arrVar "length") (JsInt 1)
                , endIdent: Nothing
                , cond: JsBinary JsGte idxVar (JsInt 0)
                , step: JsAssign idxVar (JsBinary JsSub idxVar (JsInt 1))
                , body: applied.prefix <> [ JsExprStmt (JsAssign accVar applied.expr) ]
                }
            , JsReturn (Just accVar)
            ]
    in
      Just (JsCall (JsArrow [] stmts) [])
  _ -> Nothing

-- | Consumer: `Data.Functor.arrayMap(f)(src)`
emitMap :: forall env. LoopCtx env -> TcoExpr -> ArraySource -> JsExpr
emitMap ctx fnTco src =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "mf" fnTco
    Tuple resId env2 = ctx.genFresh "res" env1
    resVar = JsVar (Qualified Nothing resId)
    Tuple pipe _ = buildForwardPipeline ctx env2 src
    resInit = case pipe.lenExpr of
      Just lenE -> mkConst resId (JsNew (JsGlobal "Array") [ JsArrayVal lenE ])
      Nothing -> mkConst resId (JsArray [])
    loopStmts = pipe.buildLoop \envIn el mbIdx ->
      let
        applied = applyCb1 ctx envIn cbHoist.cb el
        writeStmt = case pipe.lenExpr, mbIdx of
          Just _, Just idxE -> JsExprStmt (JsAssign (JsIndex resVar idxE) applied.expr)
          _, _ -> JsExprStmt (JsCall (JsProp resVar "push") [ JsArrayVal applied.expr ])
      in
        applied.prefix <> [ writeStmt ]
  in
    JsCall
      ( JsArrow []
          (cbHoist.setup <> pipe.setup <> [ resInit ] <> loopStmts <> [ JsReturn (Just resVar) ])
      )
      []

-- | Consumer: `Data.FunctorWithIndex.mapWithIndexArray(f)(src)`
emitMapWithIndex :: forall env. LoopCtx env -> TcoExpr -> ArraySource -> JsExpr
emitMapWithIndex ctx fnTco src =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "mwif" fnTco
    Tuple resId env2 = ctx.genFresh "res" env1
    resVar = JsVar (Qualified Nothing resId)
    needsCtr = sourceHasFilter src
    Tuple ctrId env3 = ctx.genFresh "mwi" env2
    Tuple pipe _ = buildForwardPipeline ctx env3 src
    ctrVar = JsVar (Qualified Nothing ctrId)
    ctrInit =
      if needsCtr then [ JsLet (NonEmptyArray.singleton (Tuple ctrId (Just (JsInt 0)))) ]
      else []
    resInit = case pipe.lenExpr of
      Just lenE -> mkConst resId (JsNew (JsGlobal "Array") [ JsArrayVal lenE ])
      Nothing -> mkConst resId (JsArray [])
    loopStmts = pipe.buildLoop \envIn el mbIdx ->
      let
        idxE = if needsCtr then ctrVar else fromMaybe (JsInt 0) mbIdx
        applied = applyCb2 ctx envIn cbHoist.cb idxE el
        incCtr =
          if needsCtr then [ JsExprStmt (JsAssign ctrVar (JsBinary JsAdd ctrVar (JsInt 1))) ]
          else []
        writeStmt = case pipe.lenExpr, mbIdx of
          Just _, Just ix -> JsExprStmt (JsAssign (JsIndex resVar ix) applied.expr)
          _, _ -> JsExprStmt (JsCall (JsProp resVar "push") [ JsArrayVal applied.expr ])
      in
        applied.prefix <> incCtr <> [ writeStmt ]
  in
    JsCall
      ( JsArrow []
          ( cbHoist.setup <> pipe.setup <> ctrInit <> [ resInit ] <> loopStmts <>
              [ JsReturn (Just resVar) ]
          )
      )
      []

-- | Consumer: `Data.Array.filterImpl(p, src)`
emitFilter :: forall env. LoopCtx env -> TcoExpr -> ArraySource -> JsExpr
emitFilter ctx predTco src =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "fp" predTco
    Tuple resId env2 = ctx.genFresh "res" env1
    Tuple elId env3 = ctx.genFresh "fe" env2
    resVar = JsVar (Qualified Nothing resId)
    elVar = JsVar (Qualified Nothing elId)
    Tuple pipe _ = buildForwardPipeline ctx env3 src
    loopStmts = pipe.buildLoop \envIn el _ ->
      let
        needBind = not (isAtomJs el)
        bindStmts = if needBind then [ mkConst elId el ] else []
        elUse = if needBind then elVar else el
        applied = applyCb1 ctx envIn cbHoist.cb elUse
      in
        bindStmts <> applied.prefix
          <>
            [ JsIf applied.expr [ JsExprStmt (JsCall (JsProp resVar "push") [ JsArrayVal elUse ]) ]
                []
            ]
  in
    JsCall
      ( JsArrow []
          ( cbHoist.setup <> pipe.setup <> [ mkConst resId (JsArray []) ] <> loopStmts <>
              [ JsReturn (Just resVar) ]
          )
      )
      []

-- | Consumer: `Data.Array.zipWithImpl(f, xs, ys)`
emitZipWith :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> TcoExpr -> JsExpr
emitZipWith ctx fnTco xsTco ysTco =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "zf" fnTco
    Tuple xsId env2 = ctx.genFresh "xs" env1
    Tuple ysId env3 = ctx.genFresh "ys" env2
    Tuple lenId env4 = ctx.genFresh "len" env3
    Tuple resId env5 = ctx.genFresh "res" env4
    Tuple idxId env6 = ctx.genFresh "i" env5
    xsVar = JsVar (Qualified Nothing xsId)
    ysVar = JsVar (Qualified Nothing ysId)
    lenVar = JsVar (Qualified Nothing lenId)
    resVar = JsVar (Qualified Nothing resId)
    idxVar = JsVar (Qualified Nothing idxId)
    applied = applyCb2 ctx env6 cbHoist.cb (JsIndex xsVar idxVar) (JsIndex ysVar idxVar)
    stmts =
      cbHoist.setup
        <>
          [ mkConst xsId (ctx.codegenExpr ctx.env xsTco)
          , mkConst ysId (ctx.codegenExpr ctx.env ysTco)
          , mkConst lenId
              ( JsTernary
                  (JsBinary JsLt (JsProp xsVar "length") (JsProp ysVar "length"))
                  (JsProp xsVar "length")
                  (JsProp ysVar "length")
              )
          , mkConst resId (JsNew (JsGlobal "Array") [ JsArrayVal lenVar ])
          , JsFor
              { initIdent: idxId
              , initExpr: JsInt 0
              , endIdent: Nothing
              , cond: JsBinary JsLt idxVar lenVar
              , step: JsAssign idxVar (JsBinary JsAdd idxVar (JsInt 1))
              , body: applied.prefix <>
                  [ JsExprStmt (JsAssign (JsIndex resVar idxVar) applied.expr) ]
              }
          , JsReturn (Just resVar)
          ]
  in
    JsCall (JsArrow [] stmts) []

-- | Consumer: `Data.Array.anyImpl(p, src)` (`isAny = true`) / `allImpl` (`isAny = false`)
emitAnyAll :: forall env. LoopCtx env -> Boolean -> TcoExpr -> ArraySource -> JsExpr
emitAnyAll ctx isAny predTco src =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "ap" predTco
    Tuple pipe _ = buildForwardPipeline ctx env1 src
    loopStmts = pipe.buildLoop \envIn el _ ->
      let
        applied = applyCb1 ctx envIn cbHoist.cb el
        cond = if isAny then applied.expr else JsUnary JsNot applied.expr
      in
        applied.prefix <> [ JsIf cond [ JsReturn (Just (JsBool isAny)) ] [] ]
  in
    JsCall
      ( JsArrow []
          (cbHoist.setup <> pipe.setup <> loopStmts <> [ JsReturn (Just (JsBool (not isAny))) ])
      )
      []

-- | Consumer: `Data.Eq.eqArrayImpl(eqFn)(xs)(ys)`
emitEqArray :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> TcoExpr -> JsExpr
emitEqArray ctx eqFnTco xsTco ysTco =
  let
    primEq = isPrimEqFn eqFnTco
    Tuple cbHoist env1 =
      if primEq then Tuple { setup: [], cb: CbExpr eqFnTco } ctx.env
      else hoistCb ctx ctx.env "eq" eqFnTco
    Tuple xsId env2 = ctx.genFresh "xs" env1
    Tuple ysId env3 = ctx.genFresh "ys" env2
    Tuple lenId env4 = ctx.genFresh "len" env3
    Tuple idxId env5 = ctx.genFresh "i" env4
    xsVar = JsVar (Qualified Nothing xsId)
    ysVar = JsVar (Qualified Nothing ysId)
    lenVar = JsVar (Qualified Nothing lenId)
    idxVar = JsVar (Qualified Nothing idxId)
    aEl = JsIndex xsVar idxVar
    bEl = JsIndex ysVar idxVar
    cmpBody =
      if primEq then
        [ JsIf (JsBinary JsNotEq aEl bEl) [ JsReturn (Just (JsBool false)) ] [] ]
      else
        let
          applied = applyCb2 ctx env5 cbHoist.cb aEl bEl
        in
          applied.prefix
            <> [ JsIf (JsUnary JsNot applied.expr) [ JsReturn (Just (JsBool false)) ] [] ]
    stmts =
      cbHoist.setup
        <>
          [ mkConst xsId (ctx.codegenExpr ctx.env xsTco)
          , mkConst ysId (ctx.codegenExpr ctx.env ysTco)
          , mkConst lenId (JsProp xsVar "length")
          , JsIf (JsBinary JsNotEq lenVar (JsProp ysVar "length"))
              [ JsReturn (Just (JsBool false)) ]
              []
          , JsFor
              { initIdent: idxId
              , initExpr: JsInt 0
              , endIdent: Nothing
              , cond: JsBinary JsLt idxVar lenVar
              , step: JsAssign idxVar (JsBinary JsAdd idxVar (JsInt 1))
              , body: cmpBody
              }
          , JsReturn (Just (JsBool true))
          ]
  in
    JsCall (JsArrow [] stmts) []

isPrimEqFn :: TcoExpr -> Boolean
isPrimEqFn (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Data.Eq")) (Ident name)) ->
    name == "eqIntImpl" || name == "eqNumberImpl" || name == "eqStringImpl"
      || name == "eqCharImpl"
      || name == "eqBooleanImpl"
  Accessor (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Eq")) (Ident name)))) (GetProp "eq") ->
    name == "eqInt" || name == "eqNumber" || name == "eqString"
      || name == "eqChar"
      || name == "eqBoolean"
  Abs args (TcoExpr _ (PrimOp (Op2 op (TcoExpr _ (Local _ l1)) (TcoExpr _ (Local _ l2))))) ->
    case NonEmptyArray.toArray args of
      [ Tuple _ p1, Tuple _ p2 ] ->
        ((l1 == p1 && l2 == p2) || (l1 == p2 && l2 == p1)) && isOrdEqOp op
      _ -> false
  _ -> false
  where
  isOrdEqOp = case _ of
    OpIntOrd OpEq -> true
    OpNumberOrd OpEq -> true
    OpStringOrd OpEq -> true
    OpCharOrd OpEq -> true
    OpBooleanOrd OpEq -> true
    _ -> false

-- | Consumer: `Data.Array.sortBy(comp)(xs)` / `sortByImpl(comp, fromOrd, xs)`
-- | Uses ES2019+ spec-stable `Array.prototype.sort` on a fresh `.slice()` copy
-- | with a monomorphic call-site comparator, preserving purity, stability, and
-- | exact IEEE-754 `NaN` / `-0.0` semantics.
emitSortBy :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitSortBy ctx compTco xsTco =
  let
    Tuple xsId env1 = ctx.genFresh "xs" ctx.env
    xsVar = JsVar (Qualified Nothing xsId)
    Tuple cmpSetup _ = buildSortComparator ctx env1 compTco
    sortCall = JsCall (JsProp (JsCall (JsProp xsVar "slice") []) "sort") [ JsArrayVal cmpSetup.fn ]
    stmts =
      [ mkConst xsId (ctx.codegenExpr ctx.env xsTco)
      , JsIf (JsBinary JsLt (JsProp xsVar "length") (JsInt 2)) [ JsReturn (Just xsVar) ] []
      ]
        <> cmpSetup.setup
        <> [ JsReturn (Just sortCall) ]
  in
    JsCall (JsArrow [] stmts) []

data PrimCmpKind = CmpIntFast | CmpGenericPrim

matchPrimOrdCompare :: TcoExpr -> Maybe PrimCmpKind
matchPrimOrdCompare (TcoExpr _ syn) = case syn of
  Accessor (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Ord")) (Ident name))))
    (GetProp "compare") ->
    case name of
      "ordInt" -> Just CmpIntFast
      "ordNumber" -> Just CmpGenericPrim
      "ordString" -> Just CmpGenericPrim
      "ordChar" -> Just CmpGenericPrim
      "ordBoolean" -> Just CmpGenericPrim
      _ -> Nothing
  App (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Ord")) (Ident name)))) bs
    | [ TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Ordering")) (Ident "LT")))
      , TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Ordering")) (Ident "EQ")))
      , TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Ordering")) (Ident "GT")))
      ] <- NonEmptyArray.toArray bs ->
        case name of
          "ordIntImpl" -> Just CmpIntFast
          "ordNumberImpl" -> Just CmpGenericPrim
          "ordStringImpl" -> Just CmpGenericPrim
          "ordCharImpl" -> Just CmpGenericPrim
          "ordBooleanImpl" -> Just CmpGenericPrim
          _ -> Nothing
  _ -> Nothing

buildSortComparator
  :: forall env. LoopCtx env -> env -> TcoExpr -> Tuple { setup :: Array JsStmt, fn :: JsExpr } env
buildSortComparator ctx env0 compTco = case matchPrimOrdCompare compTco of
  Just CmpIntFast ->
    let
      Tuple aId env1 = ctx.genFresh "sa" env0
      Tuple bId env2 = ctx.genFresh "sb" env1
      aVar = JsVar (Qualified Nothing aId)
      bVar = JsVar (Qualified Nothing bId)
    in
      Tuple { setup: [], fn: JsArrow [ aId, bId ] [ JsReturn (Just (JsBinary JsSub aVar bVar)) ] }
        env2
  Just CmpGenericPrim ->
    let
      Tuple aId env1 = ctx.genFresh "sa" env0
      Tuple bId env2 = ctx.genFresh "sb" env1
      aVar = JsVar (Qualified Nothing aId)
      bVar = JsVar (Qualified Nothing bId)
      body = JsTernary (JsBinary JsLt aVar bVar) (JsInt (-1))
        (JsTernary (JsBinary JsEq aVar bVar) (JsInt 0) (JsInt 1))
    in
      Tuple { setup: [], fn: JsArrow [ aId, bId ] [ JsReturn (Just body) ] } env2
  Nothing -> case compTco of
    -- Direct comparing pattern: `(x) => (y) => ordPrim.compare(fx)(fy)`
    TcoExpr _ (Abs args (TcoExpr _ (App fnCall callArgs)))
      | [ Tuple p1 l1, Tuple p2 l2 ] <- NonEmptyArray.toArray args
      , [ arg1, arg2 ] <- NonEmptyArray.toArray callArgs
      , Just kind <- matchPrimOrdCompare fnCall ->
          let
            Tuple id1 env1 = ctx.freshName p1 l1 env0
            Tuple id2 env2 = ctx.freshName p2 l2 env1
            e1 = ctx.codegenExpr env2 arg1
            e2 = ctx.codegenExpr env2 arg2
          in
            case kind of
              CmpIntFast ->
                Tuple
                  { setup: []
                  , fn: JsArrow [ JsUserIdent id1, JsUserIdent id2 ]
                      [ JsReturn (Just (JsBinary JsSub e1 e2)) ]
                  }
                  env2
              CmpGenericPrim ->
                let
                  Tuple lId env3 = ctx.genFresh "sl" env2
                  Tuple rId env4 = ctx.genFresh "sr" env3
                  lVar = JsVar (Qualified Nothing lId)
                  rVar = JsVar (Qualified Nothing rId)
                  cmpExpr = JsTernary (JsBinary JsLt lVar rVar) (JsInt (-1))
                    (JsTernary (JsBinary JsEq lVar rVar) (JsInt 0) (JsInt 1))
                in
                  Tuple
                    { setup: []
                    , fn: JsArrow [ JsUserIdent id1, JsUserIdent id2 ]
                        [ mkConst lId e1, mkConst rId e2, JsReturn (Just cmpExpr) ]
                    }
                    env4
    _ ->
      let
        Tuple cbHoist env1 = hoistCb ctx env0 "cmp" compTco
        Tuple aId env2 = ctx.genFresh "sa" env1
        Tuple bId env3 = ctx.genFresh "sb" env2
        Tuple cId env4 = ctx.genFresh "sc" env3
        aVar = JsVar (Qualified Nothing aId)
        bVar = JsVar (Qualified Nothing bId)
        cVar = JsVar (Qualified Nothing cId)
        applied = applyCb2 ctx env4 cbHoist.cb aVar bVar
        ret = JsTernary (JsBinary JsEq cVar (JsInt 0)) (JsInt (-1))
          (JsTernary (JsBinary JsEq cVar (JsInt 2)) (JsInt 0) (JsInt 1))
      in
        Tuple
          { setup: cbHoist.setup
          , fn: JsArrow [ aId, bId ]
              (applied.prefix <> [ mkConst cId applied.expr, JsReturn (Just ret) ])
          }
          env4

-- | Consumer: `Data.Traversable.traverseArrayImpl(apply)(map)(pure)(f)(src)`
-- | Specializes Maybe, Either, Effect/ST, Identity, and associative Const
-- | traversals into single linear loops (replacing divide-and-conquer `concat2`).
emitTraverseArrayPartial
  :: forall env
   . LoopCtx env
  -> TcoExpr
  -> TcoExpr
  -> TcoExpr
  -> TcoExpr
  -> Maybe JsExpr
emitTraverseArrayPartial ctx applyFn mapFn pureFn fTco =
  let
    Tuple xsId env1 = ctx.genFresh "xs" ctx.env
    xsVar = JsVar (Qualified Nothing xsId)
    ctx1 = ctx { env = env1 }
  in
    map (\body -> JsArrow [ xsId ] [ JsReturn (Just body) ])
      (emitTraverseArray ctx1 applyFn mapFn pureFn fTco (SrcJsExpr xsVar))

emitTraverseArray
  :: forall env
   . LoopCtx env
  -> TcoExpr
  -> TcoExpr
  -> TcoExpr
  -> TcoExpr
  -> ArraySource
  -> Maybe JsExpr
emitTraverseArray ctx applyFn mapFn pureFn fTco src
  | isMaybePure pureFn =
      Just
        ( emitTraverseShortCircuit ctx (\stepVar -> JsBinary JsEq stepVar ctx.ctorNothing)
            (\e -> ctx.ctorJust ctx.env e)
            (\_ -> ctx.ctorNothing)
            fTco
            src
        )
  | isEitherPure pureFn =
      Just
        ( emitTraverseShortCircuit ctx (\stepVar -> JsBinary JsEq (JsProp stepVar "tag") (JsInt 0))
            (\e -> ctx.ctorRight ctx.env e)
            identity
            fTco
            src
        )
  | isEffectPure pureFn =
      Just (emitTraverseEffect ctx fTco src)
  | isIdentityApplicative applyFn mapFn pureFn =
      Just (emitMap ctx fTco src)
  | Just { zeroExpr, op } <- matchAssociativeConst applyFn mapFn pureFn =
      Just (emitTraverseConst ctx zeroExpr op fTco src)
  | otherwise =
      Nothing

isMaybePure :: TcoExpr -> Boolean
isMaybePure (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just")) -> true
  Abs args
    ( TcoExpr _
        ( CtorSaturated (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just")) _ _ _
            [ Tuple _ (TcoExpr _ (Local _ l)) ]
        )
    ) ->
    case NonEmptyArray.toArray args of
      [ Tuple _ p ] -> p == l
      _ -> false
  _ -> false

isEitherPure :: TcoExpr -> Boolean
isEitherPure (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Data.Either")) (Ident "Right")) -> true
  Abs args
    ( TcoExpr _
        ( CtorSaturated (Qualified (Just (ModuleName "Data.Either")) (Ident "Right")) _ _ _
            [ Tuple _ (TcoExpr _ (Local _ l)) ]
        )
    ) ->
    case NonEmptyArray.toArray args of
      [ Tuple _ p ] -> p == l
      _ -> false
  _ -> false

isEffectPure :: TcoExpr -> Boolean
isEffectPure (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Effect")) (Ident "pureE")) -> true
  Var (Qualified (Just (ModuleName "Control.Monad.ST.Internal")) (Ident "pure_")) -> true
  Accessor (TcoExpr _ (Var (Qualified (Just (ModuleName "Effect")) (Ident "applicativeEffect"))))
    (GetProp "pure") -> true
  Accessor
    ( TcoExpr _
        (Var (Qualified (Just (ModuleName "Control.Monad.ST.Internal")) (Ident "applicativeST")))
    )
    (GetProp "pure") -> true
  Abs args (TcoExpr _ (EffectPure (TcoExpr _ (Local _ l)))) ->
    case NonEmptyArray.toArray args of
      [ Tuple _ p ] -> p == l
      _ -> false
  _ -> false

isIdentityApplicative :: TcoExpr -> TcoExpr -> TcoExpr -> Boolean
isIdentityApplicative applyFn mapFn pureFn =
  isIdLam pureFn && isAppLam mapFn && isAppLam applyFn
  where
  isIdLam (TcoExpr _ syn) = case syn of
    Abs args (TcoExpr _ (Local _ l)) ->
      case NonEmptyArray.toArray args of
        [ Tuple _ p ] -> p == l
        _ -> false
    _ -> false

  isAppLam (TcoExpr _ syn) = case syn of
    Abs args (TcoExpr _ (App (TcoExpr _ (Local _ lf)) bs)) ->
      case NonEmptyArray.toArray args, NonEmptyArray.toArray bs of
        [ Tuple _ p1, Tuple _ p2 ], [ TcoExpr _ (Local _ la) ] -> lf == p1 && la == p2
        _, _ -> false
    _ -> false

data AssocConstOp = AssocIntAdd | AssocIntMul | AssocBoolAnd | AssocBoolOr | AssocStrAppend

matchAssociativeConst
  :: TcoExpr -> TcoExpr -> TcoExpr -> Maybe { zeroExpr :: TcoExpr, op :: AssocConstOp }
matchAssociativeConst applyFn mapFn pureFn = case mapFn, pureFn, applyFn of
  TcoExpr _ (Abs mArgs (TcoExpr _ (Local _ ml))),
  TcoExpr _ (Abs pArgs zeroExpr),
  TcoExpr _
    (Abs aArgs (TcoExpr _ (PrimOp (Op2 op (TcoExpr _ (Local _ l1)) (TcoExpr _ (Local _ l2))))))
    | [ _, Tuple _ mp2 ] <- NonEmptyArray.toArray mArgs
    , mp2 == ml
    , [ _ ] <- NonEmptyArray.toArray pArgs
    , [ Tuple _ ap1, Tuple _ ap2 ] <- NonEmptyArray.toArray aArgs
    , l1 == ap1 && l2 == ap2 ->
        case op of
          OpIntNum OpAdd -> Just { zeroExpr, op: AssocIntAdd }
          OpIntNum OpMultiply -> Just { zeroExpr, op: AssocIntMul }
          OpBooleanAnd -> Just { zeroExpr, op: AssocBoolAnd }
          OpBooleanOr -> Just { zeroExpr, op: AssocBoolOr }
          OpStringAppend -> Just { zeroExpr, op: AssocStrAppend }
          _ -> Nothing
  _, _, _ -> Nothing

emitTraverseShortCircuit
  :: forall env
   . LoopCtx env
  -> (JsExpr -> JsExpr)
  -> (JsExpr -> JsExpr)
  -> (JsExpr -> JsExpr)
  -> TcoExpr
  -> ArraySource
  -> JsExpr
emitTraverseShortCircuit ctx isFailCond wrapOk wrapFail fTco src =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "tf" fTco
    Tuple resId env2 = ctx.genFresh "res" env1
    Tuple stepId env3 = ctx.genFresh "tr" env2
    resVar = JsVar (Qualified Nothing resId)
    stepVar = JsVar (Qualified Nothing stepId)
    Tuple pipe _ = buildForwardPipeline ctx env3 src
    resInit = case pipe.lenExpr of
      Just lenE -> mkConst resId (JsNew (JsGlobal "Array") [ JsArrayVal lenE ])
      Nothing -> mkConst resId (JsArray [])
    loopStmts = pipe.buildLoop \envIn el mbIdx ->
      let
        applied = applyCb1 ctx envIn cbHoist.cb el
        writeStmt = case pipe.lenExpr, mbIdx of
          Just _, Just idxE -> JsExprStmt (JsAssign (JsIndex resVar idxE) (JsProp stepVar "_1"))
          _, _ -> JsExprStmt (JsCall (JsProp resVar "push") [ JsArrayVal (JsProp stepVar "_1") ])
      in
        applied.prefix
          <>
            [ mkConst stepId applied.expr
            , JsIf (isFailCond stepVar)
                [ JsReturn (Just (wrapFail stepVar)) ]
                []
            , writeStmt
            ]
  in
    JsCall
      ( JsArrow []
          ( cbHoist.setup <> pipe.setup <> [ resInit ] <> loopStmts <>
              [ JsReturn (Just (wrapOk resVar)) ]
          )
      )
      []

emitTraverseEffect :: forall env. LoopCtx env -> TcoExpr -> ArraySource -> JsExpr
emitTraverseEffect ctx fTco src =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "tef" fTco
    Tuple resId env2 = ctx.genFresh "res" env1
    resVar = JsVar (Qualified Nothing resId)
    Tuple pipe _ = buildForwardPipeline ctx env2 src
    resInit = case pipe.lenExpr of
      Just lenE -> mkConst resId (JsNew (JsGlobal "Array") [ JsArrayVal lenE ])
      Nothing -> mkConst resId (JsArray [])
    loopStmts = pipe.buildLoop \envIn el mbIdx ->
      let
        applied = applyEffectCb1 ctx envIn cbHoist.cb el
        writeStmt = case pipe.lenExpr, mbIdx of
          Just _, Just idxE -> JsExprStmt (JsAssign (JsIndex resVar idxE) applied.expr)
          _, _ -> JsExprStmt (JsCall (JsProp resVar "push") [ JsArrayVal applied.expr ])
      in
        applied.prefix <> [ writeStmt ]
  in
    JsArrow []
      (cbHoist.setup <> pipe.setup <> [ resInit ] <> loopStmts <> [ JsReturn (Just resVar) ])

emitTraverseConst
  :: forall env. LoopCtx env -> TcoExpr -> AssocConstOp -> TcoExpr -> ArraySource -> JsExpr
emitTraverseConst ctx zeroTco op fTco src =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "tcf" fTco
    Tuple accId env2 = ctx.genFresh "acc" env1
    accVar = JsVar (Qualified Nothing accId)
    Tuple pipe _ = buildForwardPipeline ctx env2 src
    accInit = JsLet (NonEmptyArray.singleton (Tuple accId (Just (ctx.codegenExpr ctx.env zeroTco))))
    combine lhs rhs = case op of
      AssocIntAdd -> JsBinary JsBitOr (JsBinary JsAdd lhs rhs) (JsInt 0)
      AssocIntMul -> JsBinary JsBitOr (JsBinary JsMul lhs rhs) (JsInt 0)
      AssocBoolAnd -> JsBinary JsAnd lhs rhs
      AssocBoolOr -> JsBinary JsOr lhs rhs
      AssocStrAppend -> JsBinary JsAdd lhs rhs
    loopStmts = pipe.buildLoop \envIn el _ ->
      let
        applied = applyCb1 ctx envIn cbHoist.cb el
      in
        applied.prefix <> [ JsExprStmt (JsAssign accVar (combine accVar applied.expr)) ]
  in
    JsCall
      ( JsArrow []
          (cbHoist.setup <> pipe.setup <> [ accInit ] <> loopStmts <> [ JsReturn (Just accVar) ])
      )
      []

-- Callback hoisting and direct beta-reduction helpers

data HoistedCb
  = CbExpr TcoExpr
  | CbVar JsIdent

hoistCb
  :: forall env
   . LoopCtx env
  -> env
  -> String
  -> TcoExpr
  -> Tuple { setup :: Array JsStmt, cb :: HoistedCb } env
hoistCb ctx env prefix fnTco = case fnTco of
  TcoExpr _ (Abs _ _) -> Tuple { setup: [], cb: CbExpr fnTco } env
  TcoExpr _ (Var _) -> Tuple { setup: [], cb: CbExpr fnTco } env
  TcoExpr _ (Local _ _) -> Tuple { setup: [], cb: CbExpr fnTco } env
  _ ->
    let
      Tuple id env' = ctx.genFresh prefix env
    in
      Tuple { setup: [ mkConst id (ctx.codegenExpr env fnTco) ], cb: CbVar id } env'

applyCb1
  :: forall env
   . LoopCtx env
  -> env
  -> HoistedCb
  -> JsExpr
  -> { env :: env, prefix :: Array JsStmt, expr :: JsExpr }
applyCb1 ctx env cb arg = case cb of
  CbVar id ->
    { env, prefix: [], expr: JsCall (JsVar (Qualified Nothing id)) [ JsArrayVal arg ] }
  CbExpr fnTco -> case fnTco of
    TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Either")) (Ident "Right"))) ->
      { env, prefix: [], expr: ctx.ctorRight env arg }
    TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just"))) ->
      { env, prefix: [], expr: ctx.ctorJust env arg }
    TcoExpr _ (Abs args body) | [ Tuple pId pLvl ] <- NonEmptyArray.toArray args ->
      let
        Tuple pFresh env1 = ctx.freshName pId pLvl env
        bindStmts = [ mkConst (JsUserIdent pFresh) arg ]
      in
        { env: env1, prefix: bindStmts, expr: evalPureBody ctx env1 body }
    _ ->
      { env, prefix: [], expr: JsCall (ctx.codegenExpr env fnTco) [ JsArrayVal arg ] }

applyEffectCb1
  :: forall env
   . LoopCtx env
  -> env
  -> HoistedCb
  -> JsExpr
  -> { env :: env, prefix :: Array JsStmt, expr :: JsExpr }
applyEffectCb1 ctx env cb arg = case cb of
  CbVar id ->
    { env, prefix: [], expr: JsCall (JsCall (JsVar (Qualified Nothing id)) [ JsArrayVal arg ]) [] }
  CbExpr fnTco -> case fnTco of
    TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Either")) (Ident "Right"))) ->
      { env, prefix: [], expr: ctx.ctorRight env arg }
    TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just"))) ->
      { env, prefix: [], expr: ctx.ctorJust env arg }
    TcoExpr _ (Abs args body) | [ Tuple pId pLvl ] <- NonEmptyArray.toArray args ->
      let
        Tuple pFresh env1 = ctx.freshName pId pLvl env
        bindStmts = [ mkConst (JsUserIdent pFresh) arg ]
      in
        { env: env1, prefix: bindStmts, expr: ctx.codegenBindEffect env1 body }
    _ -> case ctx.lookupEffectWorker env fnTco of
      Just { expr: workerExpr, arity: 1 } ->
        { env, prefix: [], expr: JsCall workerExpr [ JsArrayVal arg ] }
      _ ->
        { env, prefix: [], expr: JsCall (JsCall (ctx.codegenExpr env fnTco) [ JsArrayVal arg ]) [] }

applyCb2
  :: forall env
   . LoopCtx env
  -> env
  -> HoistedCb
  -> JsExpr
  -> JsExpr
  -> { env :: env, prefix :: Array JsStmt, expr :: JsExpr }
applyCb2 ctx env cb arg1 arg2 = case cb of
  CbVar id ->
    { env
    , prefix: []
    , expr: JsCall (JsCall (JsVar (Qualified Nothing id)) [ JsArrayVal arg1 ]) [ JsArrayVal arg2 ]
    }
  CbExpr fnTco -> case fnTco of
    TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Tuple")) (Ident "Tuple"))) ->
      { env, prefix: [], expr: ctx.ctorTuple env arg1 arg2 }
    TcoExpr _ (Abs args body) | [ Tuple p1 l1, Tuple p2 l2 ] <- NonEmptyArray.toArray args ->
      let
        Tuple id1 env1 = ctx.freshName p1 l1 env
        Tuple id2 env2 = ctx.freshName p2 l2 env1
        bindStmts = [ mkConst (JsUserIdent id1) arg1, mkConst (JsUserIdent id2) arg2 ]
      in
        { env: env2, prefix: bindStmts, expr: evalPureBody ctx env2 body }
    _ -> case ctx.lookupPureWorker env fnTco of
      Just { expr: workerExpr, arity: 2 } ->
        { env, prefix: [], expr: JsCall workerExpr [ JsArrayVal arg1, JsArrayVal arg2 ] }
      _ ->
        { env
        , prefix: []
        , expr: JsCall (JsCall (ctx.codegenExpr env fnTco) [ JsArrayVal arg1 ]) [ JsArrayVal arg2 ]
        }

evalPureBody :: forall env. LoopCtx env -> env -> TcoExpr -> JsExpr
evalPureBody ctx env body@(TcoExpr _ syn) = case syn of
  Branch _ _ -> JsCall (JsArrow [] (ctx.codegenBlockPure env body)) []
  Let _ _ _ _ -> JsCall (JsArrow [] (ctx.codegenBlockPure env body)) []
  LetRec _ _ _ -> JsCall (JsArrow [] (ctx.codegenBlockPure env body)) []
  _ -> ctx.codegenExpr env body

isAtomJs :: JsExpr -> Boolean
isAtomJs = case _ of
  JsVar _ -> true
  JsInt _ -> true
  JsNumber _ -> true
  JsString _ -> true
  JsBool _ -> true
  JsNull -> true
  JsUndefined -> true
  _ -> false

mkConst :: JsIdent -> JsExpr -> JsStmt
mkConst id e = JsConst (NonEmptyArray.singleton (Tuple id e))

-- String & Foreign.Object contractual intrinsics

isMaybeJustFn :: TcoExpr -> Boolean
isMaybeJustFn (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just")) -> true
  _ -> false

isMaybeNothingVal :: TcoExpr -> Boolean
isMaybeNothingVal (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Nothing")) -> true
  _ -> false

emitStringCharAt :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitStringCharAt ctx iTco sTco =
  let
    iExpr = ctx.codegenExpr ctx.env iTco
    sExpr = ctx.codegenExpr ctx.env sTco
  in
    if isAtomJs iExpr && isAtomJs sExpr then
      JsTernary
        ( JsBinary JsAnd (JsBinary JsGte iExpr (JsInt 0))
            (JsBinary JsLt iExpr (JsProp sExpr "length"))
        )
        (ctx.ctorJust ctx.env (JsCall (JsProp sExpr "charAt") [ JsArrayVal iExpr ]))
        ctx.ctorNothing
    else
      let
        Tuple iId env1 = ctx.genFresh "ci" ctx.env
        Tuple sId _ = ctx.genFresh "cs" env1
        iVar = JsVar (Qualified Nothing iId)
        sVar = JsVar (Qualified Nothing sId)
      in
        JsCall
          ( JsArrow []
              [ mkConst iId iExpr
              , mkConst sId sExpr
              , JsReturn
                  ( Just
                      ( JsTernary
                          ( JsBinary JsAnd (JsBinary JsGte iVar (JsInt 0))
                              (JsBinary JsLt iVar (JsProp sVar "length"))
                          )
                          (ctx.ctorJust ctx.env (JsCall (JsProp sVar "charAt") [ JsArrayVal iVar ]))
                          ctx.ctorNothing
                      )
                  )
              ]
          )
          []

hasOwnCall :: JsExpr -> JsExpr -> JsExpr
hasOwnCall objVar keyVar =
  JsCall (JsProp (JsGlobal "Object") "hasOwn") [ JsArrayVal objVar, JsArrayVal keyVar ]

emitStringIndexOf :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitStringIndexOf ctx xTco sTco =
  let
    Tuple ixId _ = ctx.genFresh "ix" ctx.env
    ixVar = JsVar (Qualified Nothing ixId)
    idxCall = JsCall (JsProp (ctx.codegenExpr ctx.env sTco) "indexOf")
      [ JsArrayVal (ctx.codegenExpr ctx.env xTco) ]
  in
    JsCall
      ( JsArrow []
          [ mkConst ixId idxCall
          , JsReturn
              ( Just
                  ( JsTernary (JsBinary JsEq ixVar (JsInt (-1))) ctx.ctorNothing
                      (ctx.ctorJust ctx.env ixVar)
                  )
              )
          ]
      )
      []

emitObjUnion :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitObjUnion ctx lTco rTco =
  let
    Tuple lId env1 = ctx.genFresh "ol" ctx.env
    Tuple rId env2 = ctx.genFresh "or" env1
    Tuple resId env3 = ctx.genFresh "res" env2
    Tuple k1Id env4 = ctx.genFresh "k" env3
    Tuple k2Id _ = ctx.genFresh "k" env4
    lVar = JsVar (Qualified Nothing lId)
    rVar = JsVar (Qualified Nothing rId)
    resVar = JsVar (Qualified Nothing resId)
    k1Var = JsVar (Qualified Nothing k1Id)
    k2Var = JsVar (Qualified Nothing k2Id)
    stmts =
      [ mkConst lId (ctx.codegenExpr ctx.env lTco)
      , mkConst rId (ctx.codegenExpr ctx.env rTco)
      , mkConst resId (JsObject [])
      , JsForIn
          { keyIdent: k1Id
          , objExpr: rVar
          , body:
              [ JsIf (hasOwnCall rVar k1Var)
                  [ JsExprStmt (JsAssign (JsIndex resVar k1Var) (JsIndex rVar k1Var)) ]
                  []
              ]
          }
      , JsForIn
          { keyIdent: k2Id
          , objExpr: lVar
          , body:
              [ JsIf (hasOwnCall lVar k2Var)
                  [ JsExprStmt (JsAssign (JsIndex resVar k2Var) (JsIndex lVar k2Var)) ]
                  []
              ]
          }
      , JsReturn (Just resVar)
      ]
  in
    JsCall (JsArrow [] stmts) []

emitObjFmap :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitObjFmap ctx mTco fTco =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "omf" fTco
    Tuple mId env2 = ctx.genFresh "obj" env1
    Tuple resId env3 = ctx.genFresh "res" env2
    Tuple kId env4 = ctx.genFresh "k" env3
    mVar = JsVar (Qualified Nothing mId)
    resVar = JsVar (Qualified Nothing resId)
    kVar = JsVar (Qualified Nothing kId)
    applied = applyCb1 ctx env4 cbHoist.cb (JsIndex mVar kVar)
    stmts =
      cbHoist.setup
        <>
          [ mkConst mId (ctx.codegenExpr ctx.env mTco)
          , mkConst resId (JsObject [])
          , JsForIn
              { keyIdent: kId
              , objExpr: mVar
              , body:
                  [ JsIf (hasOwnCall mVar kVar)
                      ( applied.prefix <>
                          [ JsExprStmt (JsAssign (JsIndex resVar kVar) applied.expr) ]
                      )
                      []
                  ]
              }
          , JsReturn (Just resVar)
          ]
  in
    JsCall (JsArrow [] stmts) []

emitObjMapWithKey :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitObjMapWithKey ctx fTco mTco =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "omk" fTco
    Tuple mId env2 = ctx.genFresh "obj" env1
    Tuple resId env3 = ctx.genFresh "res" env2
    Tuple kId env4 = ctx.genFresh "k" env3
    mVar = JsVar (Qualified Nothing mId)
    resVar = JsVar (Qualified Nothing resId)
    kVar = JsVar (Qualified Nothing kId)
    applied = applyCb2 ctx env4 cbHoist.cb kVar (JsIndex mVar kVar)
    stmts =
      cbHoist.setup
        <>
          [ mkConst mId (ctx.codegenExpr ctx.env mTco)
          , mkConst resId (JsObject [])
          , JsForIn
              { keyIdent: kId
              , objExpr: mVar
              , body:
                  [ JsIf (hasOwnCall mVar kVar)
                      ( applied.prefix <>
                          [ JsExprStmt (JsAssign (JsIndex resVar kVar) applied.expr) ]
                      )
                      []
                  ]
              }
          , JsReturn (Just resVar)
          ]
  in
    JsCall (JsArrow [] stmts) []

emitObjFilterWithKey :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitObjFilterWithKey ctx pTco mTco =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "ofk" pTco
    Tuple mId env2 = ctx.genFresh "obj" env1
    Tuple resId env3 = ctx.genFresh "res" env2
    Tuple kId env4 = ctx.genFresh "k" env3
    Tuple vId env5 = ctx.genFresh "v" env4
    mVar = JsVar (Qualified Nothing mId)
    resVar = JsVar (Qualified Nothing resId)
    kVar = JsVar (Qualified Nothing kId)
    vVar = JsVar (Qualified Nothing vId)
    applied = applyCb2 ctx env5 cbHoist.cb kVar vVar
    stmts =
      cbHoist.setup
        <>
          [ mkConst mId (ctx.codegenExpr ctx.env mTco)
          , mkConst resId (JsObject [])
          , JsForIn
              { keyIdent: kId
              , objExpr: mVar
              , body:
                  [ JsIf (hasOwnCall mVar kVar)
                      ( [ mkConst vId (JsIndex mVar kVar) ]
                          <> applied.prefix
                          <>
                            [ JsIf applied.expr [ JsExprStmt (JsAssign (JsIndex resVar kVar) vVar) ]
                                []
                            ]
                      )
                      []
                  ]
              }
          , JsReturn (Just resVar)
          ]
  in
    JsCall (JsArrow [] stmts) []

emitObjFilter :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitObjFilter ctx pTco mTco =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "ofp" pTco
    Tuple mId env2 = ctx.genFresh "obj" env1
    Tuple resId env3 = ctx.genFresh "res" env2
    Tuple kId env4 = ctx.genFresh "k" env3
    Tuple vId env5 = ctx.genFresh "v" env4
    mVar = JsVar (Qualified Nothing mId)
    resVar = JsVar (Qualified Nothing resId)
    kVar = JsVar (Qualified Nothing kId)
    vVar = JsVar (Qualified Nothing vId)
    applied = applyCb1 ctx env5 cbHoist.cb vVar
    stmts =
      cbHoist.setup
        <>
          [ mkConst mId (ctx.codegenExpr ctx.env mTco)
          , mkConst resId (JsObject [])
          , JsForIn
              { keyIdent: kId
              , objExpr: mVar
              , body:
                  [ JsIf (hasOwnCall mVar kVar)
                      ( [ mkConst vId (JsIndex mVar kVar) ]
                          <> applied.prefix
                          <>
                            [ JsIf applied.expr [ JsExprStmt (JsAssign (JsIndex resVar kVar) vVar) ]
                                []
                            ]
                      )
                      []
                  ]
              }
          , JsReturn (Just resVar)
          ]
  in
    JsCall (JsArrow [] stmts) []

emitObjAll :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitObjAll ctx pTco mTco =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "oap" pTco
    Tuple mId env2 = ctx.genFresh "obj" env1
    Tuple kId env3 = ctx.genFresh "k" env2
    mVar = JsVar (Qualified Nothing mId)
    kVar = JsVar (Qualified Nothing kId)
    applied = applyCb2 ctx env3 cbHoist.cb kVar (JsIndex mVar kVar)
    stmts =
      cbHoist.setup
        <>
          [ mkConst mId (ctx.codegenExpr ctx.env mTco)
          , JsForIn
              { keyIdent: kId
              , objExpr: mVar
              , body:
                  [ JsIf (hasOwnCall mVar kVar)
                      ( applied.prefix <>
                          [ JsIf (JsUnary JsNot applied.expr) [ JsReturn (Just (JsBool false)) ] []
                          ]
                      )
                      []
                  ]
              }
          , JsReturn (Just (JsBool true))
          ]
  in
    JsCall (JsArrow [] stmts) []

emitObjToArrayWithKey :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitObjToArrayWithKey ctx fTco mTco =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "oak" fTco
    Tuple mId env2 = ctx.genFresh "obj" env1
    Tuple resId env3 = ctx.genFresh "res" env2
    Tuple kId env4 = ctx.genFresh "k" env3
    mVar = JsVar (Qualified Nothing mId)
    resVar = JsVar (Qualified Nothing resId)
    kVar = JsVar (Qualified Nothing kId)
    applied = applyCb2 ctx env4 cbHoist.cb kVar (JsIndex mVar kVar)
    stmts =
      cbHoist.setup
        <>
          [ mkConst mId (ctx.codegenExpr ctx.env mTco)
          , mkConst resId (JsArray [])
          , JsForIn
              { keyIdent: kId
              , objExpr: mVar
              , body:
                  [ JsIf (hasOwnCall mVar kVar)
                      ( applied.prefix <>
                          [ JsExprStmt (JsCall (JsProp resVar "push") [ JsArrayVal applied.expr ]) ]
                      )
                      []
                  ]
              }
          , JsReturn (Just resVar)
          ]
  in
    JsCall (JsArrow [] stmts) []

emitObjFold :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> TcoExpr -> JsExpr
emitObjFold ctx fTco zTco mTco =
  let
    Tuple cbHoist env1 = hoistCb ctx ctx.env "ofl" fTco
    Tuple mId env2 = ctx.genFresh "obj" env1
    Tuple accId env3 = ctx.genFresh "acc" env2
    Tuple kId env4 = ctx.genFresh "k" env3
    mVar = JsVar (Qualified Nothing mId)
    accVar = JsVar (Qualified Nothing accId)
    kVar = JsVar (Qualified Nothing kId)
    applied = applyCb3 ctx env4 cbHoist.cb accVar kVar (JsIndex mVar kVar)
    stmts =
      cbHoist.setup
        <>
          [ mkConst mId (ctx.codegenExpr ctx.env mTco)
          , JsLet (NonEmptyArray.singleton (Tuple accId (Just (ctx.codegenExpr ctx.env zTco))))
          , JsForIn
              { keyIdent: kId
              , objExpr: mVar
              , body:
                  [ JsIf (hasOwnCall mVar kVar)
                      (applied.prefix <> [ JsExprStmt (JsAssign accVar applied.expr) ])
                      []
                  ]
              }
          , JsReturn (Just accVar)
          ]
  in
    JsCall (JsArrow [] stmts) []

emitObjFoldM
  :: forall env. LoopCtx env -> TcoExpr -> TcoExpr -> TcoExpr -> TcoExpr -> Maybe JsExpr
emitObjFoldM ctx bindFn fTco mzTco mTco
  | isApplyFlipped bindFn = Just (emitObjFold ctx fTco mzTco mTco)
  | isEffectOrSTBind bindFn =
      let
        Tuple cbHoist env1 = hoistCb ctx ctx.env "ofm" fTco
        Tuple mId env2 = ctx.genFresh "obj" env1
        Tuple accId env3 = ctx.genFresh "acc" env2
        Tuple kId env4 = ctx.genFresh "k" env3
        mVar = JsVar (Qualified Nothing mId)
        accVar = JsVar (Qualified Nothing accId)
        kVar = JsVar (Qualified Nothing kId)
        initExpr = ctx.codegenBindEffect ctx.env mzTco
        applied = applyEffectCb3 ctx env4 cbHoist.cb accVar kVar (JsIndex mVar kVar)
        stmts =
          cbHoist.setup
            <>
              [ mkConst mId (ctx.codegenExpr ctx.env mTco)
              , JsLet (NonEmptyArray.singleton (Tuple accId (Just initExpr)))
              , JsForIn
                  { keyIdent: kId
                  , objExpr: mVar
                  , body:
                      [ JsIf (hasOwnCall mVar kVar)
                          (applied.prefix <> [ JsExprStmt (JsAssign accVar applied.expr) ])
                          []
                      ]
                  }
              , JsReturn (Just accVar)
              ]
      in
        Just (JsArrow [] stmts)
  | otherwise = Nothing

isApplyFlipped :: TcoExpr -> Boolean
isApplyFlipped (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Data.Function")) (Ident "applyFlipped")) -> true
  _ -> false

isEffectOrSTBind :: TcoExpr -> Boolean
isEffectOrSTBind (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Effect")) (Ident "bindE")) -> true
  Var (Qualified (Just (ModuleName "Control.Monad.ST.Internal")) (Ident "bind_")) -> true
  Accessor
    (TcoExpr _ (Var (Qualified (Just (ModuleName "Control.Monad.ST.Internal")) (Ident "bindST"))))
    (GetProp "bind") -> true
  Accessor (TcoExpr _ (Var (Qualified (Just (ModuleName "Effect")) (Ident "bindEffect"))))
    (GetProp "bind") -> true
  _ -> false

applyCb3
  :: forall env
   . LoopCtx env
  -> env
  -> HoistedCb
  -> JsExpr
  -> JsExpr
  -> JsExpr
  -> { env :: env, prefix :: Array JsStmt, expr :: JsExpr }
applyCb3 ctx env cb arg1 arg2 arg3 = case cb of
  CbVar id ->
    { env
    , prefix: []
    , expr: JsCall
        (JsCall (JsCall (JsVar (Qualified Nothing id)) [ JsArrayVal arg1 ]) [ JsArrayVal arg2 ])
        [ JsArrayVal arg3 ]
    }
  CbExpr fnTco -> case fnTco of
    TcoExpr _ (Abs args body)
      | [ Tuple p1 l1, Tuple p2 l2, Tuple p3 l3 ] <- NonEmptyArray.toArray args ->
          let
            Tuple id1 env1 = ctx.freshName p1 l1 env
            Tuple id2 env2 = ctx.freshName p2 l2 env1
            Tuple id3 env3 = ctx.freshName p3 l3 env2
            bindStmts =
              [ mkConst (JsUserIdent id1) arg1
              , mkConst (JsUserIdent id2) arg2
              , mkConst (JsUserIdent id3) arg3
              ]
          in
            { env: env3, prefix: bindStmts, expr: evalPureBody ctx env3 body }
    _ -> case ctx.lookupPureWorker env fnTco of
      Just { expr: workerExpr, arity: 3 } ->
        { env
        , prefix: []
        , expr: JsCall workerExpr [ JsArrayVal arg1, JsArrayVal arg2, JsArrayVal arg3 ]
        }
      _ ->
        { env
        , prefix: []
        , expr: JsCall
            (JsCall (JsCall (ctx.codegenExpr env fnTco) [ JsArrayVal arg1 ]) [ JsArrayVal arg2 ])
            [ JsArrayVal arg3 ]
        }

applyEffectCb3
  :: forall env
   . LoopCtx env
  -> env
  -> HoistedCb
  -> JsExpr
  -> JsExpr
  -> JsExpr
  -> { env :: env, prefix :: Array JsStmt, expr :: JsExpr }
applyEffectCb3 ctx env cb arg1 arg2 arg3 = case cb of
  CbVar id ->
    { env
    , prefix: []
    , expr: JsCall
        ( JsCall
            (JsCall (JsCall (JsVar (Qualified Nothing id)) [ JsArrayVal arg1 ]) [ JsArrayVal arg2 ])
            [ JsArrayVal arg3 ]
        )
        []
    }
  CbExpr fnTco -> case fnTco of
    TcoExpr _ (Abs args body)
      | [ Tuple p1 l1, Tuple p2 l2, Tuple p3 l3 ] <- NonEmptyArray.toArray args ->
          let
            Tuple id1 env1 = ctx.freshName p1 l1 env
            Tuple id2 env2 = ctx.freshName p2 l2 env1
            Tuple id3 env3 = ctx.freshName p3 l3 env2
            bindStmts =
              [ mkConst (JsUserIdent id1) arg1
              , mkConst (JsUserIdent id2) arg2
              , mkConst (JsUserIdent id3) arg3
              ]
          in
            { env: env3, prefix: bindStmts, expr: ctx.codegenBindEffect env3 body }
    _ -> case ctx.lookupEffectWorker env fnTco of
      Just { expr: workerExpr, arity: 3 } ->
        { env
        , prefix: []
        , expr: JsCall workerExpr [ JsArrayVal arg1, JsArrayVal arg2, JsArrayVal arg3 ]
        }
      _ ->
        { env
        , prefix: []
        , expr: JsCall
            ( JsCall
                ( JsCall (JsCall (ctx.codegenExpr env fnTco) [ JsArrayVal arg1 ])
                    [ JsArrayVal arg2 ]
                )
                [ JsArrayVal arg3 ]
            )
            []
        }
