-- | Contractual SHA-256-verified JS intrinsics dispatcher for `Data.Argonaut.Core`,
-- | `Data.Int`, and `Foreign.Object` lookup & `Either`/`Maybe` traversals.
-- | Every rule is strictly gated on `ctx.hasContract "<ModuleName>"`.
module Purjs.CodeGen.ContractIntrinsics
  ( CallResult
  , HoistedFn
  , ExtraCtx
  , tryInlineExtraApp
  , tryInlineExtraUncurriedApp
  ) where

import Prelude

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Purjs.CodeGen.ContractIntrinsics.Argonaut as Argonaut
import Purjs.CodeGen.ContractIntrinsics.RecordBuilder as RecordBuilder
import Purjs.CodeGen.ContractIntrinsics.Strings as Strings
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  )
import PureScript.Backend.Optimizer.Codegen.Tco (TcoExpr(..))
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..))

type CallResult env = { env :: env, prefix :: Array JsStmt, expr :: JsExpr }

type HoistedFn env =
  { setup :: Array JsStmt
  , call1 :: env -> JsExpr -> CallResult env
  , call2 :: env -> JsExpr -> JsExpr -> CallResult env
  }

type ExtraCtx env =
  { env :: env
  , hasContract :: String -> Boolean
  , genFresh :: String -> env -> Tuple JsIdent env
  , codegenExpr :: env -> TcoExpr -> JsExpr
  , ctorJust :: env -> JsExpr -> JsExpr
  , ctorNothing :: JsExpr
  , ctorRight :: env -> JsExpr -> JsExpr
  , applyPure1 :: env -> TcoExpr -> JsExpr -> CallResult env
  , hoistFn :: env -> String -> TcoExpr -> Tuple (HoistedFn env) env
  }

data ShortCircuitApp
  = AppEither
  | AppMaybe

toArgonautCtx :: forall env. ExtraCtx env -> Argonaut.ArgonautCtx env
toArgonautCtx ctx =
  { env: ctx.env
  , genFresh: ctx.genFresh
  , codegenExpr: ctx.codegenExpr
  , ctorJust: ctx.ctorJust
  , ctorNothing: ctx.ctorNothing
  , applyPure1: ctx.applyPure1
  , hoistFn1: \e pfx fn ->
      let
        Tuple h e' = ctx.hoistFn e pfx fn
      in
        Tuple { setup: h.setup, call1: h.call1 } e'
  }

toBuilderCtx :: forall env. ExtraCtx env -> RecordBuilder.BuilderCtx env
toBuilderCtx ctx =
  { env: ctx.env
  , genFresh: ctx.genFresh
  , codegenExpr: ctx.codegenExpr
  , applyPure1: ctx.applyPure1
  }

toStringsCtx :: forall env. ExtraCtx env -> Strings.StringsCtx env
toStringsCtx ctx =
  { env: ctx.env
  , genFresh: ctx.genFresh
  , codegenExpr: ctx.codegenExpr
  , ctorJust: ctx.ctorJust
  , ctorNothing: ctx.ctorNothing
  , hoistFn1: \e pfx fn ->
      let
        Tuple h e' = ctx.hoistFn e pfx fn
      in
        Tuple { setup: h.setup, call1: h.call1 } e'
  }

tryInlineExtraApp :: forall env. ExtraCtx env -> Qualified Ident -> Array TcoExpr -> Maybe JsExpr
tryInlineExtraApp ctx (Qualified (Just (ModuleName mn)) (Ident fn)) args =
  case mn of
    "Data.Argonaut.Core" | ctx.hasContract "Data.Argonaut.Core" ->
      Argonaut.tryArgonautApp (toArgonautCtx ctx) fn args
    "Data.Int" | ctx.hasContract "Data.Int" -> tryIntApp ctx fn args
    "Data.Show" | ctx.hasContract "Data.Show" ->
      Strings.tryShowApp (toStringsCtx ctx) fn args
    "Data.String.CodePoints" | ctx.hasContract "Data.String.CodePoints" ->
      Strings.tryCodePointsApp (toStringsCtx ctx) fn args
    "Data.String.CodeUnits" | ctx.hasContract "Data.String.CodeUnits" ->
      Strings.tryCodeUnitsApp (toStringsCtx ctx) fn args
    "Record.Builder" | ctx.hasContract "Record.Builder" ->
      RecordBuilder.tryBuilderApp (toBuilderCtx ctx) fn args
    "Data.Traversable" | ctx.hasContract "Foreign.Object" -> tryTraversableObjApp ctx fn args
    "Data.TraversableWithIndex" | ctx.hasContract "Foreign.Object" ->
      tryTraversableWithIndexObjApp ctx fn args
    "Foreign.Object" | ctx.hasContract "Foreign.Object" -> tryForeignObjApp ctx fn args
    _ -> Nothing
tryInlineExtraApp _ _ _ = Nothing

tryInlineExtraUncurriedApp
  :: forall env. ExtraCtx env -> Qualified Ident -> Array TcoExpr -> Maybe JsExpr
tryInlineExtraUncurriedApp ctx (Qualified (Just (ModuleName mn)) (Ident fn)) args =
  case mn, fn, args of
    "Data.Argonaut.Core", "_caseJson", [ f0, f1, f2, f3, f4, f5, j ]
      | ctx.hasContract "Data.Argonaut.Core" ->
          Just (Argonaut.emitCaseJsonFull (toArgonautCtx ctx) [ f0, f1, f2, f3, f4, f5 ] (Just j))
    "Foreign.Object", "_lookup", [ noExpr, yesFn, kTco, mTco ]
      | ctx.hasContract "Foreign.Object" ->
          Just (emitObjLookup ctx noExpr yesFn kTco mTco)
    "Foreign.Object", "_lookupST", [ noExpr, yesFn, kTco, mTco ]
      | ctx.hasContract "Foreign.Object" ->
          Just (JsArrow [] [ JsReturn (Just (emitObjLookup ctx noExpr yesFn kTco mTco)) ])
    "Record.Unsafe.Union", fnName, _
      | ctx.hasContract "Record.Unsafe.Union" ->
          RecordBuilder.tryUnionUncurriedApp (toBuilderCtx ctx) fnName args
    _, _, _ -> Nothing
tryInlineExtraUncurriedApp _ _ _ = Nothing

tryIntApp :: forall env. ExtraCtx env -> String -> Array TcoExpr -> Maybe JsExpr
tryIntApp ctx fn args = case fn, args of
  "fromNumber", [ n ] -> Just (emitIntFromNumber ctx n)
  "fromNumberImpl", [ justFn, nothingVal, n ]
    | isMaybeJustTco justFn && isMaybeNothingTco nothingVal ->
        Just (emitIntFromNumber ctx n)
  "toNumber", [ n ] -> Just (ctx.codegenExpr ctx.env n)
  "quot", [ x, y ] ->
    Just
      ( JsBinary JsBitOr
          (JsBinary JsDiv (ctx.codegenExpr ctx.env x) (ctx.codegenExpr ctx.env y))
          (JsInt 0)
      )
  "rem", [ x, y ] ->
    Just (JsBinary JsRem (ctx.codegenExpr ctx.env x) (ctx.codegenExpr ctx.env y))
  _, _ -> Nothing

emitIntFromNumber :: forall env. ExtraCtx env -> TcoExpr -> JsExpr
emitIntFromNumber ctx nTco =
  let
    nExpr = ctx.codegenExpr ctx.env nTco
    mkTern v =
      JsTernary (JsBinary JsEq (JsBinary JsBitOr v (JsInt 0)) v) (ctx.ctorJust ctx.env v)
        ctx.ctorNothing
  in
    if isSimpleAtomJs nExpr then mkTern nExpr
    else
      let
        Tuple nId _ = ctx.genFresh "n" ctx.env
      in
        JsCall
          ( JsArrow []
              [ mkConst nId nExpr, JsReturn (Just (mkTern (JsVar (Qualified Nothing nId)))) ]
          )
          []

emitObjLookup
  :: forall env. ExtraCtx env -> TcoExpr -> TcoExpr -> TcoExpr -> TcoExpr -> JsExpr
emitObjLookup ctx noTco yesTco kTco mTco =
  let
    mExpr = ctx.codegenExpr ctx.env mTco
    kExpr = ctx.codegenExpr ctx.env kTco
    noExpr = ctx.codegenExpr ctx.env noTco
    justSimple = isMaybeJustTco yesTco && isMaybeNothingTco noTco
    emitWith env1 mUse kUse binds =
      let
        hasOwn = JsCall (JsProp (JsGlobal "Object") "hasOwn") [ JsArrayVal mUse, JsArrayVal kUse ]
        valExpr = JsIndex mUse kUse
      in
        if justSimple then
          let
            tern = JsTernary hasOwn (ctx.ctorJust env1 valExpr) ctx.ctorNothing
          in
            if A.null binds then tern
            else JsCall (JsArrow [] (binds <> [ JsReturn (Just tern) ])) []
        else
          let
            ap = ctx.applyPure1 env1 yesTco valExpr
          in
            if A.null binds && A.null ap.prefix then JsTernary hasOwn ap.expr noExpr
            else
              JsCall
                ( JsArrow []
                    ( binds
                        <>
                          [ JsIf hasOwn (ap.prefix <> [ JsReturn (Just ap.expr) ]) []
                          , JsReturn (Just noExpr)
                          ]
                    )
                )
                []
  in
    if isSimpleAtomJs mExpr && isSimpleAtomJs kExpr then emitWith ctx.env mExpr kExpr []
    else
      let
        Tuple kId env1 = ctx.genFresh "ok" ctx.env
        Tuple mId env2 = ctx.genFresh "om" env1
        kBind = if isSimpleAtomJs kExpr then [] else [ mkConst kId kExpr ]
        mBind = if isSimpleAtomJs mExpr then [] else [ mkConst mId mExpr ]
        kUse = if isSimpleAtomJs kExpr then kExpr else JsVar (Qualified Nothing kId)
        mUse = if isSimpleAtomJs mExpr then mExpr else JsVar (Qualified Nothing mId)
      in
        emitWith env2 mUse kUse (kBind <> mBind)

tryTraversableObjApp :: forall env. ExtraCtx env -> String -> Array TcoExpr -> Maybe JsExpr
tryTraversableObjApp ctx fn args = case fn, args of
  "traverse", [ dict, appDict, f, m ]
    | isObjTraversableDict dict
    , Just appKind <- matchShortCircuitApp appDict ->
        Just (emitObjTraverse ctx false appKind f (Just m))
  "traverse", [ dict, appDict, f ]
    | isObjTraversableDict dict
    , Just appKind <- matchShortCircuitApp appDict ->
        Just (emitObjTraverse ctx false appKind f Nothing)
  _, _ -> Nothing

tryTraversableWithIndexObjApp :: forall env. ExtraCtx env -> String -> Array TcoExpr -> Maybe JsExpr
tryTraversableWithIndexObjApp ctx fn args = case fn, args of
  "traverseWithIndex", [ dict, appDict, f, m ]
    | isObjTraversableWithIndexDict dict
    , Just appKind <- matchShortCircuitApp appDict ->
        Just (emitObjTraverse ctx true appKind f (Just m))
  "traverseWithIndex", [ dict, appDict, f ]
    | isObjTraversableWithIndexDict dict
    , Just appKind <- matchShortCircuitApp appDict ->
        Just (emitObjTraverse ctx true appKind f Nothing)
  _, _ -> Nothing

tryForeignObjApp :: forall env. ExtraCtx env -> String -> Array TcoExpr -> Maybe JsExpr
tryForeignObjApp ctx fn args = case fn, args of
  "traverse", [ appDict, f, m ] | Just appKind <- matchShortCircuitApp appDict ->
    Just (emitObjTraverse ctx false appKind f (Just m))
  "traverse", [ appDict, f ] | Just appKind <- matchShortCircuitApp appDict ->
    Just (emitObjTraverse ctx false appKind f Nothing)
  "traverseWithIndex", [ appDict, f, m ] | Just appKind <- matchShortCircuitApp appDict ->
    Just (emitObjTraverse ctx true appKind f (Just m))
  "traverseWithIndex", [ appDict, f ] | Just appKind <- matchShortCircuitApp appDict ->
    Just (emitObjTraverse ctx true appKind f Nothing)
  _, _ -> Nothing

isObjTraversableDict :: TcoExpr -> Boolean
isObjTraversableDict (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Foreign.Object")) (Ident "traversableObject")) -> true
  _ -> false

isObjTraversableWithIndexDict :: TcoExpr -> Boolean
isObjTraversableWithIndexDict (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Foreign.Object")) (Ident "traversableWithIndexObject")) -> true
  _ -> false

matchShortCircuitApp :: TcoExpr -> Maybe ShortCircuitApp
matchShortCircuitApp (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Data.Either")) (Ident "applicativeEither")) -> Just AppEither
  Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "applicativeMaybe")) -> Just AppMaybe
  _ -> Nothing

emitObjTraverse
  :: forall env
   . ExtraCtx env
  -> Boolean
  -> ShortCircuitApp
  -> TcoExpr
  -> Maybe TcoExpr
  -> JsExpr
emitObjTraverse ctx withKey appKind fTco mbObj =
  let
    isIdPure = not withKey && case appKind of
      AppEither -> isEitherRightTco fTco
      AppMaybe -> isMaybeJustTco fTco
    wrapOkWith e v = case appKind of
      AppEither -> ctx.ctorRight e v
      AppMaybe -> ctx.ctorJust e v
  in
    if isIdPure then
      case mbObj of
        Just mTco ->
          wrapOkWith ctx.env (JsObject [ JsObjSpread (ctx.codegenExpr ctx.env mTco) ])
        Nothing ->
          let
            Tuple objId env1 = ctx.genFresh "obj" ctx.env
            objVar = JsVar (Qualified Nothing objId)
          in
            JsArrow [ objId ]
              [ JsReturn (Just (wrapOkWith env1 (JsObject [ JsObjSpread objVar ]))) ]
    else
      let
        Tuple fHoist env1 = ctx.hoistFn ctx.env "otf" fTco
        Tuple objId env2 = ctx.genFresh "obj" env1
        Tuple resId env3 = ctx.genFresh "res" env2
        Tuple kId env4 = ctx.genFresh "k" env3
        Tuple trId env5 = ctx.genFresh "tr" env4
        objVar = JsVar (Qualified Nothing objId)
        resVar = JsVar (Qualified Nothing resId)
        kVar = JsVar (Qualified Nothing kId)
        loopBody = buildObjTraverseBody ctx env5 withKey appKind fHoist objVar resVar kVar trId
        bodyStmts =
          [ mkConst resId (JsObject [])
          , JsForIn { keyIdent: kId, objExpr: objVar, body: loopBody }
          , JsReturn (Just (wrapOkWith env5 resVar))
          ]
      in
        case mbObj of
          Just mTco ->
            JsCall
              ( JsArrow []
                  (fHoist.setup <> [ mkConst objId (ctx.codegenExpr ctx.env mTco) ] <> bodyStmts)
              )
              []
          Nothing ->
            if A.null fHoist.setup then JsArrow [ objId ] bodyStmts
            else JsCall
              (JsArrow [] (fHoist.setup <> [ JsReturn (Just (JsArrow [ objId ] bodyStmts)) ]))
              []

buildObjTraverseBody
  :: forall env
   . ExtraCtx env
  -> env
  -> Boolean
  -> ShortCircuitApp
  -> HoistedFn env
  -> JsExpr
  -> JsExpr
  -> JsExpr
  -> JsIdent
  -> Array JsStmt
buildObjTraverseBody ctx env withKey appKind fHoist objVar resVar kVar trId =
  let
    hasOwn = JsCall (JsProp (JsGlobal "Object") "hasOwn") [ JsArrayVal objVar, JsArrayVal kVar ]
    trVar = JsVar (Qualified Nothing trId)
    isFail = case appKind of
      AppEither -> JsBinary JsEq (JsProp trVar "tag") (JsInt 0)
      AppMaybe -> JsBinary JsEq trVar ctx.ctorNothing
    wrapFail = case appKind of
      AppEither -> trVar
      AppMaybe -> ctx.ctorNothing
    ap =
      if withKey then fHoist.call2 env kVar (JsIndex objVar kVar)
      else fHoist.call1 env (JsIndex objVar kVar)
  in
    [ JsIf hasOwn
        ( ap.prefix
            <>
              [ mkConst trId ap.expr
              , JsIf isFail [ JsReturn (Just wrapFail) ] []
              , JsExprStmt (JsAssign (JsIndex resVar kVar) (JsProp trVar "_1"))
              ]
        )
        []
    ]

isMaybeJustTco :: TcoExpr -> Boolean
isMaybeJustTco (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just")) -> true
  _ -> false

isMaybeNothingTco :: TcoExpr -> Boolean
isMaybeNothingTco (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Nothing")) -> true
  _ -> false

isEitherRightTco :: TcoExpr -> Boolean
isEitherRightTco (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Data.Either")) (Ident "Right")) -> true
  _ -> false

isSimpleAtomJs :: JsExpr -> Boolean
isSimpleAtomJs = case _ of
  JsVar _ -> true
  JsInt _ -> true
  JsNumber _ -> true
  JsString _ -> true
  JsBool _ -> true
  JsNull -> true
  JsUndefined -> true
  _ -> false

mkConst :: JsIdent -> JsExpr -> JsStmt
mkConst id e = JsConst (NEA.singleton (Tuple id e))
