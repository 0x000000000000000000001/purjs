-- | Contractual SHA-256-verified JS intrinsics for `Data.Argonaut.Core`,
-- | `Data.Int`, and `Foreign.Object` lookup & `Either`/`Maybe` traversals.
-- | Every rule is strictly gated on `ctx.hasContract "<ModuleName>"` so custom
-- | or patched `foreign.js` files automatically fall back untouched.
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
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import PureScript.Backend.Optimizer.Codegen.Tco (TcoExpr(..))
import PureScript.Backend.Optimizer.CoreFn (Ident(..), Literal(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..), Level)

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

data JsonKind
  = JNull
  | JBool
  | JNum
  | JStr
  | JArr
  | JObj

data ShortCircuitApp
  = AppEither
  | AppMaybe

tryInlineExtraApp :: forall env. ExtraCtx env -> Qualified Ident -> Array TcoExpr -> Maybe JsExpr
tryInlineExtraApp ctx (Qualified (Just (ModuleName mn)) (Ident fn)) args =
  case mn of
    "Data.Argonaut.Core" | ctx.hasContract "Data.Argonaut.Core" -> tryArgonautApp ctx fn args
    "Data.Int" | ctx.hasContract "Data.Int" -> tryIntApp ctx fn args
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
          Just (emitCaseJsonFull ctx [ f0, f1, f2, f3, f4, f5 ] (Just j))
    "Foreign.Object", "_lookup", [ noExpr, yesFn, kTco, mTco ]
      | ctx.hasContract "Foreign.Object" ->
          Just (emitObjLookup ctx noExpr yesFn kTco mTco)
    _, _, _ -> Nothing
tryInlineExtraUncurriedApp _ _ _ = Nothing

-- ===========================================================================
-- Data.Argonaut.Core
-- ===========================================================================

tryArgonautApp :: forall env. ExtraCtx env -> String -> Array TcoExpr -> Maybe JsExpr
tryArgonautApp ctx fn args = case fn, args of
  "fromBoolean", [ x ] -> Just (ctx.codegenExpr ctx.env x)
  "fromNumber", [ x ] -> Just (ctx.codegenExpr ctx.env x)
  "fromString", [ x ] -> Just (ctx.codegenExpr ctx.env x)
  "fromArray", [ x ] -> Just (ctx.codegenExpr ctx.env x)
  "fromObject", [ x ] -> Just (ctx.codegenExpr ctx.env x)
  "isNull", [ j ] -> Just (emitIsKind ctx JNull j)
  "isBoolean", [ j ] -> Just (emitIsKind ctx JBool j)
  "isNumber", [ j ] -> Just (emitIsKind ctx JNum j)
  "isString", [ j ] -> Just (emitIsKind ctx JStr j)
  "isArray", [ j ] -> Just (emitIsKind ctx JArr j)
  "isObject", [ j ] -> Just (emitIsKind ctx JObj j)
  "toNull", [ j ] -> Just (emitToKind ctx JNull j)
  "toBoolean", [ j ] -> Just (emitToKind ctx JBool j)
  "toNumber", [ j ] -> Just (emitToKind ctx JNum j)
  "toString", [ j ] -> Just (emitToKind ctx JStr j)
  "toArray", [ j ] -> Just (emitToKind ctx JArr j)
  "toObject", [ j ] -> Just (emitToKind ctx JObj j)
  "caseJsonNull", [ d, f ] -> Just (emitCaseJsonKind ctx JNull d f Nothing)
  "caseJsonNull", [ d, f, j ] -> Just (emitCaseJsonKind ctx JNull d f (Just j))
  "caseJsonBoolean", [ d, f ] -> Just (emitCaseJsonKind ctx JBool d f Nothing)
  "caseJsonBoolean", [ d, f, j ] -> Just (emitCaseJsonKind ctx JBool d f (Just j))
  "caseJsonNumber", [ d, f ] -> Just (emitCaseJsonKind ctx JNum d f Nothing)
  "caseJsonNumber", [ d, f, j ] -> Just (emitCaseJsonKind ctx JNum d f (Just j))
  "caseJsonString", [ d, f ] -> Just (emitCaseJsonKind ctx JStr d f Nothing)
  "caseJsonString", [ d, f, j ] -> Just (emitCaseJsonKind ctx JStr d f (Just j))
  "caseJsonArray", [ d, f ] -> Just (emitCaseJsonKind ctx JArr d f Nothing)
  "caseJsonArray", [ d, f, j ] -> Just (emitCaseJsonKind ctx JArr d f (Just j))
  "caseJsonObject", [ d, f ] -> Just (emitCaseJsonKind ctx JObj d f Nothing)
  "caseJsonObject", [ d, f, j ] -> Just (emitCaseJsonKind ctx JObj d f (Just j))
  "caseJson", [ f0, f1, f2, f3, f4, f5 ] ->
    Just (emitCaseJsonFull ctx [ f0, f1, f2, f3, f4, f5 ] Nothing)
  "caseJson", [ f0, f1, f2, f3, f4, f5, j ] ->
    Just (emitCaseJsonFull ctx [ f0, f1, f2, f3, f4, f5 ] (Just j))
  _, _ -> Nothing

jsonKindPred :: JsonKind -> JsExpr -> JsExpr
jsonKindPred kind j = case kind of
  JNull -> JsBinary JsOr (JsBinary JsEq j JsNull) (JsBinary JsEq j JsUndefined)
  JBool -> JsBinary JsEq (JsUnary JsTypeof j) (JsString "boolean")
  JNum -> JsBinary JsEq (JsUnary JsTypeof j) (JsString "number")
  JStr -> JsBinary JsEq (JsUnary JsTypeof j) (JsString "string")
  JArr -> JsCall (JsProp (JsGlobal "Array") "isArray") [ JsArrayVal j ]
  JObj ->
    JsBinary JsAnd
      (JsBinary JsAnd (JsBinary JsNotEq j JsNull) (JsBinary JsNotEq j JsUndefined))
      ( JsBinary JsAnd
          (JsBinary JsNotEq (JsUnary JsTypeof j) (JsString "boolean"))
          ( JsBinary JsAnd
              (JsBinary JsNotEq (JsUnary JsTypeof j) (JsString "number"))
              ( JsBinary JsAnd
                  (JsBinary JsNotEq (JsUnary JsTypeof j) (JsString "string"))
                  (JsUnary JsNot (JsCall (JsProp (JsGlobal "Array") "isArray") [ JsArrayVal j ]))
              )
          )
      )

emitIsKind :: forall env. ExtraCtx env -> JsonKind -> TcoExpr -> JsExpr
emitIsKind ctx kind jTco =
  let
    jExpr = ctx.codegenExpr ctx.env jTco
    multiUse = case kind of
      JNull -> true
      JObj -> true
      _ -> false
  in
    if not multiUse || isSimpleAtomJs jExpr then jsonKindPred kind jExpr
    else
      let
        Tuple jId _ = ctx.genFresh "j" ctx.env
        jVar = JsVar (Qualified Nothing jId)
      in
        JsCall (JsArrow [] [ mkConst jId jExpr, JsReturn (Just (jsonKindPred kind jVar)) ]) []

emitToKind :: forall env. ExtraCtx env -> JsonKind -> TcoExpr -> JsExpr
emitToKind ctx kind jTco =
  let
    jExpr = ctx.codegenExpr ctx.env jTco
    valFor j = case kind of
      JNull -> JsUndefined
      _ -> j
    mkTern j = JsTernary (jsonKindPred kind j) (ctx.ctorJust ctx.env (valFor j)) ctx.ctorNothing
  in
    if isSimpleAtomJs jExpr then mkTern jExpr
    else
      let
        Tuple jId _ = ctx.genFresh "j" ctx.env
      in
        JsCall
          (JsArrow [] [ mkConst jId jExpr, JsReturn (Just (mkTern (JsVar (Qualified Nothing jId)))) ])
          []

emitCaseJsonKind
  :: forall env. ExtraCtx env -> JsonKind -> TcoExpr -> TcoExpr -> Maybe TcoExpr -> JsExpr
emitCaseJsonKind ctx kind dTco fTco mbJ = case mbJ of
  Nothing ->
    let
      Tuple dHoist env1 = hoistVal ctx ctx.env "jd" dTco
      Tuple fHoist env2 = ctx.hoistFn env1 "jf" fTco
      Tuple jId env3 = ctx.genFresh "j" env2
      jVar = JsVar (Qualified Nothing jId)
      argVal = case kind of
        JNull -> JsUndefined
        _ -> jVar
      applied = fHoist.call1 env3 argVal
      arrowBody =
        if A.null applied.prefix then
          [ JsReturn (Just (JsTernary (jsonKindPred kind jVar) applied.expr dHoist.expr)) ]
        else
          [ JsIf (jsonKindPred kind jVar) (applied.prefix <> [ JsReturn (Just applied.expr) ]) []
          , JsReturn (Just dHoist.expr)
          ]
      setup = dHoist.setup <> fHoist.setup
    in
      if A.null setup then JsArrow [ jId ] arrowBody
      else JsCall (JsArrow [] (setup <> [ JsReturn (Just (JsArrow [ jId ] arrowBody)) ])) []
  Just jTco ->
    let
      jExpr = ctx.codegenExpr ctx.env jTco
      dExpr = ctx.codegenExpr ctx.env dTco
      emitFor env1 jUse bindStmts =
        let
          argVal = case kind of
            JNull -> JsUndefined
            _ -> jUse
          applied = ctx.applyPure1 env1 fTco argVal
        in
          if A.null bindStmts && A.null applied.prefix then
            JsTernary (jsonKindPred kind jUse) applied.expr dExpr
          else
            JsCall
              ( JsArrow []
                  ( bindStmts
                      <>
                        [ JsIf (jsonKindPred kind jUse)
                            (applied.prefix <> [ JsReturn (Just applied.expr) ])
                            []
                        , JsReturn (Just dExpr)
                        ]
                  )
              )
              []
    in
      if isSimpleAtomJs jExpr then emitFor ctx.env jExpr []
      else
        let
          Tuple jId env1 = ctx.genFresh "j" ctx.env
        in
          emitFor env1 (JsVar (Qualified Nothing jId)) [ mkConst jId jExpr ]

emitCaseJsonFull :: forall env. ExtraCtx env -> Array TcoExpr -> Maybe TcoExpr -> JsExpr
emitCaseJsonFull ctx arms mbJ = case detectSingleMatchArm arms of
  Just (SingleConstArm { kind, matchArm, fallback }) ->
    emitCaseJsonKind ctx kind fallback matchArm mbJ
  Just (SingleFnArm { kind, matchArm, fallbackFn }) ->
    emitCaseJsonSingleFn ctx kind fallbackFn matchArm mbJ
  Nothing -> case mbJ of
    Nothing ->
      let
        Tuple jId env1 = ctx.genFresh "j" ctx.env
      in
        JsArrow [ jId ] (emitCaseJsonChain ctx env1 arms (JsVar (Qualified Nothing jId)))
    Just jTco ->
      let
        jExpr = ctx.codegenExpr ctx.env jTco
      in
        if isSimpleAtomJs jExpr then
          JsCall (JsArrow [] (emitCaseJsonChain ctx ctx.env arms jExpr)) []
        else
          let
            Tuple jId env1 = ctx.genFresh "j" ctx.env
          in
            JsCall
              ( JsArrow []
                  ( [ mkConst jId jExpr ]
                      <> emitCaseJsonChain ctx env1 arms (JsVar (Qualified Nothing jId))
                  )
              )
              []

emitCaseJsonChain :: forall env. ExtraCtx env -> env -> Array TcoExpr -> JsExpr -> Array JsStmt
emitCaseJsonChain ctx env0 arms jVar = case arms of
  [ f0, f1, f2, f3, f4, f5 ] ->
    let
      armStmt kind f arg =
        let
          ap = ctx.applyPure1 env0 f arg
        in
          JsIf (jsonKindPred kind jVar) (ap.prefix <> [ JsReturn (Just ap.expr) ]) []
      ap5 = ctx.applyPure1 env0 f5 jVar
    in
      [ armStmt JNull f0 JsUndefined
      , armStmt JBool f1 jVar
      , armStmt JNum f2 jVar
      , armStmt JStr f3 jVar
      , armStmt JArr f4 jVar
      ]
        <> ap5.prefix
        <> [ JsReturn (Just ap5.expr) ]
  _ -> []

emitCaseJsonSingleFn
  :: forall env. ExtraCtx env -> JsonKind -> TcoExpr -> TcoExpr -> Maybe TcoExpr -> JsExpr
emitCaseJsonSingleFn ctx kind fallbackFn matchArm mbJ = case mbJ of
  Nothing ->
    let
      Tuple jId env1 = ctx.genFresh "j" ctx.env
      jVar = JsVar (Qualified Nothing jId)
      argVal = case kind of
        JNull -> JsUndefined
        _ -> jVar
      apM = ctx.applyPure1 env1 matchArm argVal
      apF = ctx.applyPure1 env1 fallbackFn jVar
      body =
        if A.null apM.prefix && A.null apF.prefix then
          [ JsReturn (Just (JsTernary (jsonKindPred kind jVar) apM.expr apF.expr)) ]
        else
          [ JsIf (jsonKindPred kind jVar) (apM.prefix <> [ JsReturn (Just apM.expr) ]) []
          ]
            <> apF.prefix
            <> [ JsReturn (Just apF.expr) ]
    in
      JsArrow [ jId ] body
  Just jTco ->
    let
      jExpr = ctx.codegenExpr ctx.env jTco
      emitFor env1 jUse binds =
        let
          argVal = case kind of
            JNull -> JsUndefined
            _ -> jUse
          apM = ctx.applyPure1 env1 matchArm argVal
          apF = ctx.applyPure1 env1 fallbackFn jUse
        in
          if A.null binds && A.null apM.prefix && A.null apF.prefix then
            JsTernary (jsonKindPred kind jUse) apM.expr apF.expr
          else
            JsCall
              ( JsArrow []
                  ( binds
                      <> [ JsIf (jsonKindPred kind jUse) (apM.prefix <> [ JsReturn (Just apM.expr) ])
                             []
                         ]
                      <> apF.prefix
                      <> [ JsReturn (Just apF.expr) ]
                  )
              )
              []
    in
      if isSimpleAtomJs jExpr then emitFor ctx.env jExpr []
      else
        let
          Tuple jId env1 = ctx.genFresh "j" ctx.env
        in
          emitFor env1 (JsVar (Qualified Nothing jId)) [ mkConst jId jExpr ]

data SingleMatchArm
  = SingleConstArm { kind :: JsonKind, matchArm :: TcoExpr, fallback :: TcoExpr }
  | SingleFnArm { kind :: JsonKind, matchArm :: TcoExpr, fallbackFn :: TcoExpr }

-- | Detect `caseJson` where 5 of 6 arms are identical constant-ignoring lambdas
-- | `(_unused) => fallback` OR 5 identical `Var`/`Local` fallback functions.
detectSingleMatchArm :: Array TcoExpr -> Maybe SingleMatchArm
detectSingleMatchArm arms = case arms of
  [ f0, f1, f2, f3, f4, f5 ] ->
    let
      tagged = A.zip [ JNull, JBool, JNum, JStr, JArr, JObj ] [ f0, f1, f2, f3, f4, f5 ]
      consts = map (\(Tuple k f) -> Tuple k (constIgnoringBody f)) tagged
    in
      case findUniqueConst tagged consts 0 of
        Just r -> Just (SingleConstArm r)
        Nothing -> SingleFnArm <$> findUniqueSameFn tagged 0
  _ -> Nothing
  where
  findUniqueConst tagged consts idx = case A.index tagged idx of
    Nothing -> Nothing
    Just (Tuple kind matchArm) ->
      let
        others = A.mapMaybe identity
          (A.mapWithIndex (\i (Tuple _ mb) -> if i == idx then Nothing else mb) consts)
      in
        case A.uncons others of
          Just { head: first, tail }
            | A.length others == 5 && A.all (sameConstTco first) tail ->
                Just { kind, matchArm, fallback: first }
          _ -> findUniqueConst tagged consts (idx + 1)

  findUniqueSameFn tagged idx = case A.index tagged idx of
    Nothing -> Nothing
    Just (Tuple kind matchArm) ->
      let
        others = A.mapMaybe identity
          (A.mapWithIndex (\i (Tuple _ f) -> if i == idx then Nothing else Just f) tagged)
      in
        case A.uncons others of
          Just { head: first, tail }
            | isSimpleFnRef first && A.all (sameFnRef first) tail ->
                Just { kind, matchArm, fallbackFn: first }
          _ -> findUniqueSameFn tagged (idx + 1)

isSimpleFnRef :: TcoExpr -> Boolean
isSimpleFnRef (TcoExpr _ syn) = case syn of
  Var _ -> true
  Local _ _ -> true
  _ -> false

sameFnRef :: TcoExpr -> TcoExpr -> Boolean
sameFnRef (TcoExpr _ a) (TcoExpr _ b) = case a, b of
  Var q1, Var q2 -> q1 == q2
  Local _ l1, Local _ l2 -> l1 == l2
  _, _ -> false

constIgnoringBody :: TcoExpr -> Maybe TcoExpr
constIgnoringBody (TcoExpr _ syn) = case syn of
  Abs args body | [ Tuple _ lvl ] <- NEA.toArray args ->
    if not (mentionsLevel lvl body) && isPureConstTco body then Just body else Nothing
  _ -> Nothing

mentionsLevel :: Level -> TcoExpr -> Boolean
mentionsLevel target (TcoExpr _ syn) = case syn of
  Local _ l -> l == target
  App fn args -> mentionsLevel target fn || NEA.any (mentionsLevel target) args
  UncurriedApp fn args -> mentionsLevel target fn || A.any (mentionsLevel target) args
  CtorSaturated _ _ _ _ fs -> A.any (\(Tuple _ e) -> mentionsLevel target e) fs
  Lit (LitArray xs) -> A.any (mentionsLevel target) xs
  Accessor e _ -> mentionsLevel target e
  TypeApp e _ -> mentionsLevel target e
  Typed _ e -> mentionsLevel target e
  _ -> true

isPureConstTco :: TcoExpr -> Boolean
isPureConstTco (TcoExpr _ syn) = case syn of
  Var _ -> true
  Lit (LitInt _) -> true
  Lit (LitNumber _) -> true
  Lit (LitString _) -> true
  Lit (LitBoolean _) -> true
  Lit (LitChar _) -> true
  CtorSaturated _ _ _ _ fs -> A.all (\(Tuple _ e) -> isPureConstTco e) fs
  TypeApp e _ -> isPureConstTco e
  Typed _ e -> isPureConstTco e
  _ -> false

sameConstTco :: TcoExpr -> TcoExpr -> Boolean
sameConstTco (TcoExpr _ a) (TcoExpr _ b) = case a, b of
  Var q1, Var q2 -> q1 == q2
  Lit (LitInt x), Lit (LitInt y) -> x == y
  Lit (LitString x), Lit (LitString y) -> x == y
  Lit (LitBoolean x), Lit (LitBoolean y) -> x == y
  Lit (LitChar x), Lit (LitChar y) -> x == y
  CtorSaturated q1 _ _ _ fs1, CtorSaturated q2 _ _ _ fs2 ->
    q1 == q2 && A.length fs1 == A.length fs2
      && A.all (\(Tuple (Tuple k1 e1) (Tuple k2 e2)) -> k1 == k2 && sameConstTco e1 e2)
        (A.zip fs1 fs2)
  TypeApp e1 _, TypeApp e2 _ -> sameConstTco e1 e2
  Typed _ e1, Typed _ e2 -> sameConstTco e1 e2
  _, _ -> false

-- ===========================================================================
-- Data.Int
-- ===========================================================================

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
          (JsArrow [] [ mkConst nId nExpr, JsReturn (Just (mkTern (JsVar (Qualified Nothing nId)))) ])
          []

-- ===========================================================================
-- Foreign.Object lookup & O(N) Either/Maybe traversal
-- ===========================================================================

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
    Tuple fHoist env1 = ctx.hoistFn ctx.env "otf" fTco
    Tuple objId env2 = ctx.genFresh "obj" env1
    Tuple resId env3 = ctx.genFresh "res" env2
    Tuple kId env4 = ctx.genFresh "k" env3
    Tuple trId env5 = ctx.genFresh "tr" env4
    objVar = JsVar (Qualified Nothing objId)
    resVar = JsVar (Qualified Nothing resId)
    kVar = JsVar (Qualified Nothing kId)
    trVar = JsVar (Qualified Nothing trId)
    hasOwn = JsCall (JsProp (JsGlobal "Object") "hasOwn") [ JsArrayVal objVar, JsArrayVal kVar ]
    wrapOk e = case appKind of
      AppEither -> ctx.ctorRight env5 e
      AppMaybe -> ctx.ctorJust env5 e
    isFail e = case appKind of
      AppEither -> JsBinary JsEq (JsProp e "tag") (JsInt 0)
      AppMaybe -> JsBinary JsEq e ctx.ctorNothing
    wrapFail e = case appKind of
      AppEither -> e
      AppMaybe -> ctx.ctorNothing
    isIdPure = not withKey && case appKind of
      AppEither -> isEitherRightTco fTco
      AppMaybe -> isMaybeJustTco fTco
    loopBody =
      if isIdPure then
        [ JsIf hasOwn [ JsExprStmt (JsAssign (JsIndex resVar kVar) (JsIndex objVar kVar)) ] [] ]
      else
        let
          ap =
            if withKey then fHoist.call2 env5 kVar (JsIndex objVar kVar)
            else fHoist.call1 env5 (JsIndex objVar kVar)
        in
          [ JsIf hasOwn
              ( ap.prefix
                  <>
                    [ mkConst trId ap.expr
                    , JsIf (isFail trVar) [ JsReturn (Just (wrapFail trVar)) ] []
                    , JsExprStmt (JsAssign (JsIndex resVar kVar) (JsProp trVar "_1"))
                    ]
              )
              []
          ]
    bodyStmts =
      [ mkConst resId (JsObject [])
      , JsForIn { keyIdent: kId, objExpr: objVar, body: loopBody }
      , JsReturn (Just (wrapOk resVar))
      ]
  in
    case mbObj of
      Just mTco ->
        JsCall
          (JsArrow [] (fHoist.setup <> [ mkConst objId (ctx.codegenExpr ctx.env mTco) ] <> bodyStmts))
          []
      Nothing ->
        if A.null fHoist.setup then JsArrow [ objId ] bodyStmts
        else JsCall (JsArrow [] (fHoist.setup <> [ JsReturn (Just (JsArrow [ objId ] bodyStmts)) ]))
          []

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

isCheapTco :: TcoExpr -> Boolean
isCheapTco (TcoExpr _ syn) = case syn of
  Var _ -> true
  Local _ _ -> true
  Lit (LitInt _) -> true
  Lit (LitNumber _) -> true
  Lit (LitString _) -> true
  Lit (LitBoolean _) -> true
  Abs _ _ -> true
  CtorSaturated _ _ _ _ fs -> A.all (\(Tuple _ e) -> isCheapTco e) fs
  _ -> false

hoistVal
  :: forall env
   . ExtraCtx env
  -> env
  -> String
  -> TcoExpr
  -> Tuple { setup :: Array JsStmt, expr :: JsExpr } env
hoistVal ctx env prefix tco =
  if isCheapTco tco then Tuple { setup: [], expr: ctx.codegenExpr env tco } env
  else
    let
      Tuple id env' = ctx.genFresh prefix env
    in
      Tuple { setup: [ mkConst id (ctx.codegenExpr env tco) ], expr: JsVar (Qualified Nothing id) }
        env'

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
