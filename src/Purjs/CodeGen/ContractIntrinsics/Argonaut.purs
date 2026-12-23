-- | Contractual SHA-256-verified JS intrinsics for `Data.Argonaut.Core`
-- | (`from*`, `is*`, `to*`, `caseJson*`, `caseJson`, `_caseJson`).
-- | Strictly gated on `ctx.hasContract "Data.Argonaut.Core"`.
module Purjs.CodeGen.ContractIntrinsics.Argonaut
  ( CallRes
  , ArgonautCtx
  , tryArgonautApp
  , emitCaseJsonFull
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
import Purjs.JsPass.AstUtil (isSimpleAtom)
import PureScript.Backend.Optimizer.Codegen.Tco (TcoExpr(..))
import PureScript.Backend.Optimizer.CoreFn (Literal(..), Prop(..), Qualified(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..), Level)

type CallRes env = { env :: env, prefix :: Array JsStmt, expr :: JsExpr }

type ArgonautCtx env =
  { env :: env
  , genFresh :: String -> env -> Tuple JsIdent env
  , codegenExpr :: env -> TcoExpr -> JsExpr
  , ctorJust :: env -> JsExpr -> JsExpr
  , ctorNothing :: JsExpr
  , applyPure1 :: env -> TcoExpr -> JsExpr -> CallRes env
  , hoistFn1 ::
      env
      -> String
      -> TcoExpr
      -> Tuple { setup :: Array JsStmt, call1 :: env -> JsExpr -> CallRes env } env
  }

data JsonKind
  = JNull
  | JBool
  | JNum
  | JStr
  | JArr
  | JObj

data SingleMatchArm
  = SingleConstArm { kind :: JsonKind, matchArm :: TcoExpr, fallback :: TcoExpr }
  | SingleFnArm { kind :: JsonKind, matchArm :: TcoExpr, fallbackFn :: TcoExpr }

tryArgonautApp :: forall env. ArgonautCtx env -> String -> Array TcoExpr -> Maybe JsExpr
tryArgonautApp ctx fn args = case args of
  [ x ] | isFromFn fn -> Just (ctx.codegenExpr ctx.env x)
  [ j ] | Just k <- matchPrefixKind "is" fn -> Just (emitIsKind ctx k j)
  [ j ] | Just k <- matchPrefixKind "to" fn -> Just (emitToKind ctx k j)
  [ d, f ] | Just k <- matchPrefixKind "caseJson" fn -> Just (emitCaseJsonKind ctx k d f Nothing)
  [ d, f, j ] | Just k <- matchPrefixKind "caseJson" fn ->
    Just (emitCaseJsonKind ctx k d f (Just j))
  [ f0, f1, f2, f3, f4, f5 ] | fn == "caseJson" ->
    Just (emitCaseJsonFull ctx [ f0, f1, f2, f3, f4, f5 ] Nothing)
  [ f0, f1, f2, f3, f4, f5, j ] | fn == "caseJson" ->
    Just (emitCaseJsonFull ctx [ f0, f1, f2, f3, f4, f5 ] (Just j))
  _ -> Nothing

isFromFn :: String -> Boolean
isFromFn = case _ of
  "fromBoolean" -> true
  "fromNumber" -> true
  "fromString" -> true
  "fromArray" -> true
  "fromObject" -> true
  _ -> false

matchPrefixKind :: String -> String -> Maybe JsonKind
matchPrefixKind pfx fn
  | fn == pfx <> "Null" = Just JNull
  | fn == pfx <> "Boolean" = Just JBool
  | fn == pfx <> "Number" = Just JNum
  | fn == pfx <> "String" = Just JStr
  | fn == pfx <> "Array" = Just JArr
  | fn == pfx <> "Object" = Just JObj
  | otherwise = Nothing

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

argForKind :: JsonKind -> JsExpr -> JsExpr
argForKind JNull _ = JsUndefined
argForKind _ j = j

emitIsKind :: forall env. ArgonautCtx env -> JsonKind -> TcoExpr -> JsExpr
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
      in
        JsCall
          ( JsArrow []
              [ mkConst jId jExpr
              , JsReturn (Just (jsonKindPred kind (JsVar (Qualified Nothing jId))))
              ]
          )
          []

emitToKind :: forall env. ArgonautCtx env -> JsonKind -> TcoExpr -> JsExpr
emitToKind ctx kind jTco =
  let
    jExpr = ctx.codegenExpr ctx.env jTco
    mkTern j = JsTernary (jsonKindPred kind j) (ctx.ctorJust ctx.env (argForKind kind j))
      ctx.ctorNothing
  in
    if isSimpleAtomJs jExpr then mkTern jExpr
    else
      let
        Tuple jId _ = ctx.genFresh "j" ctx.env
      in
        JsCall
          ( JsArrow []
              [ mkConst jId jExpr, JsReturn (Just (mkTern (JsVar (Qualified Nothing jId)))) ]
          )
          []

emitCaseJsonKind
  :: forall env. ArgonautCtx env -> JsonKind -> TcoExpr -> TcoExpr -> Maybe TcoExpr -> JsExpr
emitCaseJsonKind ctx kind dTco fTco = case _ of
  Nothing ->
    let
      Tuple dHoist env1 = hoistVal ctx ctx.env "jd" dTco
      Tuple fHoist env2 = ctx.hoistFn1 env1 "jf" fTco
      Tuple jId env3 = ctx.genFresh "j" env2
      jVar = JsVar (Qualified Nothing jId)
      ap = fHoist.call1 env3 (argForKind kind jVar)
      body = emitMatchBranch (jsonKindPred kind jVar) ap dHoist.expr
      setup = dHoist.setup <> fHoist.setup
    in
      if A.null setup then JsArrow [ jId ] body
      else JsCall (JsArrow [] (setup <> [ JsReturn (Just (JsArrow [ jId ] body)) ])) []
  Just jTco ->
    emitWithBoundJ ctx jTco \env1 jUse binds ->
      let
        ap = ctx.applyPure1 env1 fTco (argForKind kind jUse)
        dExpr = ctx.codegenExpr env1 dTco
      in
        if A.null binds && A.null ap.prefix then JsTernary (jsonKindPred kind jUse) ap.expr dExpr
        else JsCall (JsArrow [] (binds <> emitMatchBranch (jsonKindPred kind jUse) ap dExpr)) []

emitMatchBranch :: forall env. JsExpr -> CallRes env -> JsExpr -> Array JsStmt
emitMatchBranch cond ap fallbackExpr =
  if A.null ap.prefix then [ JsReturn (Just (JsTernary cond ap.expr fallbackExpr)) ]
  else [ JsIf cond (ap.prefix <> [ JsReturn (Just ap.expr) ]) [], JsReturn (Just fallbackExpr) ]

emitWithBoundJ
  :: forall env. ArgonautCtx env -> TcoExpr -> (env -> JsExpr -> Array JsStmt -> JsExpr) -> JsExpr
emitWithBoundJ ctx jTco mk =
  let
    jExpr = ctx.codegenExpr ctx.env jTco
  in
    if isSimpleAtomJs jExpr then mk ctx.env jExpr []
    else
      let
        Tuple jId env1 = ctx.genFresh "j" ctx.env
      in
        mk env1 (JsVar (Qualified Nothing jId)) [ mkConst jId jExpr ]

emitCaseJsonFull :: forall env. ArgonautCtx env -> Array TcoExpr -> Maybe TcoExpr -> JsExpr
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
      emitWithBoundJ ctx jTco \env1 jUse binds ->
        JsCall (JsArrow [] (binds <> emitCaseJsonChain ctx env1 arms jUse)) []

emitCaseJsonSingleFn
  :: forall env. ArgonautCtx env -> JsonKind -> TcoExpr -> TcoExpr -> Maybe TcoExpr -> JsExpr
emitCaseJsonSingleFn ctx kind fallbackFn matchArm = case _ of
  Nothing ->
    let
      Tuple jId env1 = ctx.genFresh "j" ctx.env
      jVar = JsVar (Qualified Nothing jId)
      apM = ctx.applyPure1 env1 matchArm (argForKind kind jVar)
      apF = ctx.applyPure1 env1 fallbackFn jVar
    in
      JsArrow [ jId ] (emitTwoBranches (jsonKindPred kind jVar) apM apF)
  Just jTco ->
    emitWithBoundJ ctx jTco \env1 jUse binds ->
      let
        apM = ctx.applyPure1 env1 matchArm (argForKind kind jUse)
        apF = ctx.applyPure1 env1 fallbackFn jUse
      in
        if A.null binds && A.null apM.prefix && A.null apF.prefix then
          JsTernary (jsonKindPred kind jUse) apM.expr apF.expr
        else JsCall (JsArrow [] (binds <> emitTwoBranches (jsonKindPred kind jUse) apM apF)) []

emitTwoBranches :: forall env. JsExpr -> CallRes env -> CallRes env -> Array JsStmt
emitTwoBranches cond apM apF =
  if A.null apM.prefix && A.null apF.prefix then
    [ JsReturn (Just (JsTernary cond apM.expr apF.expr)) ]
  else
    [ JsIf cond (apM.prefix <> [ JsReturn (Just apM.expr) ]) [] ]
      <> apF.prefix
      <> [ JsReturn (Just apF.expr) ]

emitCaseJsonChain :: forall env. ArgonautCtx env -> env -> Array TcoExpr -> JsExpr -> Array JsStmt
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

constIgnoringBody :: TcoExpr -> Maybe TcoExpr
constIgnoringBody (TcoExpr _ syn) = case syn of
  Abs args body | [ Tuple _ lvl ] <- NEA.toArray args ->
    if not (mentionsLevel lvl body) && isPureConstTco body then Just body else Nothing
  _ -> Nothing

mentionsLevel :: Level -> TcoExpr -> Boolean
mentionsLevel target (TcoExpr _ syn) = case syn of
  Local _ l -> l == target
  Var _ -> false
  Lit (LitInt _) -> false
  Lit (LitNumber _) -> false
  Lit (LitString _) -> false
  Lit (LitBoolean _) -> false
  Lit (LitChar _) -> false
  Lit (LitArray xs) -> A.any (mentionsLevel target) xs
  Lit (LitRecord ps) -> A.any (\(Prop _ e) -> mentionsLevel target e) ps
  App fn args -> mentionsLevel target fn || NEA.any (mentionsLevel target) args
  UncurriedApp fn args -> mentionsLevel target fn || A.any (mentionsLevel target) args
  CtorSaturated _ _ _ _ fs -> A.any (\(Tuple _ e) -> mentionsLevel target e) fs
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
  Lit (LitArray xs) -> A.all isPureConstTco xs
  Lit (LitRecord ps) -> A.all (\(Prop _ e) -> isPureConstTco e) ps
  CtorSaturated _ _ _ _ fs -> A.all (\(Tuple _ e) -> isPureConstTco e) fs
  TypeApp e _ -> isPureConstTco e
  Typed _ e -> isPureConstTco e
  _ -> false

sameConstTco :: TcoExpr -> TcoExpr -> Boolean
sameConstTco (TcoExpr _ a) (TcoExpr _ b) = case a, b of
  Var q1, Var q2 -> q1 == q2
  Lit (LitInt x), Lit (LitInt y) -> x == y
  Lit (LitNumber x), Lit (LitNumber y) -> x == y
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

isCheapTco :: TcoExpr -> Boolean
isCheapTco tco@(TcoExpr _ syn) = case syn of
  Abs _ _ -> true
  CtorSaturated _ _ _ _ fs -> A.all (\(Tuple _ e) -> isCheapTco e) fs
  _ -> isSimpleFnRef tco || isPureConstTco tco

hoistVal
  :: forall env
   . ArgonautCtx env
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
isSimpleAtomJs = isSimpleAtom

mkConst :: JsIdent -> JsExpr -> JsStmt
mkConst id e = JsConst (NEA.singleton (Tuple id e))
