-- | Direct `while (true)` lowering for `$purjs` tail-recursion intrinsics:
-- | `tailRecMEffect` (Effect / ST), `tailRecPure` (`tailRec` / `Identity`),
-- | `tailRecMEither` (`Either e`), and `tailRecMMaybe` (`Maybe`).
-- |
-- | Beta-reduces lambda step functions inline and maps `Loop`/`Done` (and
-- | outer `Right`/`Left`/`Just`/`Nothing`) directly to state assignment +
-- | `continue` or `return`, letting `TcoRecordOpt` scalarize state records.
module Purjs.CodeGen.TailRec
  ( TailRecCtx
  , TailRecIntrinsic
  , TailRecKind(..)
  , codegenStepFallback
  , codegenStepPure
  , inlineByName
  , inlineTailRec
  , matchIntrinsic
  ) where

import Prelude

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsArrayElem(..), JsExpr(..), JsIdent(..), JsStmt(..))
import PureScript.Backend.Optimizer.Codegen.Tco (TcoExpr(..))
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..), Level)

data TailRecKind
  = TailRecStep
  | TailRecEitherStep
  | TailRecMaybeStep

derive instance Eq TailRecKind

type TailRecIntrinsic =
  { kind :: TailRecKind
  , isEffect :: Boolean
  }

type TailRecCtx env =
  { env :: env
  , genFresh :: String -> env -> Tuple JsIdent env
  , freshName :: Maybe Ident -> Level -> env -> Tuple Ident env
  , codegenExpr :: env -> TcoExpr -> JsExpr
  , codegenLoopBody :: TailRecKind -> Boolean -> JsIdent -> env -> TcoExpr -> Array JsStmt
  , isTagLoop :: env -> JsExpr -> JsExpr
  , isTagLeft :: env -> JsExpr -> JsExpr
  , isTagNothing :: env -> JsExpr -> JsExpr
  , ctorRight :: env -> JsExpr -> JsExpr
  , ctorJust :: env -> JsExpr -> JsExpr
  , ctorNothing :: JsExpr
  }

matchIntrinsic :: String -> Maybe TailRecIntrinsic
matchIntrinsic = case _ of
  "tailRecMEffect" -> Just { kind: TailRecStep, isEffect: true }
  "tailRecPure" -> Just { kind: TailRecStep, isEffect: false }
  "tailRecMEither" -> Just { kind: TailRecEitherStep, isEffect: false }
  "tailRecMMaybe" -> Just { kind: TailRecMaybeStep, isEffect: false }
  _ -> Nothing

inlineByName
  :: forall env. TailRecCtx env -> String -> TcoExpr -> TcoExpr -> Maybe JsExpr
inlineByName ctx name fnExpr initExpr =
  map (\intr -> inlineTailRec ctx intr fnExpr initExpr) (matchIntrinsic name)

inlineTailRec
  :: forall env
   . TailRecCtx env
  -> TailRecIntrinsic
  -> TcoExpr
  -> TcoExpr
  -> JsExpr
inlineTailRec ctx { kind, isEffect } fnExpr initExpr =
  let
    Tuple stateId env1 = ctx.genFresh "trm" ctx.env
    initLet = JsLet (NEA.singleton (Tuple stateId (Just (ctx.codegenExpr ctx.env initExpr))))
    stateVar = JsVar (Qualified Nothing stateId)
    stmts = case fnExpr of
      TcoExpr _ (Abs args body) | [ Tuple ident lvl ] <- NEA.toArray args ->
        let
          Tuple paramId env2 = ctx.freshName ident lvl env1
          paramBind = mkConst (JsUserIdent paramId) stateVar
          loopBody = A.cons paramBind (ctx.codegenLoopBody kind isEffect stateId env2 body)
        in
          [ initLet, JsWhile (JsBool true) loopBody ]
      _ ->
        let
          Tuple fnId env2 = ctx.genFresh "trmFn" env1
          fnBind = mkConst fnId (ctx.codegenExpr ctx.env fnExpr)
          call1 = JsCall (JsVar (Qualified Nothing fnId)) [ JsArrayVal stateVar ]
          stepExpr = if isEffect then JsCall call1 [] else call1
          loopBody = codegenStepFallback ctx kind env2 stateId stepExpr
        in
          [ fnBind, initLet, JsWhile (JsBool true) loopBody ]
  in
    if isEffect then JsArrow [] stmts
    else JsCall (JsArrow [] stmts) []

codegenStepPure
  :: forall env
   . TailRecCtx env
  -> TailRecKind
  -> env
  -> JsIdent
  -> TcoExpr
  -> Array JsStmt
codegenStepPure ctx kind env stateId tcoExpr = case kind of
  TailRecStep -> case tcoExpr of
    TcoExpr _
      ( CtorSaturated (Qualified (Just (ModuleName "Control.Monad.Rec.Class")) (Ident "Loop")) _ _ _
          [ Tuple _ next ]
      ) ->
      [ assignState stateId (ctx.codegenExpr env next), JsContinue ]
    TcoExpr _
      ( CtorSaturated (Qualified (Just (ModuleName "Control.Monad.Rec.Class")) (Ident "Done")) _ _ _
          [ Tuple _ res ]
      ) ->
      [ JsReturn (Just (ctx.codegenExpr env res)) ]
    _ ->
      codegenStepFallback ctx TailRecStep env stateId (ctx.codegenExpr env tcoExpr)

  TailRecEitherStep -> case tcoExpr of
    TcoExpr _
      ( CtorSaturated (Qualified (Just (ModuleName "Data.Either")) (Ident "Left")) _ _ _ _
      ) ->
      [ JsReturn (Just (ctx.codegenExpr env tcoExpr)) ]
    TcoExpr _
      ( CtorSaturated (Qualified (Just (ModuleName "Data.Either")) (Ident "Right")) _ _ _
          [ Tuple _ inner ]
      ) ->
      codegenWrappedStep ctx env stateId (ctx.ctorRight env) inner
    _ ->
      codegenStepFallback ctx TailRecEitherStep env stateId (ctx.codegenExpr env tcoExpr)

  TailRecMaybeStep -> case tcoExpr of
    TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Nothing"))) ->
      [ JsReturn (Just ctx.ctorNothing) ]
    TcoExpr _
      ( CtorSaturated (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Nothing")) _ _ _ []
      ) ->
      [ JsReturn (Just ctx.ctorNothing) ]
    TcoExpr _
      ( CtorSaturated (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just")) _ _ _
          [ Tuple _ inner ]
      ) ->
      codegenWrappedStep ctx env stateId (ctx.ctorJust env) inner
    _ ->
      codegenStepFallback ctx TailRecMaybeStep env stateId (ctx.codegenExpr env tcoExpr)

codegenWrappedStep
  :: forall env
   . TailRecCtx env
  -> env
  -> JsIdent
  -> (JsExpr -> JsExpr)
  -> TcoExpr
  -> Array JsStmt
codegenWrappedStep ctx env stateId wrapDone inner = case inner of
  TcoExpr _
    ( CtorSaturated (Qualified (Just (ModuleName "Control.Monad.Rec.Class")) (Ident "Loop")) _ _ _
        [ Tuple _ next ]
    ) ->
    [ assignState stateId (ctx.codegenExpr env next), JsContinue ]
  TcoExpr _
    ( CtorSaturated (Qualified (Just (ModuleName "Control.Monad.Rec.Class")) (Ident "Done")) _ _ _
        [ Tuple _ res ]
    ) ->
    [ JsReturn (Just (wrapDone (ctx.codegenExpr env res))) ]
  _ ->
    let
      Tuple stepId _ = ctx.genFresh "step" env
      stepVar = JsVar (Qualified Nothing stepId)
    in
      [ mkConst stepId (ctx.codegenExpr env inner)
      , JsIf (ctx.isTagLoop env stepVar)
          [ assignState stateId (JsProp stepVar "_1"), JsContinue ]
          []
      , JsReturn (Just (wrapDone (JsProp stepVar "_1")))
      ]

codegenStepFallback
  :: forall env
   . TailRecCtx env
  -> TailRecKind
  -> env
  -> JsIdent
  -> JsExpr
  -> Array JsStmt
codegenStepFallback ctx kind env stateId stepExpr = case kind of
  TailRecStep ->
    let
      Tuple stepId _ = ctx.genFresh "step" env
      stepVar = JsVar (Qualified Nothing stepId)
    in
      [ mkConst stepId stepExpr
      , JsIf (ctx.isTagLoop env stepVar)
          [ assignState stateId (JsProp stepVar "_1"), JsContinue ]
          []
      , JsReturn (Just (JsProp stepVar "_1"))
      ]

  TailRecEitherStep ->
    let
      Tuple resId env1 = ctx.genFresh "trRes" env
      Tuple stepId _ = ctx.genFresh "step" env1
      resVar = JsVar (Qualified Nothing resId)
      stepVar = JsVar (Qualified Nothing stepId)
    in
      [ mkConst resId stepExpr
      , JsIf (ctx.isTagLeft env resVar) [ JsReturn (Just resVar) ] []
      , mkConst stepId (JsProp resVar "_1")
      , JsIf (ctx.isTagLoop env stepVar)
          [ assignState stateId (JsProp stepVar "_1"), JsContinue ]
          []
      , JsReturn (Just (ctx.ctorRight env (JsProp stepVar "_1")))
      ]

  TailRecMaybeStep ->
    let
      Tuple resId env1 = ctx.genFresh "trRes" env
      Tuple stepId _ = ctx.genFresh "step" env1
      resVar = JsVar (Qualified Nothing resId)
      stepVar = JsVar (Qualified Nothing stepId)
    in
      [ mkConst resId stepExpr
      , JsIf (ctx.isTagNothing env resVar) [ JsReturn (Just ctx.ctorNothing) ] []
      , mkConst stepId (JsProp resVar "_1")
      , JsIf (ctx.isTagLoop env stepVar)
          [ assignState stateId (JsProp stepVar "_1"), JsContinue ]
          []
      , JsReturn (Just (ctx.ctorJust env (JsProp stepVar "_1")))
      ]

assignState :: JsIdent -> JsExpr -> JsStmt
assignState id expr = JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) expr)

mkConst :: JsIdent -> JsExpr -> JsStmt
mkConst id e = JsConst (NEA.singleton (Tuple id e))
