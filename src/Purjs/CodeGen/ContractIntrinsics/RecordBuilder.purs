-- | Contractual SHA-256-verified JS intrinsics for `Record.Builder`
-- | (`copyRecord`, `unsafeInsert`, `unsafeModify`, `unsafeDelete`,
-- | `unsafeRename`) and `Record.Unsafe.Union` (`unsafeUnionFn`).
-- |
-- | Folding chained `Record.Builder` operations over closed object literals
-- | avoids V8 dictionary-mode transitions caused by `delete` and lets
-- | `ProductDeforest` eliminate intermediate and non-escaping records entirely.
module Purjs.CodeGen.ContractIntrinsics.RecordBuilder
  ( BuilderCtx
  , tryBuilderApp
  , tryUnionUncurriedApp
  ) where

import Prelude

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import Purjs.JsPass.AstUtil (isPureExpr, localRefsInExpr, localRefsInStmts)
import Purjs.JsPass.Scope (allBoundInStmts)
import PureScript.Backend.Optimizer.Codegen.Tco (TcoExpr(..))
import PureScript.Backend.Optimizer.CoreFn (Literal(..), Qualified(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..))

type BuilderCtx env =
  { env :: env
  , genFresh :: String -> env -> Tuple JsIdent env
  , codegenExpr :: env -> TcoExpr -> JsExpr
  , applyPure1 :: env -> TcoExpr -> JsExpr -> { env :: env, prefix :: Array JsStmt, expr :: JsExpr }
  }

type ClosedObj =
  { prefix :: Array JsStmt
  , props :: Array (Tuple String JsExpr)
  }

tryBuilderApp :: forall env. BuilderCtx env -> String -> Array TcoExpr -> Maybe JsExpr
tryBuilderApp ctx fn args = case fn, args of
  "copyRecord", [ r ] ->
    Just (JsObject [ JsObjSpread (ctx.codegenExpr ctx.env r) ])
  "unsafeInsert", [ TcoExpr _ (Lit (LitString k)), v, r ]
    | isSafeKey k ->
        Just (emitInsert ctx k v r)
  "unsafeModify", [ TcoExpr _ (Lit (LitString k)), f, r ]
    | isSafeKey k ->
        Just (emitModify ctx k f r)
  "unsafeDelete", [ TcoExpr _ (Lit (LitString k)), r ]
    | isSafeKey k ->
        Just (emitDelete ctx k r)
  "unsafeRename", [ TcoExpr _ (Lit (LitString k1)), TcoExpr _ (Lit (LitString k2)), r ]
    | isSafeKey k1 && isSafeKey k2 ->
        Just (emitRename ctx k1 k2 r)
  _, _ -> Nothing

tryUnionUncurriedApp :: forall env. BuilderCtx env -> String -> Array TcoExpr -> Maybe JsExpr
tryUnionUncurriedApp ctx fn args = case fn, args of
  "unsafeUnionFn", [ r1, r2 ] ->
    Just
      ( JsObject
          [ JsObjSpread (ctx.codegenExpr ctx.env r2)
          , JsObjSpread (ctx.codegenExpr ctx.env r1)
          ]
      )
  _, _ -> Nothing

emitInsert :: forall env. BuilderCtx env -> String -> TcoExpr -> TcoExpr -> JsExpr
emitInsert ctx k vTco rTco =
  let
    rExpr = ctx.codegenExpr ctx.env rTco
    vExpr = ctx.codegenExpr ctx.env vTco
  in
    case extractClosedObj rExpr of
      Just co | noShadowing co.prefix vExpr ->
        rebuildClosedObj co.prefix (upsertProp k vExpr co.props)
      _ ->
        JsObject [ JsObjSpread rExpr, JsObjProp k vExpr ]

emitModify :: forall env. BuilderCtx env -> String -> TcoExpr -> TcoExpr -> JsExpr
emitModify ctx k fTco rTco =
  let
    rExpr = ctx.codegenExpr ctx.env rTco
  in
    case extractClosedObj rExpr of
      Just co
        | Just oldVal <- A.findMap (\(Tuple pk pv) -> if pk == k then Just pv else Nothing) co.props ->
            let
              ap = ctx.applyPure1 ctx.env fTco oldVal
              boundPre = allBoundInStmts co.prefix
              boundAp = allBoundInStmts ap.prefix
              oldRefs = localRefsInExpr oldVal
              fRefs = Set.difference
                (Set.union (localRefsInStmts ap.prefix) (localRefsInExpr ap.expr))
                (Set.union oldRefs boundAp)
              safe = Set.isEmpty (Set.intersection boundPre boundAp)
                && Set.isEmpty (Set.intersection boundPre fRefs)
            in
              if safe then
                rebuildClosedObj (co.prefix <> ap.prefix) (replaceProp k ap.expr co.props)
              else
                emitModifyFallback ctx k fTco rExpr
      _ ->
        emitModifyFallback ctx k fTco rExpr

emitModifyFallback :: forall env. BuilderCtx env -> String -> TcoExpr -> JsExpr -> JsExpr
emitModifyFallback ctx k fTco rExpr =
  let
    Tuple rbId env1 = ctx.genFresh "rb" ctx.env
    rbVar = JsVar (Qualified Nothing rbId)
    ap = ctx.applyPure1 env1 fTco (JsProp rbVar k)
  in
    JsCall
      ( JsArrow []
          ( [ mkConst rbId rExpr ]
              <> ap.prefix
              <> [ JsReturn (Just (JsObject [ JsObjSpread rbVar, JsObjProp k ap.expr ])) ]
          )
      )
      []

emitDelete :: forall env. BuilderCtx env -> String -> TcoExpr -> JsExpr
emitDelete ctx k rTco =
  let
    rExpr = ctx.codegenExpr ctx.env rTco
  in
    case extractClosedObj rExpr of
      Just co ->
        let
          droppedEffects = A.mapMaybe
            ( \(Tuple pk pv) ->
                if pk == k && not (isPureExpr pv) then Just (JsExprStmt pv) else Nothing
            )
            co.props
          kept = A.filter (\(Tuple pk _) -> pk /= k) co.props
        in
          rebuildClosedObj (co.prefix <> droppedEffects) kept
      Nothing ->
        let
          Tuple rbId _ = ctx.genFresh "rb" ctx.env
          rbVar = JsVar (Qualified Nothing rbId)
        in
          JsCall
            ( JsArrow []
                [ mkConst rbId (JsObject [ JsObjSpread rExpr ])
                , JsExprStmt (JsUnary JsDelete (JsProp rbVar k))
                , JsReturn (Just rbVar)
                ]
            )
            []

emitRename :: forall env. BuilderCtx env -> String -> String -> TcoExpr -> JsExpr
emitRename ctx k1 k2 rTco =
  let
    rExpr = ctx.codegenExpr ctx.env rTco
  in
    if k1 == k2 then
      rExpr
    else case extractClosedObj rExpr of
      Just co | A.any (\(Tuple pk _) -> pk == k1) co.props ->
        let
          renamed = A.mapMaybe
            ( \(Tuple pk pv) ->
                if pk == k1 then Just (Tuple k2 pv)
                else if pk == k2 && isPureExpr pv then Nothing
                else Just (Tuple pk pv)
            )
            co.props
        in
          rebuildClosedObj co.prefix renamed
      _ ->
        let
          Tuple rbId _ = ctx.genFresh "rb" ctx.env
          rbVar = JsVar (Qualified Nothing rbId)
        in
          JsCall
            ( JsArrow []
                [ mkConst rbId (JsObject [ JsObjSpread rExpr ])
                , JsExprStmt (JsAssign (JsProp rbVar k2) (JsProp rbVar k1))
                , JsExprStmt (JsUnary JsDelete (JsProp rbVar k1))
                , JsReturn (Just rbVar)
                ]
            )
            []

extractClosedObj :: JsExpr -> Maybe ClosedObj
extractClosedObj = case _ of
  JsObject elems -> do
    props <- traverseClosedProps elems
    Just { prefix: [], props }
  JsCall (JsArrow [] stmts) [] -> do
    { init, last } <- A.unsnoc stmts
    case last of
      JsReturn (Just (JsObject elems)) | A.all isSimplePrefixStmt init -> do
        props <- traverseClosedProps elems
        Just { prefix: init, props }
      _ -> Nothing
  _ -> Nothing

traverseClosedProps :: Array JsObjElem -> Maybe (Array (Tuple String JsExpr))
traverseClosedProps elems =
  let
    pairs = A.mapMaybe
      ( case _ of
          JsObjProp k v -> Just (Tuple k v)
          JsObjSpread _ -> Nothing
      )
      elems
  in
    if A.length pairs == A.length elems then Just pairs else Nothing

isSimplePrefixStmt :: JsStmt -> Boolean
isSimplePrefixStmt = case _ of
  JsConst _ -> true
  JsLet _ -> true
  JsExprStmt _ -> true
  _ -> false

rebuildClosedObj :: Array JsStmt -> Array (Tuple String JsExpr) -> JsExpr
rebuildClosedObj prefix props =
  let
    obj = JsObject (map (\(Tuple k v) -> JsObjProp k v) props)
  in
    if A.null prefix then obj
    else JsCall (JsArrow [] (A.snoc prefix (JsReturn (Just obj)))) []

upsertProp :: String -> JsExpr -> Array (Tuple String JsExpr) -> Array (Tuple String JsExpr)
upsertProp k v props =
  if A.any (\(Tuple pk _) -> pk == k) props then replaceProp k v props
  else A.snoc props (Tuple k v)

replaceProp :: String -> JsExpr -> Array (Tuple String JsExpr) -> Array (Tuple String JsExpr)
replaceProp k v = map (\p@(Tuple pk _) -> if pk == k then Tuple k v else p)

noShadowing :: Array JsStmt -> JsExpr -> Boolean
noShadowing prefix expr =
  Set.isEmpty (Set.intersection (allBoundInStmts prefix) (localRefsInExpr expr))

isSafeKey :: String -> Boolean
isSafeKey k = k /= "__proto__"

mkConst :: JsIdent -> JsExpr -> JsStmt
mkConst id e = JsConst (NEA.singleton (Tuple id e))
