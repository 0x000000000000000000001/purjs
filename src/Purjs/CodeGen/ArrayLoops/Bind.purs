-- | Contract-gated `Control.Bind.arrayBind` (`concatMap`/`mapMaybe`) loop
-- | fusion, `Array.length (Array.filter p xs)` counter fusion, and partial
-- | uncurried-worker callback hoisting for `Purjs.CodeGen.ArrayLoops`.
module Purjs.CodeGen.ArrayLoops.Bind
  ( BindPipe
  , emitArrayBind
  , emitEqArrayLoop
  , emitFilterLength
  , matchPartialPureWorker
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import PureScript.Backend.Optimizer.Codegen.Tco (TcoExpr(..))
import PureScript.Backend.Optimizer.CoreFn (Ident, Qualified(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..), Level)

type BindPipe env =
  { setup :: Array JsStmt
  , buildLoop :: (env -> JsExpr -> Maybe JsExpr -> Array JsStmt) -> Array JsStmt
  }

type BindHelpers env =
  { env :: env
  , genFresh :: String -> env -> Tuple JsIdent env
  , freshName :: Maybe Ident -> Level -> env -> Tuple Ident env
  , codegenExpr :: env -> TcoExpr -> JsExpr
  , codegenBlockPure :: env -> TcoExpr -> Array JsStmt
  , applyFallback :: env -> JsExpr -> { env :: env, prefix :: Array JsStmt, expr :: JsExpr }
  , cbSetup :: Array JsStmt
  }

-- | Fuse `Control.Bind.arrayBind xs f` into a direct `for` loop pushing
-- | directly into `$res`, eliminating `[]` and `[v]` temporary arrays when `f`
-- | is a lambda returning array literals across branches.
emitArrayBind :: forall env. BindHelpers env -> BindPipe env -> TcoExpr -> JsExpr
emitArrayBind h pipe fTco =
  let
    Tuple resId _ = h.genFresh "res" h.env
    resVar = JsVar (Qualified Nothing resId)
    loopStmts = pipe.buildLoop \envIn el _ -> case fTco of
      TcoExpr _ (Abs args body) | [ Tuple pId pLvl ] <- NEA.toArray args ->
        let
          Tuple pFresh env2 = h.freshName pId pLvl envIn
          bindStmt = mkConst (JsUserIdent pFresh) el
          rawBody = h.codegenBlockPure env2 body
          Tuple pushBody _ = lowerReturnsToPush h.genFresh env2 resVar rawBody
        in
          Array.cons bindStmt (stripTrailingContinue pushBody)
      _ ->
        let
          ap = h.applyFallback envIn el
          Tuple pushStmts _ = emitPushSubArray h.genFresh ap.env resVar ap.expr
        in
          ap.prefix <> pushStmts
  in
    JsCall
      ( JsArrow []
          ( h.cbSetup <> pipe.setup <> [ mkConst resId (JsArray []) ] <> loopStmts <>
              [ JsReturn (Just resVar) ]
          )
      )
      []

-- | Fuse `Array.length (Array.filter p xs)` into a zero-allocation counter loop.
emitFilterLength
  :: forall env
   . (String -> env -> Tuple JsIdent env)
  -> env
  -> BindPipe env
  -> JsExpr
emitFilterLength genFresh env0 pipe =
  let
    Tuple cntId _ = genFresh "cnt" env0
    cntVar = JsVar (Qualified Nothing cntId)
    incStmt = JsExprStmt
      (JsAssign cntVar (JsBinary JsBitOr (JsBinary JsAdd cntVar (JsInt 1)) (JsInt 0)))
    loopStmts = pipe.buildLoop \_ _ _ -> [ incStmt ]
  in
    JsCall
      ( JsArrow []
          ( pipe.setup
              <> [ JsLet (NEA.singleton (Tuple cntId (Just (JsInt 0)))) ]
              <> loopStmts
              <> [ JsReturn (Just cntVar) ]
          )
      )
      []

-- | Recognize a partial application `fn a1 ... ak` to a known pure uncurried
-- | worker of arity `k + extraArity` so call-site loops invoke `fn$u(a1, ..., el)`
-- | directly without allocating a curried closure per container node.
matchPartialPureWorker
  :: forall env
   . (String -> env -> Tuple JsIdent env)
  -> (env -> TcoExpr -> JsExpr)
  -> (env -> TcoExpr -> Maybe { expr :: JsExpr, arity :: Int })
  -> env
  -> Int
  -> TcoExpr
  -> Maybe { setup :: Array JsStmt, worker :: JsExpr, args :: Array JsExpr, env :: env }
matchPartialPureWorker genFresh codegenExpr lookupPureWorker env0 extraArity = case _ of
  TcoExpr _ (App head bs) ->
    let
      rawArgs = NEA.toArray bs
    in
      case lookupPureWorker env0 head of
        Just { expr: worker, arity } | Array.length rawArgs + extraArity == arity ->
          let
            step acc argTco =
              let
                argJs = codegenExpr acc.env argTco
              in
                if isSimpleArg argJs then
                  acc { args = Array.snoc acc.args argJs }
                else
                  let
                    Tuple tmpId env' = genFresh "pa" acc.env
                  in
                    { env: env'
                    , setup: Array.snoc acc.setup (mkConst tmpId argJs)
                    , args: Array.snoc acc.args (JsVar (Qualified Nothing tmpId))
                    }
            res = foldl step { env: env0, setup: [], args: [] } rawArgs
          in
            Just { setup: res.setup, worker, args: res.args, env: res.env }
        _ -> Nothing
  _ -> Nothing

lowerReturnsToPush
  :: forall env
   . (String -> env -> Tuple JsIdent env)
  -> env
  -> JsExpr
  -> Array JsStmt
  -> Tuple (Array JsStmt) env
lowerReturnsToPush genFresh env0 resVar body =
  if hasReturnInsideLoop body then
    let
      Tuple lblId env1 = genFresh "ab" env0
      lbl = case lblId of
        JsGenIdent s -> s
        _ -> "$ab"
      Tuple body' env2 = rewriteBlock genFresh env1 resVar (JsBreakLabel lbl) body
    in
      Tuple [ JsLabeled lbl body' ] env2
  else
    rewriteBlock genFresh env0 resVar JsContinue body

rewriteBlock
  :: forall env
   . (String -> env -> Tuple JsIdent env)
  -> env
  -> JsExpr
  -> JsStmt
  -> Array JsStmt
  -> Tuple (Array JsStmt) env
rewriteBlock genFresh env0 resVar exitStmt = foldl step (Tuple [] env0)
  where
  step (Tuple acc env) stmt = case stmt of
    JsReturn (Just (JsArray [])) ->
      Tuple (Array.snoc acc exitStmt) env
    JsReturn (Just (JsArray elems)) | Array.all isValElem elems ->
      Tuple
        (acc <> [ JsExprStmt (JsCall (JsProp resVar "push") elems), exitStmt ])
        env
    JsReturn (Just e) ->
      let
        Tuple pushStmts env' = emitPushSubArray genFresh env resVar e
      in
        Tuple (acc <> pushStmts <> [ exitStmt ]) env'
    JsIf c t f ->
      let
        Tuple t' env1 = rewriteBlock genFresh env resVar exitStmt t
        Tuple f' env2 = rewriteBlock genFresh env1 resVar exitStmt f
      in
        Tuple (Array.snoc acc (JsIf c t' f')) env2
    JsWhile c b ->
      let
        Tuple b' env1 = rewriteBlock genFresh env resVar exitStmt b
      in
        Tuple (Array.snoc acc (JsWhile c b')) env1
    JsFor r ->
      let
        Tuple b' env1 = rewriteBlock genFresh env resVar exitStmt r.body
      in
        Tuple (Array.snoc acc (JsFor r { body = b' })) env1
    JsForIn r ->
      let
        Tuple b' env1 = rewriteBlock genFresh env resVar exitStmt r.body
      in
        Tuple (Array.snoc acc (JsForIn r { body = b' })) env1
    JsLabeled l b ->
      let
        Tuple b' env1 = rewriteBlock genFresh env resVar exitStmt b
      in
        Tuple (Array.snoc acc (JsLabeled l b')) env1
    other -> Tuple (Array.snoc acc other) env

emitPushSubArray
  :: forall env
   . (String -> env -> Tuple JsIdent env)
  -> env
  -> JsExpr
  -> JsExpr
  -> Tuple (Array JsStmt) env
emitPushSubArray genFresh env0 resVar subExpr =
  let
    Tuple subId env1 = genFresh "sub" env0
    Tuple jId env2 = genFresh "j" env1
    Tuple slId env3 = genFresh "sl" env2
    subVar = JsVar (Qualified Nothing subId)
    jVar = JsVar (Qualified Nothing jId)
    slVar = JsVar (Qualified Nothing slId)
  in
    Tuple
      [ mkConst subId subExpr
      , JsFor
          { initIdent: jId
          , initExpr: JsInt 0
          , endIdent: Just (Tuple slId (JsProp subVar "length"))
          , cond: JsBinary JsLt jVar slVar
          , step: JsAssign jVar (JsBinary JsAdd jVar (JsInt 1))
          , body:
              [ JsExprStmt (JsCall (JsProp resVar "push") [ JsArrayVal (JsIndex subVar jVar) ]) ]
          }
      ]
      env3

stripTrailingContinue :: Array JsStmt -> Array JsStmt
stripTrailingContinue stmts = case Array.unsnoc stmts of
  Just { init, last: JsContinue } -> init
  _ -> stmts

hasReturnInsideLoop :: Array JsStmt -> Boolean
hasReturnInsideLoop = Array.any case _ of
  JsIf _ t f -> hasReturnInsideLoop t || hasReturnInsideLoop f
  JsWhile _ b -> hasAnyReturn b
  JsFor r -> hasAnyReturn r.body
  JsForIn r -> hasAnyReturn r.body
  JsLabeled _ b -> hasReturnInsideLoop b
  _ -> false

hasAnyReturn :: Array JsStmt -> Boolean
hasAnyReturn = Array.any case _ of
  JsReturn _ -> true
  JsIf _ t f -> hasAnyReturn t || hasAnyReturn f
  JsWhile _ b -> hasAnyReturn b
  JsFor r -> hasAnyReturn r.body
  JsForIn r -> hasAnyReturn r.body
  JsLabeled _ b -> hasAnyReturn b
  _ -> false

isValElem :: JsArrayElem -> Boolean
isValElem = case _ of
  JsArrayVal _ -> true
  JsArraySpread _ -> false

isSimpleArg :: JsExpr -> Boolean
isSimpleArg = case _ of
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

emitEqArrayLoop
  :: forall env
   . (String -> env -> Tuple JsIdent env)
  -> env
  -> Boolean
  -> Array JsStmt
  -> (env -> JsExpr -> JsExpr -> { env :: env, prefix :: Array JsStmt, expr :: JsExpr })
  -> JsExpr
  -> JsExpr
  -> JsExpr
emitEqArrayLoop genFresh env1 primEq cbSetup apply2 xsJs ysJs =
  let
    Tuple xsId env2 = genFresh "xs" env1
    Tuple ysId env3 = genFresh "ys" env2
    Tuple lenId env4 = genFresh "len" env3
    Tuple idxId env5 = genFresh "i" env4
    xsVar = JsVar (Qualified Nothing xsId)
    ysVar = JsVar (Qualified Nothing ysId)
    lenVar = JsVar (Qualified Nothing lenId)
    idxVar = JsVar (Qualified Nothing idxId)
    aEl = JsIndex xsVar idxVar
    bEl = JsIndex ysVar idxVar
    cmpBody =
      if primEq then [ JsIf (JsBinary JsNotEq aEl bEl) [ JsReturn (Just (JsBool false)) ] [] ]
      else
        let
          applied = apply2 env5 aEl bEl
        in
          applied.prefix
            <> [ JsIf (JsUnary JsNot applied.expr) [ JsReturn (Just (JsBool false)) ] [] ]
  in
    JsCall
      ( JsArrow []
          ( cbSetup
              <>
                [ mkConst xsId xsJs
                , mkConst ysId ysJs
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
          )
      )
      []
