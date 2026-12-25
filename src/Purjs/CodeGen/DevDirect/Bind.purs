-- | Top-level and local binding lowering (`NonRec`, `Rec`, self-TCO, and lazy
-- | recursive thunks) for `Purjs.CodeGen.DevDirect`.
module Purjs.CodeGen.DevDirect.Bind
  ( BindHooks
  , emitTopBind
  , emitLetTail
  , lazyTopIdent
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
import Data.List (List(..))
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types as Mu
import Purjs.CodeGen.DevDirect.Case
  ( DevEnv
  , DevTcoCtx
  , LocalRef(..)
  , freshGen
  , freshLocal
  , restoreScopeWithUsed
  )
import Purjs.CodeGen.DevDirect.SelfTco
  ( bindDefines
  , isSyntacticAbs
  , isTailJoinBind
  , stripTypeApps
  , tryEmitSelfTco
  )
import Purjs.JsAst (JsExpr(..), JsIdent(..), JsStmt(..), identToString)
import Purjs.JsAst.Names (escapeIdent)
import Purjs.RuntimeNames as RN
import PureScript.Backend.Optimizer.CoreFn (Ident(..), Qualified(..))

type BindHooks =
  { emitExpr :: DevEnv -> Mu.Expr -> Tuple JsExpr DevEnv
  , emitExprArray :: DevEnv -> Array Mu.Expr -> Tuple (Array JsExpr) DevEnv
  , emitTail :: Maybe DevTcoCtx -> DevEnv -> Mu.Expr -> Tuple (Array JsStmt) DevEnv
  }

lazyTopIdent :: String -> JsIdent
lazyTopIdent name = JsGenIdent ("$lazy_" <> escapeIdent name)

emitTopBind
  :: BindHooks
  -> { stmts :: List JsStmt, env :: DevEnv }
  -> Mu.Bind
  -> { stmts :: List JsStmt, env :: DevEnv }
emitTopBind hooks acc = case _ of
  Mu.NonRec _ ident rhs ->
    let
      Tuple rawExpr env1 = hooks.emitExpr acc.env rhs
      jsExpr = markTopPure rawExpr
      stmt = JsConst (NEA.singleton (Tuple (JsUserIdent (Ident ident)) jsExpr))
      env2 = case scalarLiteralOf rhs of
        Just litJs -> env1 { scalarTops = Map.insert ident litJs env1.scalarTops }
        Nothing -> env1
    in
      { stmts: Cons stmt acc.stmts, env: env2 }
  Mu.Rec bs -> emitTopRec hooks acc bs

emitTopRec
  :: BindHooks
  -> { stmts :: List JsStmt, env :: DevEnv }
  -> Array { ann :: Mu.Ann, ident :: String, expr :: Mu.Expr }
  -> { stmts :: List JsStmt, env :: DevEnv }
emitTopRec hooks acc bs = case bs of
  [ single ]
    | Just res <- tryEmitSelfTco tcoHooks true single.ident single.expr acc.env ->
        let
          stmt = JsConst (NEA.singleton (Tuple (JsUserIdent (Ident single.ident)) res.expr))
        in
          { stmts: Cons stmt acc.stmts, env: res.env }
  _ ->
    let
      nonLambdas = Array.filter (\b -> not (isSyntacticAbs b.expr)) bs
    in
      if Array.null nonLambdas then foldl emitDirect acc bs
      else emitLazyTopRec hooks acc bs nonLambdas
  where
  tcoHooks = { emitExprArray: hooks.emitExprArray, emitTail: hooks.emitTail }
  emitDirect a b =
    let
      Tuple jsExpr env1 = hooks.emitExpr a.env b.expr
      stmt = JsConst (NEA.singleton (Tuple (JsUserIdent (Ident b.ident)) (markTopPure jsExpr)))
    in
      { stmts: Cons stmt a.stmts, env: env1 }

emitLazyTopRec
  :: BindHooks
  -> { stmts :: List JsStmt, env :: DevEnv }
  -> Array { ann :: Mu.Ann, ident :: String, expr :: Mu.Expr }
  -> Array { ann :: Mu.Ann, ident :: String, expr :: Mu.Expr }
  -> { stmts :: List JsStmt, env :: DevEnv }
emitLazyTopRec hooks acc bs nonLambdas =
  let
    lazyNames = Set.fromFoldable (map _.ident nonLambdas)
    lambdas = Array.filter (\b -> isSyntacticAbs b.expr) bs
    recEnv = acc.env { lazyTopNames = Set.union acc.env.lazyTopNames lazyNames }
    lazyRes = foldl emitThunk { stmts: acc.stmts, env: recEnv } nonLambdas
    lamRes = foldl emitLam { stmts: lazyRes.stmts, env: lazyRes.env } lambdas
    allStmts = foldl
      ( \s b ->
          Cons
            ( JsConst
                ( NEA.singleton
                    ( Tuple (JsUserIdent (Ident b.ident))
                        (JsPure (JsCall (JsVar (Qualified Nothing (lazyTopIdent b.ident))) []))
                    )
                )
            )
            s
      )
      lamRes.stmts
      nonLambdas
    envAfter = lamRes.env { lazyTopNames = acc.env.lazyTopNames }
  in
    { stmts: allStmts, env: envAfter }
  where
  emitThunk a b =
    let
      Tuple bodyStmts env1 = hooks.emitTail Nothing a.env b.expr
      thunk = JsRuntimeCall RN.bindingHelper [ JsString b.ident, JsArrow [] bodyStmts ]
      stmt = JsConst (NEA.singleton (Tuple (lazyTopIdent b.ident) thunk))
    in
      { stmts: Cons stmt a.stmts, env: env1 { usesBinding = true } }

  emitLam a b =
    let
      Tuple jsExpr env1 = hooks.emitExpr a.env b.expr
      stmt = JsConst (NEA.singleton (Tuple (JsUserIdent (Ident b.ident)) jsExpr))
    in
      { stmts: Cons stmt a.stmts, env: env1 }

emitLetTail
  :: BindHooks
  -> Maybe DevTcoCtx
  -> DevEnv
  -> Array Mu.Bind
  -> Mu.Expr
  -> Tuple (Array JsStmt) DevEnv
emitLetTail hooks tco0 env0 binds body =
  let
    Tuple stmts env1 = go 0 tco0 env0
  in
    Tuple stmts (restoreScopeWithUsed env0 env1)
  where
  go i tco env = case Array.index binds i of
    Nothing -> hooks.emitTail tco env body
    Just b -> case tco of
      Just ctx
        | Just jp <- isTailJoinBind ctx (Map.keys ctx.joinPoints) b ->
            let
              Tuple argVar env1 = freshGen "ja" env
              Tuple labelId env2 = freshGen "jp" env1
              label = identToString labelId
              tcoInner = Just
                ctx { joinPoints = Map.insert jp.name { label, argVar } ctx.joinPoints }
              Tuple innerStmts env3 = go (i + 1) tcoInner env2
              envJp0 = restoreScopeWithUsed env env3
              Tuple pId envJp1 = freshLocal jp.param envJp0
              tcoJp = Just ctx { joinPoints = Map.delete jp.param ctx.joinPoints }
              Tuple jpStmts envJp2 = hooks.emitTail tcoJp envJp1 jp.body
              argDecl = JsLet (NEA.singleton (Tuple argVar Nothing))
              labeled = JsLabeled label innerStmts
              paramDecl = JsConst (NEA.singleton (Tuple pId (JsVar (Qualified Nothing argVar))))
            in
              Tuple ([ argDecl, labeled, paramDecl ] <> jpStmts) envJp2
      _ ->
        let
          Tuple bindStmts env1 = emitLocalBind hooks (Tuple [] env) b
          tcoNext = tco >>= pruneTcoForBind b
          Tuple restStmts env2 = go (i + 1) tcoNext env1
        in
          Tuple (bindStmts <> restStmts) env2

pruneTcoForBind :: Mu.Bind -> DevTcoCtx -> Maybe DevTcoCtx
pruneTcoForBind b ctx
  | not ctx.isTopLevel && bindDefines ctx.selfName b = Nothing
  | otherwise = case b of
      Mu.NonRec _ n _ -> Just ctx { joinPoints = Map.delete n ctx.joinPoints }
      Mu.Rec rbs ->
        Just ctx { joinPoints = foldl (\m rb -> Map.delete rb.ident m) ctx.joinPoints rbs }

emitLocalBind :: BindHooks -> Tuple (Array JsStmt) DevEnv -> Mu.Bind -> Tuple (Array JsStmt) DevEnv
emitLocalBind hooks (Tuple acc env0) = case _ of
  Mu.NonRec _ ident rhs ->
    let
      Tuple jsExpr env1 = hooks.emitExpr env0 rhs
      Tuple id env2 = freshLocal ident env1
    in
      Tuple (Array.snoc acc (JsConst (NEA.singleton (Tuple id jsExpr)))) env2
  Mu.Rec bs -> emitLocalRec hooks acc env0 bs

emitLocalRec
  :: BindHooks
  -> Array JsStmt
  -> DevEnv
  -> Array { ann :: Mu.Ann, ident :: String, expr :: Mu.Expr }
  -> Tuple (Array JsStmt) DevEnv
emitLocalRec hooks acc env0 bs = case bs of
  [ single ]
    | Just res <- tryEmitSelfTco tcoHooks false single.ident single.expr env0 ->
        let
          Tuple id env1 = freshLocal single.ident res.env
        in
          Tuple (Array.snoc acc (JsConst (NEA.singleton (Tuple id res.expr)))) env1
  _ ->
    let
      nonLambdas = Array.filter (\b -> not (isSyntacticAbs b.expr)) bs
    in
      if Array.null nonLambdas then
        let
          Tuple boundIds env1 = foldl allocId (Tuple [] env0) bs
          Tuple stmts env2 = foldl emitOne (Tuple [] env1) (Array.zip boundIds bs)
        in
          Tuple (acc <> stmts) env2
      else
        emitLazyLocalRec hooks acc env0 bs nonLambdas
  where
  tcoHooks = { emitExprArray: hooks.emitExprArray, emitTail: hooks.emitTail }
  allocId (Tuple ids e) b =
    let
      Tuple id e1 = freshLocal b.ident e
    in
      Tuple (Array.snoc ids id) e1
  emitOne (Tuple ss e) (Tuple id b) =
    let
      Tuple jsExpr e1 = hooks.emitExpr e b.expr
    in
      Tuple (Array.snoc ss (JsConst (NEA.singleton (Tuple id jsExpr)))) e1

emitLazyLocalRec
  :: BindHooks
  -> Array JsStmt
  -> DevEnv
  -> Array { ann :: Mu.Ann, ident :: String, expr :: Mu.Expr }
  -> Array { ann :: Mu.Ann, ident :: String, expr :: Mu.Expr }
  -> Tuple (Array JsStmt) DevEnv
emitLazyLocalRec hooks acc env0 bs nonLambdas =
  let
    lambdas = Array.filter (\b -> isSyntacticAbs b.expr) bs
    Tuple lazyPairs env1 = foldl allocLazy (Tuple [] env0) nonLambdas
    Tuple lamPairs env2 = foldl allocLam (Tuple [] env1) lambdas
    Tuple thunkStmts env3 = foldl emitThunk (Tuple [] env2) lazyPairs
    Tuple lamStmts env4 = foldl emitLam (Tuple [] env3) lamPairs
    Tuple forceRes env5 = foldl emitForce (Tuple [] env4) lazyPairs
  in
    Tuple (acc <> thunkStmts <> lamStmts <> forceRes) env5
  where
  allocLazy (Tuple ps e) b =
    let
      Tuple lid e1 = freshGen ("lazy_" <> escapeIdent b.ident) e
      e2 = e1 { localMap = Map.insert b.ident (LocalLazy lid) e1.localMap }
    in
      Tuple (Array.snoc ps (Tuple lid b)) e2
  allocLam (Tuple ps e) b =
    let
      Tuple id e1 = freshLocal b.ident e
    in
      Tuple (Array.snoc ps (Tuple id b)) e1
  emitThunk (Tuple ss e) (Tuple lid b) =
    let
      Tuple bodyStmts e1 = hooks.emitTail Nothing e b.expr
      thunk = JsRuntimeCall RN.bindingHelper [ JsString b.ident, JsArrow [] bodyStmts ]
    in
      Tuple (Array.snoc ss (JsConst (NEA.singleton (Tuple lid thunk)))) (e1 { usesBinding = true })
  emitLam (Tuple ss e) (Tuple id b) =
    let
      Tuple jsExpr e1 = hooks.emitExpr e b.expr
    in
      Tuple (Array.snoc ss (JsConst (NEA.singleton (Tuple id jsExpr)))) e1
  emitForce (Tuple ss e) (Tuple lid b) =
    let
      Tuple id e1 = freshLocal b.ident e
      stmt = JsConst (NEA.singleton (Tuple id (JsCall (JsVar (Qualified Nothing lid)) [])))
    in
      Tuple (Array.snoc ss stmt) e1

markTopPure :: JsExpr -> JsExpr
markTopPure e = case e of
  JsCall _ _ -> JsPure e
  _ -> e

scalarLiteralOf :: Mu.Expr -> Maybe JsExpr
scalarLiteralOf expr = case stripTypeApps expr of
  Mu.Literal _ lit -> case lit of
    Mu.IntLiteral n -> Just (JsInt n)
    Mu.NumberLiteral n -> Just (JsNumber n)
    Mu.StringLiteral s -> Just (JsString s)
    Mu.CharLiteral c -> Just (JsString (SCU.singleton c))
    Mu.BooleanLiteral b -> Just (JsBool b)
    _ -> Nothing
  _ -> Nothing
