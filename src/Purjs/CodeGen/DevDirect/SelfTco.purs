-- | Direct single-function self-TCO emission and join-point matching for
-- | `Purjs.CodeGen.DevDirect`.
module Purjs.CodeGen.DevDirect.SelfTco
  ( tryEmitSelfTco
  , emitSelfTailStep
  , matchSelfTailCall
  , matchJoinCall
  , module CheckExport
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types as Mu
import Purjs.CodeGen.DevDirect.Case
  ( DevEnv
  , DevJoinPoint
  , DevTcoCtx
  , LocalRef(..)
  , freshGen
  , freshLocal
  , restoreScope
  )
import Purjs.CodeGen.DevDirect.SelfTcoCheck
  ( bodyContainsClosure
  , isSelfTailOnly
  , isSelfVar
  , peelAbsParams
  , peelAppSpine
  , stripTypeApps
  )
import Purjs.CodeGen.DevDirect.SelfTcoCheck
  ( bindDefines
  , isSyntacticAbs
  , isTailJoinBind
  , peelAppSpine
  , stripTypeApps
  ) as CheckExport
import Purjs.JsAst (JsExpr(..), JsIdent, JsStmt(..))
import Purjs.JsAst.Names (escapeIdent)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type SelfTcoHooks =
  { emitExprArray :: DevEnv -> Array Mu.Expr -> Tuple (Array JsExpr) DevEnv
  , emitTail :: Maybe DevTcoCtx -> DevEnv -> Mu.Expr -> Tuple (Array JsStmt) DevEnv
  }

-- | Emit stack-safe `while (true)` self-TCO for single self-recursive functions
-- | whose every self-reference is a saturated tail call (including through
-- | short-circuit `&&`/`||` and local tail-continuation join points).
tryEmitSelfTco
  :: SelfTcoHooks
  -> Boolean
  -> String
  -> Mu.Expr
  -> DevEnv
  -> Maybe { expr :: JsExpr, env :: DevEnv }
tryEmitSelfTco hooks isTop ident expr env0 =
  let
    Tuple params body = peelAbsParams expr
    arity = Array.length params
    ctx =
      { selfName: ident
      , isTopLevel: isTop
      , modParts: env0.currentModParts
      , paramIdents: []
      , joinPoints: Map.empty
      }
  in
    if arity == 0 || (not isTop && Array.elem ident params) || not (isSelfTailOnly ctx arity body) then
      Nothing
    else
      let
        needsSnap = bodyContainsClosure ctx body
        Tuple outerIds env1 = foldl allocParam (Tuple [] env0) params
        Tuple mutIds env2 = foldl (allocMut (not needsSnap)) (Tuple [] env1) params
        Tuple snapRes env3 =
          if needsSnap then allocSnapshots params mutIds env2
          else Tuple [] env2
        tcoCtx = ctx { paramIdents = mutIds }
        Tuple bodyStmts env4 = hooks.emitTail (Just tcoCtx) env3 body
        letDecls = Array.zipWith (\m o -> Tuple m (Just (JsVar (Qualified Nothing o)))) mutIds
          outerIds
        loopBody = snapRes <> bodyStmts
        loopBlock = case NEA.fromArray letDecls of
          Just ne -> [ JsLet ne, JsWhile (JsBool true) loopBody ]
          Nothing -> [ JsWhile (JsBool true) loopBody ]
        wrapped = wrapArrows outerIds loopBlock
      in
        Just { expr: wrapped, env: restoreScope env0 env4 }
  where
  allocParam (Tuple ids e) p =
    let
      Tuple id e1 = freshLocal p e
    in
      Tuple (Array.snoc ids id) e1
  allocMut bindMap (Tuple ids e) p =
    let
      Tuple mid e1 = freshGen ("t_" <> escapeIdent p) e
      e2 =
        if bindMap then e1 { localMap = Map.insert p (LocalStrict mid) e1.localMap }
        else e1
    in
      Tuple (Array.snoc ids mid) e2

allocSnapshots :: Array String -> Array JsIdent -> DevEnv -> Tuple (Array JsStmt) DevEnv
allocSnapshots params mutIds env0 =
  let
    Tuple pairs env1 = foldl step (Tuple [] env0) (Array.zip params mutIds)
    stmts = case NEA.fromArray pairs of
      Just ne -> [ JsConst ne ]
      Nothing -> []
  in
    Tuple stmts env1
  where
  step (Tuple ps e) (Tuple p mid) =
    let
      Tuple cid e1 = freshGen ("c_" <> escapeIdent p) e
      e2 = e1 { localMap = Map.insert p (LocalStrict cid) e1.localMap }
    in
      Tuple (Array.snoc ps (Tuple cid (JsVar (Qualified Nothing mid)))) e2

wrapArrows :: Array JsIdent -> Array JsStmt -> JsExpr
wrapArrows params bodyStmts = case Array.unsnoc params of
  Nothing -> JsArrow [] bodyStmts
  Just { init, last } ->
    Array.foldr
      (\p inner -> JsArrow [ p ] [ JsReturn (Just inner) ])
      (JsArrow [ last ] bodyStmts)
      init

emitSelfTailStep
  :: (DevEnv -> Array Mu.Expr -> Tuple (Array JsExpr) DevEnv)
  -> DevTcoCtx
  -> DevEnv
  -> Array Mu.Expr
  -> Tuple (Array JsStmt) DevEnv
emitSelfTailStep emitArr ctx env0 args =
  let
    Tuple argJsList env1 = emitArr env0 args
    Tuple tmpPairs env2 = foldl allocTmp (Tuple [] env1) argJsList
    tmpDecls = map (\(Tuple t a) -> JsConst (NEA.singleton (Tuple t a))) tmpPairs
    assigns = Array.zipWith
      ( \p (Tuple t _) -> JsExprStmt
          (JsAssign (JsVar (Qualified Nothing p)) (JsVar (Qualified Nothing t)))
      )
      ctx.paramIdents
      tmpPairs
  in
    Tuple (tmpDecls <> assigns <> [ JsContinue ]) env2
  where
  allocTmp (Tuple ps e) a =
    let
      Tuple t e1 = freshGen "n" e
    in
      Tuple (Array.snoc ps (Tuple t a)) e1

matchSelfTailCall :: DevTcoCtx -> Mu.Expr -> Maybe (Array Mu.Expr)
matchSelfTailCall ctx expr =
  let
    Tuple hd args = peelAppSpine expr
  in
    if isSelfVar ctx (stripTypeApps hd) && Array.length args == Array.length ctx.paramIdents then
      Just args
    else
      Nothing

matchJoinCall :: DevTcoCtx -> Mu.Expr -> Maybe { jp :: DevJoinPoint, arg :: Mu.Expr }
matchJoinCall ctx expr =
  let
    Tuple hd args = peelAppSpine expr
  in
    case stripTypeApps hd, args of
      Mu.Var _ (Mu.Qualified Nothing name), [ arg ] ->
        map (\jp -> { jp, arg }) (Map.lookup name ctx.joinPoints)
      _, _ -> Nothing
