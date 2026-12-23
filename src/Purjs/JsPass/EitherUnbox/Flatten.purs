-- | Local pre/post flattening helpers for `Purjs.JsPass.EitherUnbox`:
-- | 1. `inlineCurriedPartialAliases`: inlines single-use straight-line
-- |    `const d = wrap(a0)(a1)...` partial-application aliases (never inside
-- |    loops or nested arrows) so `EitherUnbox` sees the partial call directly.
-- | 2. `tryFlattenUnboxedIife`: flattens `const x = (() => { ... })();`
-- |    followed by `if (x instanceof $runtime.$Left) { return x; }` into
-- |    straight-line statements with alpha-renamed locals (eliminating closure
-- |    IIFE allocations on every `getField` / bind step).
module Purjs.JsPass.EitherUnbox.Flatten
  ( inlineCurriedPartialAliases
  , tryFlattenUnboxedIife
  , trySinkCallIntoIife
  ) where

import Prelude

import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , declaredInStmts
  , localRefsInExpr
  , localRefsInStmts
  , mapBlocksBottomUp
  , substStmts
  )
import Purjs.JsPass.EitherUnbox.Uses (CurriedInfo, mkIsLeft, peelCurriedCall)
import Purjs.JsPass.Scope (allBoundInStmts, pickFresh)
import Purjs.RuntimeNames as RN
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

inlineCurriedPartialAliases :: Map JsIdent CurriedInfo -> Array JsStmt -> Array JsStmt
inlineCurriedPartialAliases curried
  | Map.isEmpty curried = identity
  | otherwise = mapBlocksBottomUp false rewriteBlock
      where
      rewriteBlock stmts = go 0 []
        where
        len = A.length stmts

        go ix acc
          | ix >= len = acc
          | otherwise = case A.index stmts ix of
              Nothing -> acc
              Just stmt -> case matchAlias stmt (ix + 1) stmts of
                Just rewritten -> acc <> rewriteBlock rewritten
                Nothing -> go (ix + 1) (A.snoc acc stmt)

      matchAlias stmt nextIx stmts = case stmt of
        JsConst bs
          | [ Tuple id rhs ] <- NEA.toArray bs
          , Just part <- peelCurriedCall curried rhs
          , A.length part.args < part.arity ->
              let
                rest = A.drop nextIx stmts
              in
                if
                  countLocalRefsStmts id rest == 1
                    && not (usedInLoopOrArrow id rest)
                    && Set.isEmpty (Set.intersection (allBoundInStmts rest) (localRefsInExpr rhs)) then
                  Just (substStmts id rhs rest)
                else Nothing
        _ -> Nothing

usedInLoopOrArrow :: JsIdent -> Array JsStmt -> Boolean
usedInLoopOrArrow target = A.any goStmt
  where
  goStmt = case _ of
    JsConst bs -> A.any (\(Tuple _ e) -> goExpr e) (NEA.toArray bs)
    JsLet bs -> A.any (\(Tuple _ mb) -> maybe false goExpr mb) (NEA.toArray bs)
    JsExprStmt e -> goExpr e
    JsReturn mb -> maybe false goExpr mb
    JsIf c t f -> goExpr c || A.any goStmt t || A.any goStmt f
    JsWhile c b -> countLocalRefsStmts target [ JsWhile c b ] > 0
    JsFor r -> countLocalRefsStmts target [ JsFor r ] > 0
    JsForIn r -> countLocalRefsStmts target [ JsForIn r ] > 0
    _ -> false

  goExpr = case _ of
    JsCall (JsArrow [] b) [] -> A.any goStmt b
    JsArrow ps b -> not (A.elem target ps) && countLocalRefsStmts target b > 0
    JsRuntimeCall _ args -> A.any goExpr args
    JsArray es -> A.any (goExpr <<< arrE) es
    JsObject es -> A.any (goExpr <<< objE) es
    JsProp e _ -> goExpr e
    JsIndex a b -> goExpr a || goExpr b
    JsCall fn args -> goExpr fn || A.any (goExpr <<< arrE) args
    JsNew fn args -> goExpr fn || A.any (goExpr <<< arrE) args
    JsUnary _ e -> goExpr e
    JsBinary _ a b -> goExpr a || goExpr b
    JsTernary c t f -> goExpr c || goExpr t || goExpr f
    JsAssign a b -> goExpr a || goExpr b
    JsSeq es -> A.any goExpr es
    JsPure e -> goExpr e
    JsComment _ e -> goExpr e
    _ -> false

  arrE = case _ of
    JsArrayVal e -> e
    JsArraySpread e -> e

  objE = case _ of
    JsObjProp _ e -> e
    JsObjSpread e -> e

-- | Flatten `const xId = (() => { ...init, return finalExpr })();` followed by
-- | `if (xId instanceof $runtime.$Left) { return xId; } ...tail...` into
-- | straight-line statements whenever every early `return` in `init` is proven
-- | to return a `$runtime.$Left`.
tryFlattenUnboxedIife
  :: JsIdent
  -> JsExpr
  -> Array JsStmt
  -> Array JsStmt
  -> Set JsIdent
  -> Maybe (Array JsStmt)
tryFlattenUnboxedIife xId callExpr leftBranch tailStmts outerNames = case callExpr, leftBranch of
  JsCall (JsArrow [] rawInner) [], [ JsReturn (Just (JsVar (Qualified Nothing retId))) ]
    | retId == xId -> do
        let innerBody = normalizeFlippedTail rawInner
        { init, last } <- A.unsnoc innerBody
        case last of
          JsReturn (Just finalExpr)
            | allReturnsAreLeft init ->
                let
                  renamed = freshenTopDecls outerNames (A.snoc init (JsReturn (Just finalExpr)))
                in
                  case A.unsnoc renamed of
                    Just { init: init', last: JsReturn (Just final') } ->
                      let
                        xVar = JsVar (Qualified Nothing xId)
                        bindX = JsConst (NEA.singleton (Tuple xId final'))
                        needGuard = not (isProvenNonLeft init' final')
                        guardStmt =
                          if needGuard then
                            [ JsIf (mkIsLeft xVar) [ JsReturn (Just xVar) ] [] ]
                          else []
                      in
                        Just (init' <> [ bindX ] <> guardStmt <> tailStmts)
                    _ -> Nothing
          _ -> Nothing
  _, _ -> Nothing

normalizeFlippedTail :: Array JsStmt -> Array JsStmt
normalizeFlippedTail body = case A.unsnoc body of
  Just { init: init1, last: JsReturn (Just errExpr) }
    | isLeftExpr Set.empty errExpr -> case A.unsnoc init1 of
        Just { init: init0, last: JsIf (JsUnary JsNot cond) [ JsReturn (Just valExpr) ] [] } ->
          init0 <> [ JsIf cond [ JsReturn (Just errExpr) ] [], JsReturn (Just valExpr) ]
        _ -> body
  _ -> body

allReturnsAreLeft :: Array JsStmt -> Boolean
allReturnsAreLeft = go Set.empty
  where
  go knownLeft = A.all (checkStmt knownLeft)

  checkStmt knownLeft = case _ of
    JsReturn (Just e) -> isLeftExpr knownLeft e
    JsReturn Nothing -> false
    JsIf c t f ->
      let
        kl = case matchIsLeftVar c of
          Just id -> Set.insert id knownLeft
          Nothing -> knownLeft
      in
        go kl t && go knownLeft f
    JsWhile _ b -> go knownLeft b
    JsFor r -> go knownLeft r.body
    JsForIn r -> go knownLeft r.body
    _ -> true

isLeftExpr :: Set JsIdent -> JsExpr -> Boolean
isLeftExpr knownLeft = case _ of
  JsNew (JsRuntimeRef h) [ _ ] -> h == RN.leftClassHelper
  JsVar (Qualified Nothing id) -> Set.member id knownLeft
  _ -> false

matchIsLeftVar :: JsExpr -> Maybe JsIdent
matchIsLeftVar = case _ of
  JsBinary JsInstanceOf (JsVar (Qualified Nothing id)) (JsRuntimeRef h)
    | h == RN.leftClassHelper -> Just id
  _ -> Nothing

-- | True when `init` ends with `if (v instanceof $runtime.$Left) { return ...; }`
-- | (an explicit terminating guard on `v`) and `finalExpr` is `v`, or `finalExpr`
-- | is an atomic/literal non-Left value.
isProvenNonLeft :: Array JsStmt -> JsExpr -> Boolean
isProvenNonLeft init finalExpr = case finalExpr of
  JsVar (Qualified Nothing id) -> case A.last init of
    Just (JsIf c [ JsReturn _ ] []) -> matchIsLeftVar c == Just id
    _ -> false
  JsObject _ -> true
  JsArray _ -> true
  JsInt _ -> true
  JsNumber _ -> true
  JsString _ -> true
  JsBool _ -> true
  _ -> false

freshenTopDecls :: Set JsIdent -> Array JsStmt -> Array JsStmt
freshenTopDecls outerNames stmts =
  let
    topDecls = declaredInStmts stmts
    clashes = Set.intersection topDecls outerNames
  in
    if Set.isEmpty clashes then stmts
    else
      let
        allUsed = Set.unions [ outerNames, allBoundInStmts stmts, localRefsInStmts stmts ]
        res = foldl
          ( \acc oldId ->
              let
                freshId = pickFresh acc.used "$fl"
              in
                { used: Set.insert freshId acc.used
                , stmts: renameTopDecl oldId freshId acc.stmts
                }
          )
          { used: allUsed, stmts }
          (Set.toUnfoldable clashes :: Array JsIdent)
      in
        res.stmts

renameTopDecl :: JsIdent -> JsIdent -> Array JsStmt -> Array JsStmt
renameTopDecl oldId newId = go 0 []
  where
  go ix acc stmts
    | ix >= A.length stmts = acc
    | otherwise = case A.index stmts ix of
        Nothing -> acc
        Just stmt -> case stmt of
          JsConst bs | [ Tuple id rhs ] <- NEA.toArray bs, id == oldId ->
            let
              decl' = JsConst (NEA.singleton (Tuple newId rhs))
              rest' = substStmts oldId (JsVar (Qualified Nothing newId)) (A.drop (ix + 1) stmts)
            in
              acc <> [ decl' ] <> rest'
          JsLet bs | [ Tuple id mb ] <- NEA.toArray bs, id == oldId ->
            let
              decl' = JsLet (NEA.singleton (Tuple newId mb))
              rest' = substStmts oldId (JsVar (Qualified Nothing newId)) (A.drop (ix + 1) stmts)
            in
              acc <> [ decl' ] <> rest'
          _ -> go (ix + 1) (A.snoc acc stmt) stmts

-- | Sink a single-use `const x = eligibleCall(...)` into an immediately
-- | following `const y = (() => { ... })()` IIFE when `x` is only used inside
-- | that IIFE and not shadowed by it, enabling unboxed rewriting + flattening.
trySinkCallIntoIife
  :: (JsExpr -> Array JsArrayElem -> Boolean)
  -> Array JsStmt
  -> Int
  -> Maybe (Array JsStmt)
trySinkCallIntoIife isEligible stmts ix = do
  stmt0 <- A.index stmts ix
  xId <- case stmt0 of
    JsConst bs | [ Tuple id (JsCall fn args) ] <- NEA.toArray bs, isEligible fn args -> Just id
    _ -> Nothing
  stmt1 <- A.index stmts (ix + 1)
  Tuple yId innerBody <- case stmt1 of
    JsConst bs | [ Tuple y (JsCall (JsArrow [] body) []) ] <- NEA.toArray bs ->
      Just (Tuple y body)
    _ -> Nothing
  let rest = A.drop (ix + 2) stmts
  if
    countLocalRefsStmts xId rest == 0
      && countLocalRefsStmts xId innerBody > 0
      && not (Set.member xId (allBoundInStmts innerBody)) then
    let
      newIife = JsConst
        (NEA.singleton (Tuple yId (JsCall (JsArrow [] (A.cons stmt0 innerBody)) [])))
    in
      Just (A.cons newIife rest)
  else Nothing
