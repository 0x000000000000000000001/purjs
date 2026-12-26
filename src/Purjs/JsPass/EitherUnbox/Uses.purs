-- | Shared `Either` pattern matchers, return-accumulator detection, wrapper
-- | emission, and unboxed payload use verification/rewriting for `EitherUnbox`.
module Purjs.JsPass.EitherUnbox.Uses
  ( CurriedInfo
  , EitherTag(..)
  , FnInfo
  , canRewriteCbCallBlock
  , collectCurriedWrappers
  , collectRetAccumVars
  , isRewritableDispatch
  , matchAnyTagCheck
  , matchDirectOrCurriedCall
  , matchEitherCtor
  , matchEitherTagCheck
  , mkIsLeft
  , mkLeftExpr
  , peelCurriedApp
  , peelCurriedCall
  , rewriteUnboxedUses
  , safeUnboxedUses
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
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
  )
import Purjs.JsPass.AstUtil (countLocalRefsStmts, endsWithControlTransfer)
import Purjs.RuntimeNames as RN
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type FnInfo =
  { unboxedId :: JsIdent
  , arity :: Int
  , cbParams :: Map Int Int
  }

type CurriedInfo =
  { targetId :: JsIdent
  , arity :: Int
  }

data EitherTag
  = TagLeft
  | TagRight

derive instance Eq EitherTag

mkLeftExpr :: JsExpr -> JsExpr
mkLeftExpr err = JsNew (JsRuntimeRef RN.leftClassHelper) [ JsArrayVal err ]

mkIsLeft :: JsExpr -> JsExpr
mkIsLeft x = JsBinary JsInstanceOf x (JsRuntimeRef RN.leftClassHelper)

-- | Recognize `const f = ($a0) => ($a1) => f$u($a0, $a1)` curried wrappers.
collectCurriedWrappers :: Array JsStmt -> Map JsIdent CurriedInfo
collectCurriedWrappers = foldl step Map.empty
  where
  step acc = case _ of
    JsConst bs | [ Tuple wrapId rhs ] <- NonEmptyArray.toArray bs ->
      case peelCurried rhs [] of
        Just { params, targetId, args }
          | Array.length params >= 2 && params == args ->
              Map.insert wrapId { targetId, arity: Array.length params } acc
        _ -> acc
    _ -> acc

  peelCurried expr acc = case expr of
    JsArrow [ p ] [ JsReturn (Just inner) ] -> peelCurried inner (Array.snoc acc p)
    JsCall (JsVar (Qualified Nothing targetId)) callArgs -> do
      argIds <- traverseVarIds callArgs
      Just { params: acc, targetId, args: argIds }
    _ -> Nothing

  traverseVarIds elems =
    let
      ids = Array.mapMaybe
        ( \el -> case el of
            JsArrayVal (JsVar (Qualified Nothing id)) -> Just id
            _ -> Nothing
        )
        elems
    in
      if Array.length ids == Array.length elems then Just ids else Nothing

-- | Peel a curried call chain `f(a0)(a1)...(a_{m-1})` (`m >= 1`) into `{ headId, args }`.
peelCurriedApp :: JsExpr -> Maybe { headId :: JsIdent, args :: Array JsExpr }
peelCurriedApp = go []
  where
  go acc = case _ of
    JsCall fn [ JsArrayVal arg ] -> go (Array.cons arg acc) fn
    JsVar (Qualified Nothing headId) | not (Array.null acc) -> Just { headId, args: acc }
    _ -> Nothing

-- | Peel a curried call `wrap(a0)...(a_{m-1})` (`1 <= m <= ci.arity`) targeting
-- | an uncurried function `ci.targetId` of arity `ci.arity`.
peelCurriedCall
  :: Map JsIdent CurriedInfo
  -> JsExpr
  -> Maybe { targetId :: JsIdent, arity :: Int, args :: Array JsExpr }
peelCurriedCall curried expr = do
  { headId, args } <- peelCurriedApp expr
  ci <- Map.lookup headId curried
  if Array.length args <= ci.arity then
    Just { targetId: ci.targetId, arity: ci.arity, args }
  else Nothing

-- | Match either a direct uncurried call `f(a0, ..., a_{k-1})` or a saturated
-- | curried call `fWrap(a0)...(a_{k-1})` targeting an eligible `Either` function.
matchDirectOrCurriedCall
  :: Map JsIdent FnInfo
  -> Map JsIdent CurriedInfo
  -> JsExpr
  -> Maybe { calleeId :: JsIdent, info :: FnInfo, args :: Array JsExpr }
matchDirectOrCurriedCall eligible curried expr = case expr of
  JsCall (JsVar (Qualified Nothing calleeId)) elems
    | Just info <- Map.lookup calleeId eligible
    , Array.length elems == info.arity -> do
        args <- traversePlainElems elems
        Just { calleeId, info, args }
  _ -> do
    c <- peelCurriedCall curried expr
    info <- Map.lookup c.targetId eligible
    if Array.length c.args == info.arity then
      Just { calleeId: c.targetId, info, args: c.args }
    else Nothing
  where
  traversePlainElems elems =
    let
      vals = Array.mapMaybe
        ( case _ of
            JsArrayVal e -> Just e
            JsArraySpread _ -> Nothing
        )
        elems
    in
      if Array.length vals == Array.length elems then Just vals else Nothing

matchEitherCtor :: JsExpr -> Maybe (Tuple EitherTag JsExpr)
matchEitherCtor = case _ of
  JsObject [ JsObjProp "tag" tagExpr, JsObjProp "_1" val ] -> case tagExpr of
    JsComment "Left" (JsInt 0) -> Just (Tuple TagLeft val)
    JsComment "Right" (JsInt 1) -> Just (Tuple TagRight val)
    _ -> Nothing
  _ -> Nothing

matchAnyTagCheck :: JsExpr -> Maybe (Tuple JsIdent EitherTag)
matchAnyTagCheck = case _ of
  JsBinary JsEq (JsProp (JsVar (Qualified Nothing id)) "tag") tagExpr ->
    Tuple id <$> case tagExpr of
      JsInt 0 -> Just TagLeft
      JsComment "Left" (JsInt 0) -> Just TagLeft
      JsInt 1 -> Just TagRight
      JsComment "Right" (JsInt 1) -> Just TagRight
      _ -> Nothing
  _ -> Nothing

matchEitherTagCheck :: JsIdent -> JsExpr -> Maybe EitherTag
matchEitherTagCheck target = case _ of
  JsBinary JsEq (JsProp (JsVar (Qualified Nothing id)) "tag") tagExpr | id == target ->
    case tagExpr of
      JsInt 0 -> Just TagLeft
      JsComment "Left" (JsInt 0) -> Just TagLeft
      JsInt 1 -> Just TagRight
      JsComment "Right" (JsInt 1) -> Just TagRight
      _ -> Nothing
  _ -> Nothing

collectRetAccumVars :: Array JsStmt -> Set JsIdent
collectRetAccumVars body =
  let
    cands = Array.mapMaybe matchInitLet body
  in
    Set.fromFoldable (Array.filter (isValidRetAccum body) cands)
  where
  matchInitLet = case _ of
    JsLet bs | [ Tuple id (Just JsUndefined) ] <- NonEmptyArray.toArray bs -> Just id
    JsLet bs | [ Tuple id Nothing ] <- NonEmptyArray.toArray bs -> Just id
    _ -> Nothing

isValidRetAccum :: Array JsStmt -> JsIdent -> Boolean
isValidRetAccum stmts target =
  let
    st = checkStmts stmts { assigns: 0, rets: 0, ok: true }
  in
    st.ok && st.assigns > 0 && st.rets > 0
  where
  checkStmts xs acc = foldl checkStmt acc xs

  checkStmt acc stmt
    | not acc.ok = acc
    | otherwise = case stmt of
        JsLet bs | [ Tuple id _ ] <- NonEmptyArray.toArray bs, id == target -> acc
        JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs) | id == target ->
          if countLocalRefsStmts target [ JsExprStmt rhs ] > 0 then acc { ok = false }
          else acc { assigns = acc.assigns + 1 }
        JsReturn (Just (JsVar (Qualified Nothing id))) | id == target ->
          acc { rets = acc.rets + 1 }
        JsIf c t f ->
          if countLocalRefsStmts target [ JsExprStmt c ] > 0 then acc { ok = false }
          else checkStmts f (checkStmts t acc)
        JsWhile c b ->
          if countLocalRefsStmts target [ JsExprStmt c ] > 0 then acc { ok = false }
          else checkStmts b acc
        other ->
          if countLocalRefsStmts target [ other ] > 0 then acc { ok = false } else acc

-- | Verify every `const $x = p(arg)` directly in `stmts` satisfies a rewritable
-- | Either dispatch pattern so unboxed callback params are never left boxed.
canRewriteCbCallBlock :: JsIdent -> Boolean -> Array JsStmt -> Boolean
canRewriteCbCallBlock p inUnboxedFn stmts = go 0
  where
  len = Array.length stmts

  go ix
    | ix >= len = true
    | otherwise = case Array.index stmts ix of
        Nothing -> true
        Just (JsConst bs)
          | [ Tuple xId (JsCall (JsVar (Qualified Nothing fnId)) [ JsArrayVal _ ]) ] <-
              NonEmptyArray.toArray bs
          , fnId == p ->
              isRewritableDispatch inUnboxedFn xId stmts ix && go (ix + 1)
        _ -> go (ix + 1)

isRewritableDispatch :: Boolean -> JsIdent -> Array JsStmt -> Int -> Boolean
isRewritableDispatch inUnboxedFn xId stmts ix =
  let
    rest = Array.drop (ix + 1) stmts
  in
    case rest of
      [ JsReturn (Just (JsVar (Qualified Nothing retId))) ] | inUnboxedFn && retId == xId -> true
      _ -> case Array.index stmts (ix + 1) >>= matchTagIf xId of
        Nothing -> false
        Just (Tuple t1 b1) -> case Array.index stmts (ix + 2) >>= matchTagIf xId of
          Just (Tuple t2 b2) ->
            let
              hasFail = case Array.index stmts (ix + 3) of
                Just (JsExprStmt (JsRuntimeCall "fail" [])) -> true
                _ -> false
              afterStmts = Array.drop (if hasFail then ix + 4 else ix + 3) stmts
            in
              t1 /= t2 && countLocalRefsStmts xId afterStmts == 0
                && endsWithControlTransfer b1
                && endsWithControlTransfer b2
                && safeUnboxedUses inUnboxedFn xId t1 b1
                && safeUnboxedUses inUnboxedFn xId t2 b2
          Nothing ->
            let
              t2 = if t1 == TagLeft then TagRight else TagLeft
              tail = Array.drop (ix + 2) stmts
            in
              endsWithControlTransfer b1 && safeUnboxedUses inUnboxedFn xId t1 b1
                && safeUnboxedUses inUnboxedFn xId t2 tail
  where
  matchTagIf id = case _ of
    JsIf c body [] | Just tag <- matchEitherTagCheck id c -> Just (Tuple tag body)
    _ -> Nothing

safeUnboxedUses :: Boolean -> JsIdent -> EitherTag -> Array JsStmt -> Boolean
safeUnboxedUses inUnboxedFn target _ = Array.all checkStmt
  where
  checkStmt = case _ of
    JsReturn (Just (JsVar (Qualified Nothing id))) | id == target -> true
    JsConst bs -> Array.all (\(Tuple _ e) -> checkExpr e) (NonEmptyArray.toArray bs)
    JsLet bs -> Array.all (\(Tuple _ mb) -> maybe true checkExpr mb) (NonEmptyArray.toArray bs)
    JsExprStmt (JsAssign (JsVar (Qualified Nothing _)) (JsVar (Qualified Nothing id)))
      | id == target && inUnboxedFn -> false
    JsExprStmt e -> checkExpr e
    JsReturn mb -> maybe true checkExpr mb
    JsIf c t f -> checkExpr c && Array.all checkStmt t && Array.all checkStmt f
    JsWhile c b -> checkExpr c && Array.all checkStmt b
    JsFor r -> checkExpr r.initExpr && maybe true (\(Tuple _ e) -> checkExpr e) r.endIdent
      && checkExpr r.cond
      && checkExpr r.step
      && Array.all checkStmt r.body
    JsForIn r -> checkExpr r.objExpr && (r.keyIdent == target || Array.all checkStmt r.body)
    _ -> true

  checkExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) "_1" | id == target -> true
    JsVar (Qualified Nothing id) | id == target -> false
    JsRuntimeCall _ args -> Array.all checkExpr args
    JsIntrinsic _ args -> Array.all checkExpr args
    JsArray elems -> Array.all (\el -> checkExpr (arrE el)) elems
    JsObject elems -> Array.all (\el -> checkExpr (objE el)) elems
    JsProp e _ -> checkExpr e
    JsIndex a b -> checkExpr a && checkExpr b
    JsCall fn args -> checkExpr fn && Array.all (\el -> checkExpr (arrE el)) args
    JsNew fn args -> checkExpr fn && Array.all (\el -> checkExpr (arrE el)) args
    JsArrow params body -> Array.elem target params || Array.all checkStmt body
    JsUnary _ e -> checkExpr e
    JsBinary _ a b -> checkExpr a && checkExpr b
    JsTernary c t f -> checkExpr c && checkExpr t && checkExpr f
    JsAssign a b -> checkExpr a && checkExpr b
    JsSeq es -> Array.all checkExpr es
    JsPure e -> checkExpr e
    JsComment _ e -> checkExpr e
    _ -> true

  arrE = case _ of
    JsArrayVal e -> e
    JsArraySpread e -> e

  objE = case _ of
    JsObjProp _ e -> e
    JsObjSpread e -> e

rewriteUnboxedUses :: Boolean -> JsIdent -> EitherTag -> Array JsStmt -> Array JsStmt
rewriteUnboxedUses inUnboxedFn target tag = map (rwUseStmt inUnboxedFn target tag)

rwUseStmt :: Boolean -> JsIdent -> EitherTag -> JsStmt -> JsStmt
rwUseStmt inUnboxedFn target tag stmt = case stmt of
  JsReturn (Just (JsVar (Qualified Nothing id))) | id == target ->
    JsReturn (Just (rewriteReturnVar inUnboxedFn target tag))
  JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (rwUseExpr target tag e)) bs)
  JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map (rwUseExpr target tag) mb)) bs)
  JsExprStmt e -> JsExprStmt (rwUseExpr target tag e)
  JsReturn mb -> JsReturn (map (rwUseExpr target tag) mb)
  JsIf c t f -> JsIf (rwUseExpr target tag c) (map goS t) (map goS f)
  JsWhile c b -> JsWhile (rwUseExpr target tag c) (map goS b)
  JsFor r -> JsFor r
    { initExpr = rwUseExpr target tag r.initExpr
    , endIdent = map (\(Tuple id e) -> Tuple id (rwUseExpr target tag e)) r.endIdent
    , cond = rwUseExpr target tag r.cond
    , step = rwUseExpr target tag r.step
    , body = map goS r.body
    }
  JsForIn r -> JsForIn r
    { objExpr = rwUseExpr target tag r.objExpr
    , body = if r.keyIdent == target then r.body else map goS r.body
    }
  other -> other
  where
  goS s = rwUseStmt inUnboxedFn target tag s

rewriteReturnVar :: Boolean -> JsIdent -> EitherTag -> JsExpr
rewriteReturnVar inUnboxedFn target tag =
  let
    xVar = JsVar (Qualified Nothing target)
  in
    if inUnboxedFn then xVar
    else case tag of
      TagLeft -> JsObject
        [ JsObjProp "tag" (JsComment "Left" (JsInt 0)), JsObjProp "_1" (JsProp xVar "v") ]
      TagRight -> JsObject
        [ JsObjProp "tag" (JsComment "Right" (JsInt 1)), JsObjProp "_1" xVar ]

rwUseExpr :: JsIdent -> EitherTag -> JsExpr -> JsExpr
rwUseExpr target tag = go
  where
  xVar = JsVar (Qualified Nothing target)
  payload = case tag of
    TagLeft -> JsProp xVar "v"
    TagRight -> xVar

  go = case _ of
    JsProp (JsVar (Qualified Nothing id)) "_1" | id == target -> payload
    JsRuntimeCall h args -> JsRuntimeCall h (map go args)
    JsIntrinsic op args -> JsIntrinsic op (map go args)
    JsArray elems -> JsArray (map rwArr elems)
    JsObject elems -> JsObject (map rwObj elems)
    JsProp e p -> JsProp (go e) p
    JsIndex a b -> JsIndex (go a) (go b)
    JsCall fn args -> JsCall (go fn) (map rwArr args)
    JsNew fn args -> JsNew (go fn) (map rwArr args)
    JsArrow params body ->
      if Array.elem target params then JsArrow params body
      else JsArrow params (map (rwUseStmt false target tag) body)
    JsUnary op e -> JsUnary op (go e)
    JsBinary op a b -> JsBinary op (go a) (go b)
    JsTernary c t f -> JsTernary (go c) (go t) (go f)
    JsAssign a b -> JsAssign (go a) (go b)
    JsSeq es -> JsSeq (map go es)
    JsPure e -> JsPure (go e)
    JsComment l e -> JsComment l (go e)
    other -> other

  rwArr = case _ of
    JsArrayVal e -> JsArrayVal (go e)
    JsArraySpread e -> JsArraySpread (go e)

  rwObj = case _ of
    JsObjProp k e -> JsObjProp k (go e)
    JsObjSpread e -> JsObjSpread (go e)
