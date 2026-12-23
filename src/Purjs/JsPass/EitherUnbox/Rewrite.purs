-- | Unboxed statement/expression rewriter for `Purjs.JsPass.EitherUnbox`.
module Purjs.JsPass.EitherUnbox.Rewrite
  ( rewriteStmts
  , rewriteBoxedCallSites
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , declaredInStmts
  , endsWithControlTransfer
  , localRefsInStmts
  )
import Purjs.JsPass.EitherUnbox.Uses
  ( CurriedInfo
  , EitherTag(..)
  , FnInfo
  , matchEitherCtor
  , matchEitherTagCheck
  , mkIsLeft
  , mkLeftExpr
  , rewriteUnboxedUses
  , safeUnboxedUses
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type RewriteCtx =
  { eligible :: Map JsIdent FnInfo
  , curried :: Map JsIdent CurriedInfo
  , cbParamIds :: Set JsIdent
  , retAccums :: Set JsIdent
  , inUnboxedFn :: Boolean
  }

rewriteStmts
  :: Map JsIdent FnInfo
  -> Map JsIdent CurriedInfo
  -> Set JsIdent
  -> Set JsIdent
  -> Array JsStmt
  -> Array JsStmt
rewriteStmts eligible curried cbParamIds retAccums =
  rwBlock { eligible, curried, cbParamIds, retAccums, inUnboxedFn: true } Map.empty

rewriteBoxedCallSites
  :: Map JsIdent FnInfo -> Map JsIdent CurriedInfo -> Array JsStmt -> Array JsStmt
rewriteBoxedCallSites eligible curried =
  rwBlock
    { eligible, curried, cbParamIds: Set.empty, retAccums: Set.empty, inUnboxedFn: false }
    Map.empty

rwBlock :: RewriteCtx -> Map JsIdent EitherTag -> Array JsStmt -> Array JsStmt
rwBlock ctx knownTags stmts = go 0 knownTags []
  where
  len = Array.length stmts

  go ix kt acc
    | ix >= len = acc
    | otherwise = case tryRewriteUnboxedCall ctx kt stmts ix of
        Just { nextIx, emitted } -> go nextIx kt (acc <> emitted)
        Nothing -> case Array.index stmts ix of
          Nothing -> acc
          Just stmt -> go (ix + 1) kt (Array.snoc acc (rwSingleStmt ctx kt stmt))

rwSingleStmt :: RewriteCtx -> Map JsIdent EitherTag -> JsStmt -> JsStmt
rwSingleStmt ctx knownTags = case _ of
  JsConst bs
    | [ Tuple id (JsCall (JsArrow [] innerBody) []) ] <- NonEmptyArray.toArray bs ->
        let
          innerCtx = ctx { inUnboxedFn = false, retAccums = Set.empty }
        in
          JsConst
            ( NonEmptyArray.singleton
                (Tuple id (JsCall (JsArrow [] (rwBlock innerCtx Map.empty innerBody)) []))
            )
  JsReturn (Just e) | ctx.inUnboxedFn ->
    JsReturn (Just (unboxRetExpr ctx knownTags e))
  JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs)
    | ctx.inUnboxedFn && Set.member id ctx.retAccums ->
        JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) (unboxRetExpr ctx knownTags rhs))
  JsIf c t f ->
    let
      kt = case matchAnyTagCheck c of
        Just (Tuple v tag) -> Map.insert v tag knownTags
        Nothing -> knownTags
    in
      JsIf c (rwBlock ctx kt t) (rwBlock ctx knownTags f)
  JsWhile c b -> JsWhile c (rwBlock ctx knownTags b)
  JsFor r -> JsFor (r { body = rwBlock ctx knownTags r.body })
  JsForIn r -> JsForIn (r { body = rwBlock ctx knownTags r.body })
  other -> other

matchAnyTagCheck :: JsExpr -> Maybe (Tuple JsIdent EitherTag)
matchAnyTagCheck = case _ of
  JsBinary JsEq (JsProp (JsVar (Qualified Nothing id)) "tag") tagExpr -> case tagExpr of
    JsInt 0 -> Just (Tuple id TagLeft)
    JsComment "Left" (JsInt 0) -> Just (Tuple id TagLeft)
    JsInt 1 -> Just (Tuple id TagRight)
    JsComment "Right" (JsInt 1) -> Just (Tuple id TagRight)
    _ -> Nothing
  _ -> Nothing

unboxRetExpr :: RewriteCtx -> Map JsIdent EitherTag -> JsExpr -> JsExpr
unboxRetExpr ctx knownTags expr = case matchEitherCtor expr of
  Just (Tuple TagLeft err) -> mkLeftExpr err
  Just (Tuple TagRight val) -> val
  Nothing -> case expr of
    JsTernary c t f ->
      JsTernary c (unboxRetExpr ctx knownTags t) (unboxRetExpr ctx knownTags f)
    JsCall fn args
      | Just unboxedCall <- rewriteEligibleCall ctx fn args ->
          unboxedCall
    JsVar (Qualified Nothing id)
      | Set.member id ctx.retAccums -> expr
      | Just TagLeft <- Map.lookup id knownTags -> mkLeftExpr (JsProp expr "_1")
      | Just TagRight <- Map.lookup id knownTags -> JsProp expr "_1"
    JsCall (JsArrow [] body) [] ->
      JsCall (JsArrow [] (rwBlock ctx knownTags body)) []
    other -> other

tryRewriteUnboxedCall
  :: RewriteCtx
  -> Map JsIdent EitherTag
  -> Array JsStmt
  -> Int
  -> Maybe { nextIx :: Int, emitted :: Array JsStmt }
tryRewriteUnboxedCall ctx knownTags stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple xId callExpr <- matchEligibleCallBind ctx stmt0
  let rest = Array.drop (ix + 1) stmts
  case rest of
    [ JsReturn (Just (JsVar (Qualified Nothing retId))) ]
      | ctx.inUnboxedFn && retId == xId ->
          Just { nextIx: Array.length stmts, emitted: [ JsReturn (Just callExpr) ] }
    _ -> case tryMatchTwoBranchDispatch ctx knownTags xId callExpr stmts ix of
      Just r -> Just r
      Nothing -> tryMatchSingleLeftGuard ctx knownTags xId callExpr rest (Array.length stmts)

tryMatchTwoBranchDispatch
  :: RewriteCtx
  -> Map JsIdent EitherTag
  -> JsIdent
  -> JsExpr
  -> Array JsStmt
  -> Int
  -> Maybe { nextIx :: Int, emitted :: Array JsStmt }
tryMatchTwoBranchDispatch ctx knownTags xId callExpr stmts ix = do
  s1 <- Array.index stmts (ix + 1)
  Tuple t1 b1 <- matchTagIf xId s1
  s2 <- Array.index stmts (ix + 2)
  Tuple t2 b2 <- matchTagIf xId s2
  if t1 == t2 then Nothing
  else do
    let
      restStart = ix + 3
      hasFail = case Array.index stmts restStart of
        Just (JsExprStmt (JsRuntimeCall "fail" [])) -> true
        _ -> false
      afterIdx = if hasFail then restStart + 1 else restStart
      afterStmts = Array.drop afterIdx stmts
    if countLocalRefsStmts xId afterStmts > 0 then Nothing
    else if not (endsWithControlTransfer b1 && endsWithControlTransfer b2) then Nothing
    else if
      not (safeUnboxedUses ctx.inUnboxedFn xId t1 b1 && safeUnboxedUses ctx.inUnboxedFn xId t2 b2) then
      Nothing
    else
      let
        b1' = rwBlock ctx knownTags (rewriteUnboxedUses ctx.inUnboxedFn xId t1 b1)
        b2' = rwBlock ctx knownTags (rewriteUnboxedUses ctx.inUnboxedFn xId t2 b2)
        guard1 =
          if t1 == TagLeft then mkIsLeft (JsVar (Qualified Nothing xId))
          else JsUnary JsNot (mkIsLeft (JsVar (Qualified Nothing xId)))
        bindStmt = JsConst (NonEmptyArray.singleton (Tuple xId callExpr))
        outerNames = Set.union (declaredInStmts stmts) (localRefsInStmts stmts)
        canSpliceB2 = Set.isEmpty (Set.intersection (declaredInStmts b2') outerNames)
        dispatchStmts =
          if canSpliceB2 then Array.cons (JsIf guard1 b1' []) b2'
          else [ JsIf guard1 b1' b2' ]
      in
        Just { nextIx: afterIdx, emitted: Array.cons bindStmt dispatchStmts }

tryMatchSingleLeftGuard
  :: RewriteCtx
  -> Map JsIdent EitherTag
  -> JsIdent
  -> JsExpr
  -> Array JsStmt
  -> Int
  -> Maybe { nextIx :: Int, emitted :: Array JsStmt }
tryMatchSingleLeftGuard ctx knownTags xId callExpr rest totalLen = do
  { head: s1, tail } <- Array.uncons rest
  Tuple t1 b1 <- matchTagIf xId s1
  if not (endsWithControlTransfer b1) then Nothing
  else
    let
      t2 = if t1 == TagLeft then TagRight else TagLeft
    in
      if
        not
          (safeUnboxedUses ctx.inUnboxedFn xId t1 b1 && safeUnboxedUses ctx.inUnboxedFn xId t2 tail) then
        Nothing
      else
        let
          b1' = rwBlock ctx knownTags (rewriteUnboxedUses ctx.inUnboxedFn xId t1 b1)
          tail' = rwBlock ctx knownTags (rewriteUnboxedUses ctx.inUnboxedFn xId t2 tail)
          guard1 =
            if t1 == TagLeft then mkIsLeft (JsVar (Qualified Nothing xId))
            else JsUnary JsNot (mkIsLeft (JsVar (Qualified Nothing xId)))
          bindStmt = JsConst (NonEmptyArray.singleton (Tuple xId callExpr))
        in
          Just { nextIx: totalLen, emitted: [ bindStmt, JsIf guard1 b1' [] ] <> tail' }

matchTagIf :: JsIdent -> JsStmt -> Maybe (Tuple EitherTag (Array JsStmt))
matchTagIf xId = case _ of
  JsIf c body [] | Just tag <- matchEitherTagCheck xId c -> Just (Tuple tag body)
  _ -> Nothing

matchEligibleCallBind :: RewriteCtx -> JsStmt -> Maybe (Tuple JsIdent JsExpr)
matchEligibleCallBind ctx = case _ of
  JsConst bs
    | [ Tuple xId (JsCall fn args) ] <- NonEmptyArray.toArray bs
    , Just unboxedCall <- rewriteEligibleCall ctx fn args ->
        Just (Tuple xId unboxedCall)
  _ -> Nothing

rewriteEligibleCall :: RewriteCtx -> JsExpr -> Array JsArrayElem -> Maybe JsExpr
rewriteEligibleCall ctx fn args = case fn of
  JsVar (Qualified Nothing calleeId)
    | Set.member calleeId ctx.cbParamIds
    , [ JsArrayVal _ ] <- args ->
        Just (JsCall fn args)
    | Just info <- Map.lookup calleeId ctx.eligible
    , Array.length args == info.arity -> do
        plainArgs <- traversePlain args
        rwArgs <- traverseWithIndex
          ( \idx a ->
              if Set.member idx info.cbParams then JsArrayVal <$> unboxCbArgZeroAlloc ctx a
              else Just (JsArrayVal a)
          )
          plainArgs
        Just (JsCall (JsVar (Qualified Nothing info.unboxedId)) rwArgs)
  _ -> Nothing

traverseWithIndex :: forall a b. (Int -> a -> Maybe b) -> Array a -> Maybe (Array b)
traverseWithIndex f xs = go 0 []
  where
  go i acc = case Array.index xs i of
    Nothing -> Just acc
    Just x -> case f i x of
      Nothing -> Nothing
      Just y -> go (i + 1) (Array.snoc acc y)

unboxCbArgZeroAlloc :: RewriteCtx -> JsExpr -> Maybe JsExpr
unboxCbArgZeroAlloc ctx arg = case arg of
  JsVar (Qualified Nothing id)
    | Set.member id ctx.cbParamIds -> Just arg
    | Just info <- Map.lookup id ctx.eligible
    , Set.isEmpty info.cbParams ->
        Just (JsVar (Qualified Nothing info.unboxedId))
  JsArrow [ p ] body
    | isSimpleInlineEitherArrow body ->
        Just (JsArrow [ p ] (rewriteStmts ctx.eligible ctx.curried Set.empty Set.empty body))
  _ -> Nothing

isSimpleInlineEitherArrow :: Array JsStmt -> Boolean
isSimpleInlineEitherArrow = case _ of
  [ JsReturn (Just (JsTernary _ t f)) ] ->
    isJust (matchEitherCtor t) && isJust (matchEitherCtor f)
  [ JsReturn (Just e) ] -> isJust (matchEitherCtor e)
  _ -> false

traversePlain :: Array JsArrayElem -> Maybe (Array JsExpr)
traversePlain elems =
  let
    vals = Array.mapMaybe
      ( case _ of
          JsArrayVal e -> Just e
          JsArraySpread _ -> Nothing
      )
      elems
  in
    if Array.length vals == Array.length elems then Just vals else Nothing
