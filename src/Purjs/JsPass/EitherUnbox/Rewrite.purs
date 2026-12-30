-- | Unboxed statement/expression rewriter for `Purjs.JsPass.EitherUnbox`.
module Purjs.JsPass.EitherUnbox.Rewrite
  ( rewriteStmts
  , rewriteBoxedCallSites
  ) where

import Prelude

import Control.Alternative ((<|>))
import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl, foldr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust)
import Data.Set (Set)
import Data.Set as Set
import Data.TraversableWithIndex (traverseWithIndex)
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , declaredInStmts
  , endsWithControlTransfer
  , localRefsInStmts
  )
import Purjs.JsPass.EitherUnbox.Flatten (tryFlattenUnboxedIife, trySinkCallIntoIife)
import Purjs.JsPass.EitherUnbox.ReturnCheck (bodyAlwaysReturnsEither)
import Purjs.JsPass.EitherUnbox.Uses
  ( CurriedInfo
  , EitherTag(..)
  , FnInfo
  , collectRetAccumVars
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
  )
import Purjs.JsPass.Scope (disjointRenderedNames, pickFresh)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type RewriteCtx =
  { eligible :: Map JsIdent FnInfo
  , curried :: Map JsIdent CurriedInfo
  , cbParamArities :: Map JsIdent Int
  , retAccums :: Set JsIdent
  , scopeParams :: Set JsIdent
  , inUnboxedFn :: Boolean
  }

arity1Cbs :: Map JsIdent Int -> Set JsIdent
arity1Cbs = Map.keys <<< Map.filter (_ == 1)

rewriteStmts
  :: Map JsIdent FnInfo
  -> Map JsIdent CurriedInfo
  -> Map JsIdent Int
  -> Set JsIdent
  -> Set JsIdent
  -> Array JsStmt
  -> Array JsStmt
rewriteStmts eligible curried cbParamArities retAccums scopeParams =
  rwBlock { eligible, curried, cbParamArities, retAccums, scopeParams, inUnboxedFn: true } Map.empty

rewriteBoxedCallSites
  :: Map JsIdent FnInfo -> Map JsIdent CurriedInfo -> Set JsIdent -> Array JsStmt -> Array JsStmt
rewriteBoxedCallSites eligible curried scopeParams =
  rwBlock
    { eligible
    , curried
    , cbParamArities: Map.empty
    , retAccums: Set.empty
    , scopeParams
    , inUnboxedFn: false
    }
    Map.empty

rwBlock :: RewriteCtx -> Map JsIdent EitherTag -> Array JsStmt -> Array JsStmt
rwBlock ctx knownTags stmts = go 0 knownTags []
  where
  len = Array.length stmts

  go ix kt acc
    | ix >= len = acc
    | ctx.inUnboxedFn
    , ix + 2 == len
    , Just (JsConst bs) <- Array.index stmts ix
    , [ Tuple id rhs ] <- NonEmptyArray.toArray bs
    , Just (JsReturn (Just (JsVar (Qualified Nothing retId)))) <- Array.index stmts (ix + 1)
    , id == retId
    , not (Set.member id (localRefsInStmts [ JsExprStmt rhs ])) =
        Array.snoc acc (JsReturn (Just (unboxRetExpr ctx kt rhs)))
    | Just sunk <- trySinkCallIntoIife (\fn a -> isJust (rewriteEligibleCall ctx fn a)) stmts ix =
        acc <> rwBlock ctx kt sunk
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
          innerCtx = ctx { inUnboxedFn = false, retAccums = Set.empty, scopeParams = Set.empty }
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
      childCtx = ctx { scopeParams = Set.empty }
    in
      JsIf c (rwBlock childCtx kt t) (rwBlock childCtx knownTags f)
  JsWhile c b -> JsWhile c (rwBlock (ctx { scopeParams = Set.empty }) knownTags b)
  JsFor r -> JsFor (r { body = rwBlock (ctx { scopeParams = Set.empty }) knownTags r.body })
  JsForIn r -> JsForIn (r { body = rwBlock (ctx { scopeParams = Set.empty }) knownTags r.body })
  other -> other

unboxRetExpr :: RewriteCtx -> Map JsIdent EitherTag -> JsExpr -> JsExpr
unboxRetExpr ctx knownTags expr = case matchEitherCtor expr of
  Just (Tuple TagLeft err) -> mkLeftExpr err
  Just (Tuple TagRight val) -> val
  Nothing -> case expr of
    JsTernary c t f ->
      JsTernary c (unboxRetExpr ctx knownTags t) (unboxRetExpr ctx knownTags f)
    JsCall (JsArrow [] body) [] ->
      JsCall (JsArrow [] (rwBlock (ctx { scopeParams = Set.empty }) knownTags body)) []
    JsCall fn args -> case rewriteEligibleCall ctx fn args of
      Just unboxedCall -> unboxedCall
      Nothing -> boxToUnboxed expr
    JsVar (Qualified Nothing id)
      | Set.member id ctx.retAccums -> expr
      | Just TagLeft <- Map.lookup id knownTags -> mkLeftExpr (JsProp expr "_1")
      | Just TagRight <- Map.lookup id knownTags -> JsProp expr "_1"
    other -> other
  where
  boxToUnboxed e =
    let
      id = JsGenIdent "$eb"
      v = JsVar (Qualified Nothing id)
    in
      JsCall
        ( JsArrow []
            [ JsConst (NonEmptyArray.singleton (Tuple id e))
            , JsReturn
                ( Just
                    ( JsTernary (JsBinary JsEq (JsProp v "tag") (JsInt 0))
                        (mkLeftExpr (JsProp v "_1"))
                        (JsProp v "_1")
                    )
                )
            ]
        )
        []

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
    _ ->
      tryMatchTwoBranchDispatch ctx knownTags xId callExpr stmts ix
        <|> tryMatchSingleLeftGuard ctx knownTags xId callExpr stmts ix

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
        childCtx = ctx { scopeParams = Set.empty }
        b1' = rwBlock childCtx knownTags (rewriteUnboxedUses ctx.inUnboxedFn xId t1 b1)
        b2' = rwBlock childCtx knownTags (rewriteUnboxedUses ctx.inUnboxedFn xId t2 b2)
        guard1 =
          if t1 == TagLeft then mkIsLeft (JsVar (Qualified Nothing xId))
          else JsUnary JsNot (mkIsLeft (JsVar (Qualified Nothing xId)))
        bindStmt = JsConst (NonEmptyArray.singleton (Tuple xId callExpr))
        beforeStmts = Array.take ix stmts
        outerScopeNames = Set.unions
          [ ctx.scopeParams
          , declaredInStmts beforeStmts
          , Set.singleton xId
          , declaredInStmts afterStmts
          , localRefsInStmts afterStmts
          ]
        canSpliceB2 = disjointRenderedNames (declaredInStmts b2') outerScopeNames
        flattenOuterNames = Set.unions
          [ outerScopeNames, declaredInStmts b2', localRefsInStmts b2' ]
        dispatchStmts =
          if canSpliceB2 then Array.cons (JsIf guard1 b1' []) b2'
          else [ JsIf guard1 b1' b2' ]
      in
        case
          if ctx.inUnboxedFn && t1 == TagLeft && canSpliceB2 then
            tryFlattenUnboxedIife xId callExpr b1' b2' flattenOuterNames
          else Nothing
          of
          Just flat -> Just { nextIx: afterIdx, emitted: flat }
          Nothing -> Just { nextIx: afterIdx, emitted: Array.cons bindStmt dispatchStmts }

tryMatchSingleLeftGuard
  :: RewriteCtx
  -> Map JsIdent EitherTag
  -> JsIdent
  -> JsExpr
  -> Array JsStmt
  -> Int
  -> Maybe { nextIx :: Int, emitted :: Array JsStmt }
tryMatchSingleLeftGuard ctx knownTags xId callExpr stmts ix = do
  let rest = Array.drop (ix + 1) stmts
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
          b1' = rwBlock (ctx { scopeParams = Set.empty }) knownTags
            (rewriteUnboxedUses ctx.inUnboxedFn xId t1 b1)
          tail' = rwBlock ctx knownTags (rewriteUnboxedUses ctx.inUnboxedFn xId t2 tail)
          guard1 =
            if t1 == TagLeft then mkIsLeft (JsVar (Qualified Nothing xId))
            else JsUnary JsNot (mkIsLeft (JsVar (Qualified Nothing xId)))
          bindStmt = JsConst (NonEmptyArray.singleton (Tuple xId callExpr))
          beforeStmts = Array.take ix stmts
          flattenOuterNames = Set.unions
            [ ctx.scopeParams
            , declaredInStmts beforeStmts
            , Set.singleton xId
            , declaredInStmts tail'
            , localRefsInStmts tail'
            ]
        in
          case
            if ctx.inUnboxedFn && t1 == TagLeft then
              tryFlattenUnboxedIife xId callExpr b1' tail' flattenOuterNames
            else Nothing
            of
            Just flat -> Just { nextIx: Array.length stmts, emitted: flat }
            Nothing ->
              Just
                { nextIx: Array.length stmts, emitted: [ bindStmt, JsIf guard1 b1' [] ] <> tail' }

matchTagIf :: JsIdent -> JsStmt -> Maybe (Tuple EitherTag (Array JsStmt))
matchTagIf xId = case _ of
  JsIf c body [] | Just tag <- matchEitherTagCheck xId c -> Just (Tuple tag body)
  _ -> Nothing

matchEligibleCallBind :: RewriteCtx -> JsStmt -> Maybe (Tuple JsIdent JsExpr)
matchEligibleCallBind ctx = case _ of
  JsConst bs
    | [ Tuple xId (JsCall (JsArrow [] innerBody) []) ] <- NonEmptyArray.toArray bs ->
        let
          innerAccums = collectRetAccumVars innerBody
        in
          if
            bodyAlwaysReturnsEither ctx.eligible ctx.curried (arity1Cbs ctx.cbParamArities)
              innerAccums
              innerBody then
            let
              innerUnboxed =
                rewriteStmts ctx.eligible ctx.curried ctx.cbParamArities innerAccums Set.empty
                  innerBody
            in
              Just (Tuple xId (JsCall (JsArrow [] innerUnboxed) []))
          else Nothing
    | [ Tuple xId (JsCall fn args) ] <- NonEmptyArray.toArray bs
    , Just unboxedCall <- rewriteEligibleCall ctx fn args ->
        Just (Tuple xId unboxedCall)
  _ -> Nothing

rewriteArgsWithCbs :: RewriteCtx -> Map Int Int -> Array JsExpr -> Maybe (Array JsArrayElem)
rewriteArgsWithCbs ctx cbParams = traverseWithIndex \idx a -> case Map.lookup idx cbParams of
  Just expAr -> JsArrayVal <$> unboxCbArgZeroAlloc ctx expAr a
  Nothing -> Just (JsArrayVal a)

rewriteEligibleCall :: RewriteCtx -> JsExpr -> Array JsArrayElem -> Maybe JsExpr
rewriteEligibleCall ctx fn args = case fn of
  JsVar (Qualified Nothing calleeId)
    | Map.lookup calleeId ctx.cbParamArities == Just 1
    , [ JsArrayVal _ ] <- args ->
        Just (JsCall fn args)
  _ -> do
    { info, args: plainArgs } <- matchDirectOrCurriedCall ctx.eligible ctx.curried (JsCall fn args)
    rwArgs <- rewriteArgsWithCbs ctx info.cbParams plainArgs
    Just (JsCall (JsVar (Qualified Nothing info.unboxedId)) rwArgs)

unboxCbArgZeroAlloc :: RewriteCtx -> Int -> JsExpr -> Maybe JsExpr
unboxCbArgZeroAlloc ctx expAr arg = case arg of
  JsVar (Qualified Nothing id)
    | Map.lookup id ctx.cbParamArities == Just expAr -> Just arg
    | expAr == 1
    , Just info <- Map.lookup id ctx.eligible
    , info.arity == 1
    , Map.isEmpty info.cbParams ->
        Just (JsVar (Qualified Nothing info.unboxedId))
  JsArrow [ p ] body
    | expAr == 1 ->
        let
          retAccums = collectRetAccumVars body
          innerCbs = Map.delete p ctx.cbParamArities
        in
          if bodyAlwaysReturnsEither ctx.eligible ctx.curried (arity1Cbs innerCbs) retAccums body then
            Just
              ( JsArrow [ p ]
                  (rewriteStmts ctx.eligible ctx.curried innerCbs retAccums (Set.singleton p) body)
              )
          else Nothing
  _ -> case peelCurriedApp arg of
    Just app
      | Just pAr <- Map.lookup app.headId ctx.cbParamArities
      , pAr - Array.length app.args == expAr ->
          Just arg
    _ -> case peelCurriedCall ctx.curried arg of
      Just part
        | part.arity - Array.length part.args == expAr
        , Just info <- Map.lookup part.targetId ctx.eligible -> do
            rwPart <- rewriteArgsWithCbs ctx info.cbParams part.args
            let
              initUsed = localRefsInStmts (map JsExprStmt part.args)
              pIds =
                ( foldl
                    ( \st _ ->
                        let
                          p = pickFresh st.used "$ea"
                        in
                          { used: Set.insert p st.used, ps: Array.snoc st.ps p }
                    )
                    { used: initUsed, ps: [] }
                    (Array.range 1 expAr)
                ).ps
              call = JsCall (JsVar (Qualified Nothing info.unboxedId))
                (rwPart <> map (JsArrayVal <<< JsVar <<< Qualified Nothing) pIds)
            Just (foldr (\p inner -> JsArrow [ p ] [ JsReturn (Just inner) ]) call pIds)
      _ -> Nothing
