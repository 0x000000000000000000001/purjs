-- | IIFE sum-constructor consumer deforestation (including nested `Maybe (Either)`)
-- | for `Purjs.JsPass.MaybeDeforest`.
module Purjs.JsPass.MaybeDeforest.IifeConsumer
  ( tryRewriteCtorIifeConsumer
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
import Purjs.JsPass.AstUtil
  ( endsWithControlTransfer
  , isImmutablePureExpr
  , isSimpleAtom
  , localRefsInExpr
  , localRefsInStmt
  )
import Purjs.JsPass.MaybeDeforest.Fields
  ( extractCtorApp
  , extractIntTag
  , hasTopDeclCapture
  , matchTagIf
  , onlyFieldReads
  , replaceFieldReads
  )
import Purjs.JsPass.Scope (allBoundInStmts, spliceBranchClean)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type RewriteStep =
  { nextIx :: Int
  , emitted :: Array JsStmt
  }

-- | Deforest `const tmp = (() => { <all-ctor returns> })();` followed by
-- | `if (tmp !== Nothing) { body1 } rest` (or two tag `if`s) with zero blowup.
tryRewriteCtorIifeConsumer
  :: Set JsIdent
  -> Set JsIdent
  -> (Array JsStmt -> Array JsStmt)
  -> Array JsStmt
  -> Int
  -> Maybe RewriteStep
tryRewriteCtorIifeConsumer mutated used rewriteBlock stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple tmpId iifeBody <- matchIifeBind stmt0
  stmt1 <- Array.index stmts (ix + 1)
  Tuple tag1 body1 <- matchTagIf tmpId stmt1
  case Array.index stmts (ix + 2) >>= matchTagIf tmpId of
    Just (Tuple tag2 body2) ->
      let
        restStart = ix + 3
        hasFail = case Array.index stmts restStart of
          Just (JsExprStmt (JsRuntimeCall "fail" [])) -> true
          _ -> false
        afterIdx = if hasFail then restStart + 1 else restStart
        restStmts = Array.drop afterIdx stmts
      in
        if
          not (Array.null restStmts)
            || not (endsWithControlTransfer body1 && endsWithControlTransfer body2)
            || not (onlyFieldReads tmpId body1 && onlyFieldReads tmpId body2) then Nothing
        else
          specializeIifeReturns mutated used rewriteBlock tmpId iifeBody
            [ Tuple tag1 body1, Tuple tag2 body2 ]
            (Array.length stmts)
    Nothing ->
      let
        restStmts = Array.drop (ix + 2) stmts
      in
        if
          not (endsWithControlTransfer body1 && endsWithControlTransfer restStmts)
            || not (onlyFieldReads tmpId body1 && onlyFieldReads tmpId restStmts) then Nothing
        else
          let
            fallTag = if tag1 == 1 then 0 else 1
          in
            specializeIifeReturns mutated used rewriteBlock tmpId iifeBody
              [ Tuple tag1 body1, Tuple fallTag restStmts ]
              (Array.length stmts)

specializeIifeReturns
  :: Set JsIdent
  -> Set JsIdent
  -> (Array JsStmt -> Array JsStmt)
  -> JsIdent
  -> Array JsStmt
  -> Array (Tuple Int (Array JsStmt))
  -> Int
  -> Maybe RewriteStep
specializeIifeReturns mutated used rewriteBlock tmpId iifeBody arms nextIx = do
  let
    iifeBound = allBoundInStmts iifeBody
    usedAll = Set.union used iifeBound
    armMap = Map.fromFoldable arms
    armsRefs = foldl
      ( \s (Tuple _ b) ->
          Set.union s (foldl (\s2 st -> Set.union s2 (localRefsInStmt st)) Set.empty b)
      )
      Set.empty
      arms
  if not (Set.isEmpty (Set.intersection iifeBound (Set.delete tmpId armsRefs))) then Nothing
  else do
    spec <- mapReturns (resolveReturn mutated usedAll tmpId armMap) iifeBody
    let
      counts = foldl (\m k -> Map.insertWith (+) k 1 m) Map.empty spec.keys
      okCounts = Array.all
        ( \(Tuple k cnt) -> cnt <= 1 || maybe false (\b -> Array.length b <= 3)
            (Map.lookup k spec.armBodies)
        )
        (Map.toUnfoldable counts :: Array (Tuple String Int))
    if not okCounts then Nothing
    else Just
      { nextIx
      , emitted: [ JsReturn (Just (JsCall (JsArrow [] (rewriteBlock spec.stmts)) [])) ]
      }

resolveReturn
  :: Set JsIdent
  -> Set JsIdent
  -> JsIdent
  -> Map Int (Array JsStmt)
  -> JsExpr
  -> Maybe { key :: String, body :: Array JsStmt, origBody :: Array JsStmt }
resolveReturn mutated used tmpId armMap retExpr = do
  ctor <- extractCtorApp retExpr
  armBody <- Map.lookup ctor.tag armMap
  let safeNested fs = Array.all (\e -> isImmutablePureExpr mutated e && isSimpleAtom e) fs
  case ctor.fields, matchNestedField1Dispatch tmpId armBody of
    [ JsTernary innerCond tExpr fExpr ], Just nested
      | Just cT <- extractCtorApp tExpr
      , Just cF <- extractCtorApp fExpr
      , Just bT <- Map.lookup cT.tag nested.branches
      , Just bF <- Map.lookup cF.tag nested.branches
      , safeNested cT.fields
      , safeNested cF.fields
      , not (hasTopDeclCapture tmpId [ tExpr ] bT)
      , not (hasTopDeclCapture tmpId [ fExpr ] bF)
      , not (hasNestedField1Capture cT.fields bT)
      , not (hasNestedField1Capture cF.fields bF) ->
          Just
            { key: show ctor.tag <> ":tern"
            , body:
                [ JsIf innerCond (replaceNestedField1 tmpId cT.fields bT)
                    (replaceNestedField1 tmpId cF.fields bF)
                ]
            , origBody: armBody
            }
    [ innerExpr ], Just nested | Just innerCtor <- extractCtorApp innerExpr ->
      case Map.lookup innerCtor.tag nested.branches of
        Just innerBody
          | safeNested innerCtor.fields
              && not (hasTopDeclCapture tmpId [ innerExpr ] innerBody)
              && not (hasNestedField1Capture innerCtor.fields innerBody) ->
              Just
                { key: show ctor.tag <> ":" <> show innerCtor.tag
                , body: replaceNestedField1 tmpId innerCtor.fields innerBody
                , origBody: innerBody
                }
        _ ->
          if hasTopDeclCapture tmpId ctor.fields armBody then Nothing
          else Just
            { key: show ctor.tag
            , body: replaceFieldReads mutated used false tmpId ctor.fields armBody
            , origBody: armBody
            }
    _, _ ->
      if hasTopDeclCapture tmpId ctor.fields armBody then Nothing
      else Just
        { key: show ctor.tag
        , body: replaceFieldReads mutated used false tmpId ctor.fields armBody
        , origBody: armBody
        }

type SpecResult =
  { stmts :: Array JsStmt
  , keys :: Array String
  , armBodies :: Map String (Array JsStmt)
  }

mapReturns
  :: (JsExpr -> Maybe { key :: String, body :: Array JsStmt, origBody :: Array JsStmt })
  -> Array JsStmt
  -> Maybe SpecResult
mapReturns f = go [] [] Map.empty
  where
  go acc keys bodies rem = case Array.uncons rem of
    Nothing -> Just { stmts: acc, keys, armBodies: bodies }
    Just { head, tail } -> case head of
      JsReturn (Just e) -> do
        r <- f e
        let spliced = spliceBranchClean Set.empty acc r.body tail
        go (acc <> spliced) (Array.snoc keys r.key) (Map.insert r.key r.origBody bodies) tail
      JsReturn Nothing -> Nothing
      JsIf c t el -> do
        rt <- mapReturns f t
        re <- mapReturns f el
        go (Array.snoc acc (JsIf c rt.stmts re.stmts))
          (keys <> rt.keys <> re.keys)
          (Map.union bodies (Map.union rt.armBodies re.armBodies))
          tail
      JsWhile _ _ -> Nothing
      JsFor _ -> Nothing
      JsForIn _ -> Nothing
      other -> go (Array.snoc acc other) keys bodies tail

matchNestedField1Dispatch
  :: JsIdent -> Array JsStmt -> Maybe { branches :: Map Int (Array JsStmt) }
matchNestedField1Dispatch tmpId stmts = case stmts of
  [ s1, s2 ] -> matchTwo s1 s2
  [ s1, s2, JsExprStmt (JsRuntimeCall "fail" []) ] -> matchTwo s1 s2
  _ -> Nothing
  where
  matchTwo s1 s2 = do
    Tuple t1 b1 <- matchNestedTagIf tmpId s1
    Tuple t2 b2 <- matchNestedTagIf tmpId s2
    if
      t1 /= t2 && endsWithControlTransfer b1 && endsWithControlTransfer b2
        && onlyNestedField1Reads tmpId b1
        && onlyNestedField1Reads tmpId b2 then
      Just { branches: Map.fromFoldable [ Tuple t1 b1, Tuple t2 b2 ] }
    else Nothing

matchNestedTagIf :: JsIdent -> JsStmt -> Maybe (Tuple Int (Array JsStmt))
matchNestedTagIf tmpId = case _ of
  JsIf (JsBinary JsEq (JsProp (JsProp (JsVar (Qualified Nothing id)) "_1") "tag") tagExpr) body []
    | id == tmpId -> Tuple <$> extractIntTag tagExpr <*> Just body
  _ -> Nothing

onlyNestedField1Reads :: JsIdent -> Array JsStmt -> Boolean
onlyNestedField1Reads target = Array.all checkStmt
  where
  checkStmt = case _ of
    JsConst bs -> Array.all (\(Tuple _ e) -> checkExpr e) (NonEmptyArray.toArray bs)
    JsLet bs -> Array.all (\(Tuple _ mb) -> maybe true checkExpr mb) (NonEmptyArray.toArray bs)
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
    JsProp (JsProp (JsVar (Qualified Nothing id)) "_1") prop | id == target ->
      prop == "_1" || prop == "_2" || prop == "_3" || prop == "_4"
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

hasNestedField1Capture :: Array JsExpr -> Array JsStmt -> Boolean
hasNestedField1Capture fields body =
  let
    bound = allBoundInStmts body
  in
    Array.any (\e -> not (Set.isEmpty (Set.intersection bound (localRefsInExpr e)))) fields

replaceNestedField1 :: JsIdent -> Array JsExpr -> Array JsStmt -> Array JsStmt
replaceNestedField1 target fields = map rwStmt
  where
  rwStmt = case _ of
    JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (rwExpr e)) bs)
    JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map rwExpr mb)) bs)
    JsExprStmt e -> JsExprStmt (rwExpr e)
    JsReturn mb -> JsReturn (map rwExpr mb)
    JsIf c t f -> JsIf (rwExpr c) (map rwStmt t) (map rwStmt f)
    JsWhile c b -> JsWhile (rwExpr c) (map rwStmt b)
    JsFor r -> JsFor r
      { initExpr = rwExpr r.initExpr
      , endIdent = map (\(Tuple id e) -> Tuple id (rwExpr e)) r.endIdent
      , cond = rwExpr r.cond
      , step = rwExpr r.step
      , body = map rwStmt r.body
      }
    JsForIn r -> JsForIn r
      { objExpr = rwExpr r.objExpr
      , body = if r.keyIdent == target then r.body else map rwStmt r.body
      }
    other -> other

  rwExpr = case _ of
    JsProp (JsProp (JsVar (Qualified Nothing id)) "_1") prop
      | id == target, Just e <- lookupNestedField fields prop -> e
    JsRuntimeCall h args -> JsRuntimeCall h (map rwExpr args)
    JsIntrinsic op args -> JsIntrinsic op (map rwExpr args)
    JsArray elems -> JsArray (map (mapArr rwExpr) elems)
    JsObject elems -> JsObject (map (mapObj rwExpr) elems)
    JsProp e p -> JsProp (rwExpr e) p
    JsIndex a b -> JsIndex (rwExpr a) (rwExpr b)
    JsCall fn args -> JsCall (rwExpr fn) (map (mapArr rwExpr) args)
    JsNew fn args -> JsNew (rwExpr fn) (map (mapArr rwExpr) args)
    JsArrow params body ->
      if Array.elem target params then JsArrow params body else JsArrow params (map rwStmt body)
    JsUnary op e -> JsUnary op (rwExpr e)
    JsBinary op a b -> JsBinary op (rwExpr a) (rwExpr b)
    JsTernary c t f -> JsTernary (rwExpr c) (rwExpr t) (rwExpr f)
    JsAssign a b -> JsAssign (rwExpr a) (rwExpr b)
    JsSeq es -> JsSeq (map rwExpr es)
    JsPure e -> JsPure (rwExpr e)
    JsComment l e -> JsComment l (rwExpr e)
    other -> other

lookupNestedField :: Array JsExpr -> String -> Maybe JsExpr
lookupNestedField fields = case _ of
  "_1" -> Array.index fields 0
  "_2" -> Array.index fields 1
  "_3" -> Array.index fields 2
  "_4" -> Array.index fields 3
  _ -> Nothing

mapArr :: (JsExpr -> JsExpr) -> JsArrayElem -> JsArrayElem
mapArr f = case _ of
  JsArrayVal e -> JsArrayVal (f e)
  JsArraySpread e -> JsArraySpread (f e)

mapObj :: (JsExpr -> JsExpr) -> JsObjElem -> JsObjElem
mapObj f = case _ of
  JsObjProp k e -> JsObjProp k (f e)
  JsObjSpread e -> JsObjSpread (f e)

matchIifeBind :: JsStmt -> Maybe (Tuple JsIdent (Array JsStmt))
matchIifeBind = case _ of
  JsConst bs | [ Tuple id (JsCall (JsArrow [] body) []) ] <- NonEmptyArray.toArray bs ->
    Just (Tuple id body)
  _ -> Nothing
