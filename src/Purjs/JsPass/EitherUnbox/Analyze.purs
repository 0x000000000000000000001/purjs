-- | Fixed-point `Either` return-convention eligibility analysis and callback
-- | consistency checks for `Purjs.JsPass.EitherUnbox`.
module Purjs.JsPass.EitherUnbox.Analyze
  ( TopFn
  , collectCurriedWrappers
  , collectTopFns
  , findEligibleFixedPoint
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
  , JsExpr(..)
  , JsIdent(..)
  , JsObjElem(..)
  , JsStmt(..)
  , identToString
  )
import Purjs.JsPass.AstUtil (countLocalRefsStmts)
import Purjs.JsPass.EitherUnbox.Uses
  ( CurriedInfo
  , EitherTag
  , FnInfo
  , canRewriteCbCallBlock
  , collectRetAccumVars
  , matchAnyTagCheck
  , matchEitherCtor
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type TopFn =
  { fnId :: JsIdent
  , params :: Array JsIdent
  , body :: Array JsStmt
  , retAccums :: Set JsIdent
  , candCbParams :: Set Int
  }

collectTopFns :: Array JsStmt -> Array TopFn
collectTopFns = Array.mapMaybe \stmt -> case stmt of
  JsConst bs
    | [ Tuple fnId (JsArrow params body) ] <- NonEmptyArray.toArray bs
    , not (Array.null params) ->
        Just
          { fnId
          , params
          , body
          , retAccums: collectRetAccumVars body
          , candCbParams: findCandidateCbParams params body
          }
  _ -> Nothing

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

findCandidateCbParams :: Array JsIdent -> Array JsStmt -> Set Int
findCandidateCbParams params body =
  Set.fromFoldable
    $ Array.mapMaybe identity
    $ Array.mapWithIndex
        (\idx p -> if isEitherCallbackParam p body then Just idx else Nothing)
        params

type CbScan = { calls :: Int, passed :: Int, ok :: Boolean }

isEitherCallbackParam :: JsIdent -> Array JsStmt -> Boolean
isEitherCallbackParam p body =
  let
    st = foldl (scanCbStmt p) { calls: 0, passed: 0, ok: true } body
  in
    st.ok && (st.calls > 0 || st.passed > 0)

scanCbStmt :: JsIdent -> CbScan -> JsStmt -> CbScan
scanCbStmt p acc stmt
  | not acc.ok = acc
  | otherwise = case stmt of
      JsConst bs
        | [ Tuple _ (JsCall (JsVar (Qualified Nothing fnId)) [ JsArrayVal arg ]) ] <-
            NonEmptyArray.toArray bs
        , fnId == p ->
            if countLocalRefsStmts p [ JsExprStmt arg ] > 0 then acc { ok = false }
            else acc { calls = acc.calls + 1 }
        | otherwise ->
            foldl (\a (Tuple _ e) -> scanCbExpr p a e) acc (NonEmptyArray.toArray bs)
      JsLet bs ->
        foldl (\a (Tuple _ mb) -> maybe a (scanCbExpr p a) mb) acc (NonEmptyArray.toArray bs)
      JsReturn (Just (JsCall (JsVar (Qualified Nothing fnId)) [ JsArrayVal arg ]))
        | fnId == p ->
            if countLocalRefsStmts p [ JsExprStmt arg ] > 0 then acc { ok = false }
            else acc { calls = acc.calls + 1 }
      JsReturn (Just e) -> scanCbExpr p acc e
      JsReturn Nothing -> acc
      JsExprStmt e -> scanCbExpr p acc e
      JsIf c t f -> foldl (scanCbStmt p) (foldl (scanCbStmt p) (scanCbExpr p acc c) t) f
      JsWhile c b -> foldl (scanCbStmt p) (scanCbExpr p acc c) b
      JsFor r ->
        let
          a1 = maybe (scanCbExpr p acc r.initExpr)
            (\(Tuple _ e) -> scanCbExpr p (scanCbExpr p acc r.initExpr) e)
            r.endIdent
        in
          foldl (scanCbStmt p) (scanCbExpr p (scanCbExpr p a1 r.cond) r.step) r.body
      JsForIn r ->
        if r.keyIdent == p then scanCbExpr p acc r.objExpr
        else foldl (scanCbStmt p) (scanCbExpr p acc r.objExpr) r.body
      _ -> acc

scanCbExpr :: JsIdent -> CbScan -> JsExpr -> CbScan
scanCbExpr p acc = case _ of
  JsCall (JsVar (Qualified Nothing _)) args ->
    foldl
      ( \a el -> case el of
          JsArrayVal (JsVar (Qualified Nothing id)) | id == p -> a { passed = a.passed + 1 }
          _ -> scanCbExpr p a (arrExpr el)
      )
      acc
      args
  JsVar (Qualified Nothing id) | id == p -> acc { ok = false }
  JsRuntimeCall _ args -> foldl (scanCbExpr p) acc args
  JsArray elems -> foldl (\a el -> scanCbExpr p a (arrExpr el)) acc elems
  JsObject elems -> foldl (\a el -> scanCbExpr p a (objExpr el)) acc elems
  JsProp e _ -> scanCbExpr p acc e
  JsIndex a b -> scanCbExpr p (scanCbExpr p acc a) b
  JsCall fn args -> foldl (\a el -> scanCbExpr p a (arrExpr el)) (scanCbExpr p acc fn) args
  JsNew fn args -> foldl (\a el -> scanCbExpr p a (arrExpr el)) (scanCbExpr p acc fn) args
  JsArrow ps b -> if Array.elem p ps then acc else foldl (scanCbStmt p) acc b
  JsUnary _ e -> scanCbExpr p acc e
  JsBinary _ a b -> scanCbExpr p (scanCbExpr p acc a) b
  JsTernary c t f -> scanCbExpr p (scanCbExpr p (scanCbExpr p acc c) t) f
  JsAssign a b -> scanCbExpr p (scanCbExpr p acc a) b
  JsSeq es -> foldl (scanCbExpr p) acc es
  JsPure e -> scanCbExpr p acc e
  JsComment _ e -> scanCbExpr p acc e
  _ -> acc

arrExpr :: JsArrayElem -> JsExpr
arrExpr = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objExpr :: JsObjElem -> JsExpr
objExpr = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e

findEligibleFixedPoint :: Set JsIdent -> Array TopFn -> Map JsIdent FnInfo
findEligibleFixedPoint allNames topFns =
  let
    mkInfo tf = Tuple tf.fnId
      { unboxedId: pickUnboxedName allNames tf.fnId
      , arity: Array.length tf.params
      , cbParams: tf.candCbParams
      }
    converged = iteratePrune topFns (Map.fromFoldable (map mkInfo topFns))
  in
    if hasAnyEitherCtor topFns converged then converged else Map.empty

pickUnboxedName :: Set JsIdent -> JsIdent -> JsIdent
pickUnboxedName used fnId = go 0
  where
  base = identToString fnId <> "$r"
  go n =
    let
      cand = JsGenIdent (if n == 0 then base else base <> show n)
    in
      if Set.member cand used then go (n + 1) else cand

iteratePrune :: Array TopFn -> Map JsIdent FnInfo -> Map JsIdent FnInfo
iteratePrune topFns cur =
  let
    next = foldl step cur topFns
  in
    if next == cur then cur else iteratePrune topFns next
  where
  step acc tf = case Map.lookup tf.fnId acc of
    Nothing -> acc
    Just info ->
      let
        validCb = Set.filter (\idx -> cbParamConsistent acc tf idx) info.cbParams
        info' = info { cbParams = validCb }
        cbIds = Set.fromFoldable $
          Array.mapMaybe (\idx -> Array.index tf.params idx) (Set.toUnfoldable validCb)
      in
        if bodyAlwaysReturnsEither acc cbIds tf.retAccums tf.body then
          Map.insert tf.fnId info' acc
        else
          Map.delete tf.fnId acc

cbParamConsistent :: Map JsIdent FnInfo -> TopFn -> Int -> Boolean
cbParamConsistent eligible tf idx = case Array.index tf.params idx of
  Nothing -> false
  Just p -> checkCbBlock eligible p true tf.body

checkCbBlock :: Map JsIdent FnInfo -> JsIdent -> Boolean -> Array JsStmt -> Boolean
checkCbBlock eligible p inDirect stmts =
  canRewriteCbCallBlock p inDirect stmts && Array.all (checkCbStmt eligible p inDirect) stmts

checkCbStmt :: Map JsIdent FnInfo -> JsIdent -> Boolean -> JsStmt -> Boolean
checkCbStmt eligible p inDirect = case _ of
  JsConst bs -> case NonEmptyArray.toArray bs of
    [ Tuple _ (JsCall (JsVar (Qualified Nothing fnId)) [ JsArrayVal arg ]) ]
      | fnId == p -> countLocalRefsStmts p [ JsExprStmt arg ] == 0
    [ Tuple _ (JsCall (JsArrow [] innerBody) []) ] ->
      checkCbBlock eligible p false innerBody
    arr -> Array.all (\(Tuple _ e) -> checkCbExpr eligible p e) arr
  JsLet bs -> Array.all (\(Tuple _ mb) -> maybe true (checkCbExpr eligible p) mb)
    (NonEmptyArray.toArray bs)
  JsExprStmt e -> checkCbExpr eligible p e
  JsReturn (Just (JsCall (JsVar (Qualified Nothing fnId)) [ JsArrayVal arg ]))
    | fnId == p && inDirect -> countLocalRefsStmts p [ JsExprStmt arg ] == 0
  JsReturn mb -> maybe true (checkCbExpr eligible p) mb
  JsIf c t f ->
    checkCbExpr eligible p c && checkCbBlock eligible p inDirect t
      && checkCbBlock eligible p inDirect f
  JsWhile c b -> checkCbExpr eligible p c && checkCbBlock eligible p inDirect b
  JsFor r -> checkCbExpr eligible p r.initExpr
    && maybe true (\(Tuple _ e) -> checkCbExpr eligible p e) r.endIdent
    && checkCbExpr eligible p r.cond
    && checkCbExpr eligible p r.step
    && checkCbBlock eligible p inDirect r.body
  JsForIn r ->
    checkCbExpr eligible p r.objExpr && (r.keyIdent == p || checkCbBlock eligible p inDirect r.body)
  _ -> true

checkCbExpr :: Map JsIdent FnInfo -> JsIdent -> JsExpr -> Boolean
checkCbExpr eligible p = case _ of
  JsCall (JsVar (Qualified Nothing calleeId)) args
    | Just ci <- Map.lookup calleeId eligible
    , Array.length args == ci.arity ->
        Array.all identity $ Array.mapWithIndex
          ( \aIdx el -> case el of
              JsArrayVal (JsVar (Qualified Nothing id)) | id == p -> Set.member aIdx ci.cbParams
              JsArrayVal e -> checkCbExpr eligible p e
              JsArraySpread e -> checkCbExpr eligible p e
          )
          args
  JsVar (Qualified Nothing id) | id == p -> false
  JsRuntimeCall _ args -> Array.all (checkCbExpr eligible p) args
  JsArray elems -> Array.all (\el -> checkCbExpr eligible p (arrExpr el)) elems
  JsObject elems -> Array.all (\el -> checkCbExpr eligible p (objExpr el)) elems
  JsProp e _ -> checkCbExpr eligible p e
  JsIndex a b -> checkCbExpr eligible p a && checkCbExpr eligible p b
  JsCall fn args ->
    checkCbExpr eligible p fn && Array.all (\el -> checkCbExpr eligible p (arrExpr el)) args
  JsNew fn args ->
    checkCbExpr eligible p fn && Array.all (\el -> checkCbExpr eligible p (arrExpr el)) args
  JsArrow ps b -> Array.elem p ps || countLocalRefsStmts p b == 0
  JsUnary _ e -> checkCbExpr eligible p e
  JsBinary _ a b -> checkCbExpr eligible p a && checkCbExpr eligible p b
  JsTernary c t f -> checkCbExpr eligible p c && checkCbExpr eligible p t && checkCbExpr eligible p
    f
  JsAssign a b -> checkCbExpr eligible p a && checkCbExpr eligible p b
  JsSeq es -> Array.all (checkCbExpr eligible p) es
  JsPure e -> checkCbExpr eligible p e
  JsComment _ e -> checkCbExpr eligible p e
  _ -> true

bodyAlwaysReturnsEither
  :: Map JsIdent FnInfo -> Set JsIdent -> Set JsIdent -> Array JsStmt -> Boolean
bodyAlwaysReturnsEither eligible cbIds retAccums body =
  let
    res = checkRetStmts eligible cbIds retAccums Map.empty body { rets: 0, ok: true }
  in
    res.ok && res.rets > 0

checkRetStmts
  :: Map JsIdent FnInfo
  -> Set JsIdent
  -> Set JsIdent
  -> Map JsIdent EitherTag
  -> Array JsStmt
  -> { rets :: Int, ok :: Boolean }
  -> { rets :: Int, ok :: Boolean }
checkRetStmts eligible cbIds retAccums known xs acc = case xs of
  [ JsConst bs, JsReturn (Just (JsVar (Qualified Nothing retId))) ]
    | [ Tuple id rhs ] <- NonEmptyArray.toArray bs
    , id == retId
    , isEitherRetExpr eligible cbIds retAccums known rhs ->
        acc { rets = acc.rets + 1 }
  _ -> foldl (checkRetStmt eligible cbIds retAccums known) acc xs

checkRetStmt
  :: Map JsIdent FnInfo
  -> Set JsIdent
  -> Set JsIdent
  -> Map JsIdent EitherTag
  -> { rets :: Int, ok :: Boolean }
  -> JsStmt
  -> { rets :: Int, ok :: Boolean }
checkRetStmt eligible cbIds retAccums known acc stmt
  | not acc.ok = acc
  | otherwise = case stmt of
      JsReturn Nothing -> acc { ok = false }
      JsReturn (Just e) ->
        if isEitherRetExpr eligible cbIds retAccums known e then acc { rets = acc.rets + 1 }
        else acc { ok = false }
      JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs)
        | Set.member id retAccums ->
            if isEitherRetExpr eligible cbIds retAccums known rhs then acc else acc { ok = false }
      JsIf c t f ->
        let
          kt = case matchAnyTagCheck c of
            Just (Tuple v tag) -> Map.insert v tag known
            Nothing -> known
        in
          checkRetStmts eligible cbIds retAccums known f
            (checkRetStmts eligible cbIds retAccums kt t acc)
      JsWhile _ b -> checkRetStmts eligible cbIds retAccums known b acc
      JsFor r -> checkRetStmts eligible cbIds retAccums known r.body acc
      JsForIn r -> checkRetStmts eligible cbIds retAccums known r.body acc
      _ -> acc

isEitherRetExpr
  :: Map JsIdent FnInfo -> Set JsIdent -> Set JsIdent -> Map JsIdent EitherTag -> JsExpr -> Boolean
isEitherRetExpr eligible cbIds retAccums known expr = case matchEitherCtor expr of
  Just _ -> true
  Nothing -> case expr of
    JsTernary _ t f ->
      isEitherRetExpr eligible cbIds retAccums known t
        && isEitherRetExpr eligible cbIds retAccums known f
    JsVar (Qualified Nothing id) ->
      Set.member id retAccums || Map.member id known
    JsCall (JsVar (Qualified Nothing fnId)) args ->
      (Set.member fnId cbIds && Array.length args == 1)
        || case Map.lookup fnId eligible of
          Just info -> Array.length args == info.arity
          Nothing -> false
    JsCall (JsArrow [] innerBody) [] ->
      let
        r = checkRetStmts eligible cbIds retAccums known innerBody { rets: 0, ok: true }
      in
        r.ok && r.rets > 0
    _ -> false

hasAnyEitherCtor :: Array TopFn -> Map JsIdent FnInfo -> Boolean
hasAnyEitherCtor topFns eligible =
  Array.any (\tf -> Map.member tf.fnId eligible && stmtsHaveEitherCtor tf.body) topFns
  where
  stmtsHaveEitherCtor = Array.any \s -> case s of
    JsReturn (Just e) -> exprHasCtor e
    JsExprStmt (JsAssign _ e) -> exprHasCtor e
    JsIf _ t f -> stmtsHaveEitherCtor t || stmtsHaveEitherCtor f
    JsWhile _ b -> stmtsHaveEitherCtor b
    JsFor r -> stmtsHaveEitherCtor r.body
    JsForIn r -> stmtsHaveEitherCtor r.body
    _ -> false

  exprHasCtor e = case matchEitherCtor e of
    Just _ -> true
    Nothing -> case e of
      JsTernary _ t f -> exprHasCtor t || exprHasCtor f
      JsCall (JsArrow [] b) [] -> stmtsHaveEitherCtor b
      _ -> false
