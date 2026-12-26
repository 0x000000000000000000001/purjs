-- | Fixed-point `Either` return-convention eligibility analysis and callback
-- | consistency checks for `Purjs.JsPass.EitherUnbox`.
module Purjs.JsPass.EitherUnbox.Analyze
  ( TopFn
  , assignUnboxedNames
  , collectTopFns
  , findEligibleFixedPoint
  , moduleHasEitherCtor
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.FunctorWithIndex (mapWithIndex)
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
import Purjs.JsPass.EitherUnbox.ReturnCheck (bodyAlwaysReturnsEither, hasAnyEitherCtor)
import Purjs.JsPass.EitherUnbox.Uses
  ( CurriedInfo
  , FnInfo
  , canRewriteCbCallBlock
  , collectRetAccumVars
  , isRewritableDispatch
  , matchDirectOrCurriedCall
  , matchEitherCtor
  , peelCurriedApp
  , peelCurriedCall
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type TopFn =
  { fnId :: JsIdent
  , params :: Array JsIdent
  , body :: Array JsStmt
  , retAccums :: Set JsIdent
  , candCbParams :: Map Int Int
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

findCandidateCbParams :: Array JsIdent -> Array JsStmt -> Map Int Int
findCandidateCbParams params body =
  Map.fromFoldable
    $ Array.mapMaybe identity
    $ Array.mapWithIndex
        (\idx p -> map (Tuple idx) (inferCbParamArity p body))
        params

type CbScan = { calls :: Int, passed :: Set Int, ok :: Boolean }

inferCbParamArity :: JsIdent -> Array JsStmt -> Maybe Int
inferCbParamArity p body =
  let
    st = foldl (scanCbStmt p) { calls: 0, passed: Set.empty, ok: true } body
  in
    if not st.ok then Nothing
    else if st.calls > 0 then
      if Set.isEmpty st.passed || st.passed == Set.singleton 0 then Just 1 else Nothing
    else case Set.toUnfoldable st.passed of
      [ m ] -> Just (m + 1)
      _ -> Nothing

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
  JsCall fn args | isLocalCallChain fn ->
    foldl
      ( \a el -> case el of
          JsArrayVal (JsVar (Qualified Nothing id)) | id == p ->
            a { passed = Set.insert 0 a.passed }
          JsArrayVal e
            | Just app <- peelCurriedApp e
            , app.headId == p
            , countLocalRefsStmts p (map JsExprStmt app.args) == 0 ->
                a { passed = Set.insert (Array.length app.args) a.passed }
          _ -> scanCbExpr p a (arrExpr el)
      )
      (scanCbExpr p acc fn)
      args
  JsVar (Qualified Nothing id) | id == p -> acc { ok = false }
  JsRuntimeCall _ args -> foldl (scanCbExpr p) acc args
  JsIntrinsic _ args -> foldl (scanCbExpr p) acc args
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

isLocalCallChain :: JsExpr -> Boolean
isLocalCallChain = case _ of
  JsVar (Qualified Nothing _) -> true
  JsCall fn _ -> isLocalCallChain fn
  _ -> false

arrExpr :: JsArrayElem -> JsExpr
arrExpr = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objExpr :: JsObjElem -> JsExpr
objExpr = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e

-- | Fast linear short-circuiting check: `EitherUnbox` can only succeed when
-- | the module constructs at least one `Left`/`Right` object literal.
moduleHasEitherCtor :: Array JsStmt -> Boolean
moduleHasEitherCtor = Array.any checkStmt
  where
  checkStmt = case _ of
    JsConst bs -> Array.any (\(Tuple _ e) -> checkExpr e) (NonEmptyArray.toArray bs)
    JsLet bs -> Array.any (\(Tuple _ mb) -> maybe false checkExpr mb) (NonEmptyArray.toArray bs)
    JsExprStmt e -> checkExpr e
    JsReturn mb -> maybe false checkExpr mb
    JsIf c t f -> checkExpr c || Array.any checkStmt t || Array.any checkStmt f
    JsWhile c b -> checkExpr c || Array.any checkStmt b
    JsFor r ->
      checkExpr r.initExpr || maybe false (\(Tuple _ e) -> checkExpr e) r.endIdent
        || checkExpr r.cond
        || checkExpr r.step
        || Array.any checkStmt r.body
    JsForIn r -> checkExpr r.objExpr || Array.any checkStmt r.body
    _ -> false

  checkExpr e = case matchEitherCtor e of
    Just _ -> true
    Nothing -> case e of
      JsArrow _ b -> Array.any checkStmt b
      JsArray elems -> Array.any (checkExpr <<< arrExpr) elems
      JsObject elems -> Array.any (checkExpr <<< objExpr) elems
      JsProp x _ -> checkExpr x
      JsIndex a b -> checkExpr a || checkExpr b
      JsCall fn args -> checkExpr fn || Array.any (checkExpr <<< arrExpr) args
      JsNew fn args -> checkExpr fn || Array.any (checkExpr <<< arrExpr) args
      JsUnary _ x -> checkExpr x
      JsBinary _ a b -> checkExpr a || checkExpr b
      JsTernary c t f -> checkExpr c || checkExpr t || checkExpr f
      JsAssign a b -> checkExpr a || checkExpr b
      JsSeq es -> Array.any checkExpr es
      JsPure x -> checkExpr x
      JsComment _ x -> checkExpr x
      JsRuntimeCall _ args -> Array.any checkExpr args
      JsIntrinsic _ args -> Array.any checkExpr args
      _ -> false

findEligibleFixedPoint
  :: Map JsIdent CurriedInfo -> Array TopFn -> Map JsIdent FnInfo
findEligibleFixedPoint curried topFns =
  let
    mkInfo tf = Tuple tf.fnId
      { unboxedId: JsGenIdent ""
      , arity: Array.length tf.params
      , cbParams: tf.candCbParams
      }
    converged = iteratePrune curried topFns (Map.fromFoldable (map mkInfo topFns))
  in
    if hasAnyEitherCtor topFns converged then converged else Map.empty

assignUnboxedNames :: Set JsIdent -> Map JsIdent FnInfo -> Map JsIdent FnInfo
assignUnboxedNames allNames =
  mapWithIndex (\fnId info -> info { unboxedId = pickUnboxedName allNames fnId })

pickUnboxedName :: Set JsIdent -> JsIdent -> JsIdent
pickUnboxedName used fnId = go 0
  where
  base = identToString fnId <> "$r"
  go n =
    let
      cand = JsGenIdent (if n == 0 then base else base <> show n)
    in
      if Set.member cand used then go (n + 1) else cand

iteratePrune
  :: Map JsIdent CurriedInfo -> Array TopFn -> Map JsIdent FnInfo -> Map JsIdent FnInfo
iteratePrune curried topFns cur =
  let
    next = foldl step cur topFns
  in
    if next == cur then cur else iteratePrune curried topFns next
  where
  step acc tf = case Map.lookup tf.fnId acc of
    Nothing -> acc
    Just info ->
      let
        validCb = Map.filterWithKey (\idx ar -> cbParamConsistent acc curried tf idx ar)
          info.cbParams
        info' = info { cbParams = validCb }
        cbIds = Set.fromFoldable $
          Array.mapMaybe
            (\(Tuple idx ar) -> if ar == 1 then Array.index tf.params idx else Nothing)
            (Map.toUnfoldable validCb)
      in
        if bodyAlwaysReturnsEither acc curried cbIds tf.retAccums tf.body then
          Map.insert tf.fnId info' acc
        else
          Map.delete tf.fnId acc

cbParamConsistent
  :: Map JsIdent FnInfo -> Map JsIdent CurriedInfo -> TopFn -> Int -> Int -> Boolean
cbParamConsistent eligible curried tf idx k = case Array.index tf.params idx of
  Nothing -> false
  Just p -> checkCbBlock eligible curried p k true tf.body

checkCbBlock
  :: Map JsIdent FnInfo
  -> Map JsIdent CurriedInfo
  -> JsIdent
  -> Int
  -> Boolean
  -> Array JsStmt
  -> Boolean
checkCbBlock eligible curried p k inDirect stmts =
  (k > 1 || canRewriteCbCallBlock p inDirect stmts)
    && Array.all identity (Array.mapWithIndex checkAt stmts)
  where
  cbSet = if k == 1 then Set.singleton p else Set.empty

  checkAt ix = case _ of
    JsConst bs
      | [ Tuple xId (JsCall (JsArrow [] innerBody) []) ] <- NonEmptyArray.toArray bs ->
          let
            innerDirect = isRewritableDispatch inDirect xId stmts ix
              && bodyAlwaysReturnsEither eligible curried cbSet (collectRetAccumVars innerBody)
                innerBody
          in
            checkCbBlock eligible curried p k innerDirect innerBody
    stmt -> checkCbStmt eligible curried p k inDirect stmt

checkCbStmt
  :: Map JsIdent FnInfo
  -> Map JsIdent CurriedInfo
  -> JsIdent
  -> Int
  -> Boolean
  -> JsStmt
  -> Boolean
checkCbStmt eligible curried p k inDirect = case _ of
  JsConst bs -> case NonEmptyArray.toArray bs of
    [ Tuple _ (JsCall (JsVar (Qualified Nothing fnId)) [ JsArrayVal arg ]) ]
      | k == 1 && fnId == p -> countLocalRefsStmts p [ JsExprStmt arg ] == 0
    arr -> Array.all (\(Tuple _ e) -> checkCbExpr eligible curried p k e) arr
  JsLet bs -> Array.all (\(Tuple _ mb) -> maybe true (checkCbExpr eligible curried p k) mb)
    (NonEmptyArray.toArray bs)
  JsExprStmt e -> checkCbExpr eligible curried p k e
  JsReturn (Just (JsCall (JsVar (Qualified Nothing fnId)) [ JsArrayVal arg ]))
    | k == 1 && fnId == p && inDirect -> countLocalRefsStmts p [ JsExprStmt arg ] == 0
  JsReturn mb -> maybe true (checkCbExpr eligible curried p k) mb
  JsIf c t f ->
    checkCbExpr eligible curried p k c && checkCbBlock eligible curried p k inDirect t
      && checkCbBlock eligible curried p k inDirect f
  JsWhile c b -> checkCbExpr eligible curried p k c && checkCbBlock eligible curried p k inDirect b
  JsFor r -> checkCbExpr eligible curried p k r.initExpr
    && maybe true (\(Tuple _ e) -> checkCbExpr eligible curried p k e) r.endIdent
    && checkCbExpr eligible curried p k r.cond
    && checkCbExpr eligible curried p k r.step
    && checkCbBlock eligible curried p k inDirect r.body
  JsForIn r ->
    checkCbExpr eligible curried p k r.objExpr
      && (r.keyIdent == p || checkCbBlock eligible curried p k inDirect r.body)
  _ -> true

checkCbExpr :: Map JsIdent FnInfo -> Map JsIdent CurriedInfo -> JsIdent -> Int -> JsExpr -> Boolean
checkCbExpr eligible curried p k expr = case matchDirectOrCurriedCall eligible curried expr of
  Just { info, args } ->
    Array.all identity $ Array.mapWithIndex
      ( \aIdx arg -> case Map.lookup aIdx info.cbParams of
          Just expAr -> checkCbArg eligible curried p k expAr arg
          Nothing -> checkCbExpr eligible curried p k arg
      )
      args
  Nothing -> case expr of
    JsVar (Qualified Nothing id) | id == p -> false
    JsRuntimeCall _ args -> Array.all (checkCbExpr eligible curried p k) args
    JsIntrinsic _ args -> Array.all (checkCbExpr eligible curried p k) args
    JsArray elems -> Array.all (\el -> checkCbExpr eligible curried p k (arrExpr el)) elems
    JsObject elems -> Array.all (\el -> checkCbExpr eligible curried p k (objExpr el)) elems
    JsProp e _ -> checkCbExpr eligible curried p k e
    JsIndex a b -> checkCbExpr eligible curried p k a && checkCbExpr eligible curried p k b
    JsCall fn args ->
      checkCbExpr eligible curried p k fn
        && Array.all (\el -> checkCbExpr eligible curried p k (arrExpr el)) args
    JsNew fn args ->
      checkCbExpr eligible curried p k fn
        && Array.all (\el -> checkCbExpr eligible curried p k (arrExpr el)) args
    JsArrow ps b -> Array.elem p ps || countLocalRefsStmts p b == 0
    JsUnary _ e -> checkCbExpr eligible curried p k e
    JsBinary _ a b -> checkCbExpr eligible curried p k a && checkCbExpr eligible curried p k b
    JsTernary c t f -> checkCbExpr eligible curried p k c && checkCbExpr eligible curried p k t
      && checkCbExpr eligible curried p k f
    JsAssign a b -> checkCbExpr eligible curried p k a && checkCbExpr eligible curried p k b
    JsSeq es -> Array.all (checkCbExpr eligible curried p k) es
    JsPure e -> checkCbExpr eligible curried p k e
    JsComment _ e -> checkCbExpr eligible curried p k e
    _ -> true

checkCbArg
  :: Map JsIdent FnInfo -> Map JsIdent CurriedInfo -> JsIdent -> Int -> Int -> JsExpr -> Boolean
checkCbArg eligible curried p k expAr arg = case arg of
  JsVar (Qualified Nothing id) | id == p -> k == expAr
  JsArrow [ param ] body
    | expAr == 1 ->
        param == p
          ||
            ( bodyAlwaysReturnsEither eligible curried
                (if k == 1 then Set.singleton p else Set.empty)
                (collectRetAccumVars body)
                body
                && checkCbBlock eligible curried p k true body
            )
  _ -> case peelCurriedApp arg of
    Just app | app.headId == p ->
      k - Array.length app.args == expAr && Array.all (checkCbExpr eligible curried p k) app.args
    _ -> case peelCurriedCall curried arg of
      Just part
        | part.arity - Array.length part.args == expAr
        , Just ti <- Map.lookup part.targetId eligible ->
            Array.all identity $ Array.mapWithIndex
              ( \idx e -> case Map.lookup idx ti.cbParams of
                  Just subAr -> checkCbArg eligible curried p k subAr e
                  Nothing -> checkCbExpr eligible curried p k e
              )
              part.args
      _ -> checkCbExpr eligible curried p k arg
