-- | General constructor-case deforestation for ternary ADT allocations:
-- | Eliminates short-lived sum-type wrappers (e.g. `Maybe`, `Either`, `Step`)
-- | constructed by a ternary and immediately matched on `.tag`:
-- |   const $0 = cond ? $Maybe(1, val) : Data_Maybe.Nothing;
-- |   if ($0.tag === 0) { ... }
-- |   if ($0.tag === 1) { ... $0._1 ... }
-- |   $runtime.fail();
-- | becomes:
-- |   if (cond) { ... val ... } else { ... }
module Purjs.JsPass.MaybeDeforest
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , endsWithControlTransfer
  , isSimpleAtom
  , mapBlocksBottomUp
  )
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

run :: Array JsStmt -> Array JsStmt
run = mapBlocksBottomUp false rewriteBlock

type CtorApp =
  { tag :: Int
  , fields :: Array JsExpr
  }

rewriteBlock :: Array JsStmt -> Array JsStmt
rewriteBlock stmts = go 0 []
  where
  len = Array.length stmts

  go ix acc
    | ix >= len = acc
    | otherwise = case tryRewriteAt ix of
        Just { nextIx, emitted } -> go nextIx (acc <> emitted)
        Nothing -> case Array.index stmts ix of
          Just s -> go (ix + 1) (Array.snoc acc s)
          Nothing -> acc

  tryRewriteAt ix = case tryRewriteTwoIfs ix of
    Just r -> Just r
    Nothing -> case tryRewriteSingleIf ix of
      Just r -> Just r
      Nothing -> tryRewriteCompoundAndIf ix

  tryRewriteCompoundAndIf ix = do
    stmt0 <- Array.index stmts ix
    Tuple tmpId (Tuple cond (Tuple ctorT ctorF)) <- matchTernaryCtorBind stmt0
    if ctorT.tag == ctorF.tag then Nothing
    else case Array.index stmts (ix + 1) of
      Just (JsIf (JsBinary JsAnd guard1 guard2) body1 []) -> do
        tag1 <- matchGuardTag tmpId guard1
        let restStmts = Array.drop (ix + 2) stmts
        if countLocalRefsStmts tmpId restStmts > 0 then Nothing
        else do
          Tuple ifCond ifCtor <-
            if tag1 == ctorT.tag then Just (Tuple cond ctorT)
            else if tag1 == ctorF.tag then Just (Tuple (negateCond cond) ctorF)
            else Nothing
          let guard2Stmt = [ JsExprStmt guard2 ]
          if not (onlyFieldReads tmpId guard2Stmt && onlyFieldReads tmpId body1) then Nothing
          else do
            let
              -- Bind multi-use / non-atom fields safely inside the outer `if (ifCond)`.
              combinedBody = [ JsIf guard2 body1 [] ]
              rewritten = replaceFieldReads true tmpId ifCtor.fields combinedBody
            Just { nextIx: ix + 2, emitted: [ JsIf ifCond rewritten [] ] }
      _ -> Nothing

  matchGuardTag target = case _ of
    JsBinary JsEq (JsProp (JsVar (Qualified Nothing id)) "tag") tagExpr | id == target ->
      extractIntTag tagExpr
    JsBinary JsEq (JsVar (Qualified Nothing id))
      (JsVar (Qualified (Just (ModuleName "Data.Maybe")) nid))
      | id == target && nid == JsUserIdent (Ident "Nothing") -> Just 0
    JsBinary JsNotEq (JsVar (Qualified Nothing id))
      (JsVar (Qualified (Just (ModuleName "Data.Maybe")) nid))
      | id == target && nid == JsUserIdent (Ident "Nothing") -> Just 1
    _ -> Nothing

  tryRewriteTwoIfs ix = do
    stmt0 <- Array.index stmts ix
    Tuple tmpId (Tuple cond (Tuple ctorT ctorF)) <- matchTernaryCtorBind stmt0
    if ctorT.tag == ctorF.tag then Nothing
    else do
      stmt1 <- Array.index stmts (ix + 1)
      Tuple tag1 body1 <- matchTagIf tmpId stmt1
      stmt2 <- Array.index stmts (ix + 2)
      Tuple tag2 body2 <- matchTagIf tmpId stmt2
      let
        restStart = ix + 3
        hasTrailingFail = case Array.index stmts restStart of
          Just (JsExprStmt (JsRuntimeCall "fail" [])) -> true
          _ -> false
        afterIdx = if hasTrailingFail then restStart + 1 else restStart
        restStmts = Array.drop afterIdx stmts
      if countLocalRefsStmts tmpId restStmts > 0 then Nothing
      else if
        not (endsWithControlTransfer body1 && endsWithControlTransfer body2) && hasTrailingFail then
        Nothing
      else do
        Tuple bodyT bodyF <-
          if tag1 == ctorT.tag && tag2 == ctorF.tag then Just (Tuple body1 body2)
          else if tag1 == ctorF.tag && tag2 == ctorT.tag then Just (Tuple body2 body1)
          else Nothing
        if not (onlyFieldReads tmpId bodyT && onlyFieldReads tmpId bodyF) then Nothing
        else Just
          { nextIx: afterIdx
          , emitted:
              [ JsIf cond (replaceFieldReads false tmpId ctorT.fields bodyT)
                  (replaceFieldReads false tmpId ctorF.fields bodyF)
              ]
          }

  tryRewriteSingleIf ix = do
    stmt0 <- Array.index stmts ix
    Tuple tmpId (Tuple cond (Tuple ctorT ctorF)) <- matchTernaryCtorBind stmt0
    if ctorT.tag == ctorF.tag then Nothing
    else do
      stmt1 <- Array.index stmts (ix + 1)
      Tuple tag1 body1 <- matchTagIf tmpId stmt1
      if not (endsWithControlTransfer body1) then Nothing
      else do
        let restStmts = Array.drop (ix + 2) stmts
        Tuple ifCond (Tuple ifCtor fallCtor) <-
          if tag1 == ctorT.tag then Just (Tuple cond (Tuple ctorT ctorF))
          else if tag1 == ctorF.tag then Just (Tuple (negateCond cond) (Tuple ctorF ctorT))
          else Nothing
        if not (onlyFieldReads tmpId body1 && onlyFieldReads tmpId restStmts) then Nothing
        else do
          let
            hoistAllFall = case restStmts of
              [ JsReturn _ ] -> false
              _ -> true
            body1' = replaceFieldReads false tmpId ifCtor.fields body1
            rest' = replaceFieldReads hoistAllFall tmpId fallCtor.fields restStmts
          Just { nextIx: len, emitted: [ JsIf ifCond body1' [] ] <> rewriteBlock rest' }

negateCond :: JsExpr -> JsExpr
negateCond = case _ of
  JsUnary JsNot e -> e
  JsBinary JsEq a b -> JsBinary JsNotEq a b
  JsBinary JsNotEq a b -> JsBinary JsEq a b
  other -> JsUnary JsNot other

matchTernaryCtorBind :: JsStmt -> Maybe (Tuple JsIdent (Tuple JsExpr (Tuple CtorApp CtorApp)))
matchTernaryCtorBind = case _ of
  JsConst bs | [ Tuple id (JsTernary cond t f) ] <- NonEmptyArray.toArray bs -> do
    ct <- extractCtorApp t
    cf <- extractCtorApp f
    Just (Tuple id (Tuple cond (Tuple ct cf)))
  _ -> Nothing

extractCtorApp :: JsExpr -> Maybe CtorApp
extractCtorApp = case _ of
  JsCall _ args | Just { head: JsArrayVal tagExpr, tail } <- Array.uncons args -> do
    tag <- extractIntTag tagExpr
    fields <- traverseArrayVals tail
    Just { tag, fields }
  JsObject elems | Just { tag, fields } <- extractObjectCtor elems ->
    Just { tag, fields }
  JsVar (Qualified (Just (ModuleName "Data.Maybe")) id)
    | id == JsUserIdent (Ident "Nothing") ->
        Just { tag: 0, fields: [] }
  _ -> Nothing

extractObjectCtor :: Array JsObjElem -> Maybe CtorApp
extractObjectCtor elems = case Array.uncons elems of
  Just { head: JsObjProp "tag" tagExpr, tail } -> do
    tag <- extractIntTag tagExpr
    fields <- traverseObjFields 1 tail
    Just { tag, fields }
  Just { head: JsObjProp "_1" _, tail: _ } -> do
    fields <- traverseObjFields 1 elems
    Just { tag: 1, fields }
  _ -> Nothing

traverseObjFields :: Int -> Array JsObjElem -> Maybe (Array JsExpr)
traverseObjFields start elems = go start elems []
  where
  go idx rem acc = case Array.uncons rem of
    Nothing -> Just acc
    Just { head: JsObjProp k v, tail }
      | k == ("_" <> show idx) -> go (idx + 1) tail (Array.snoc acc v)
    _ -> Nothing

traverseArrayVals :: Array JsArrayElem -> Maybe (Array JsExpr)
traverseArrayVals elems =
  let
    vals = Array.mapMaybe
      ( case _ of
          JsArrayVal e -> Just e
          JsArraySpread _ -> Nothing
      )
      elems
  in
    if Array.length vals == Array.length elems then Just vals else Nothing

extractIntTag :: JsExpr -> Maybe Int
extractIntTag = case _ of
  JsInt n -> Just n
  JsComment _ (JsInt n) -> Just n
  _ -> Nothing

matchTagIf :: JsIdent -> JsStmt -> Maybe (Tuple Int (Array JsStmt))
matchTagIf target = case _ of
  JsIf (JsBinary JsEq (JsProp (JsVar (Qualified Nothing id)) "tag") tagExpr) body []
    | id == target -> do
        tag <- extractIntTag tagExpr
        Just (Tuple tag body)
  JsIf
    ( JsBinary JsEq (JsVar (Qualified Nothing id))
        (JsVar (Qualified (Just (ModuleName "Data.Maybe")) nid))
    )
    body
    []
    | id == target && nid == JsUserIdent (Ident "Nothing") ->
        Just (Tuple 0 body)
  JsIf
    ( JsBinary JsNotEq (JsVar (Qualified Nothing id))
        (JsVar (Qualified (Just (ModuleName "Data.Maybe")) nid))
    )
    body
    []
    | id == target && nid == JsUserIdent (Ident "Nothing") ->
        Just (Tuple 1 body)
  _ -> Nothing

-- | Verify every occurrence of `target` in `stmts` is strictly a `_k` field access.
onlyFieldReads :: JsIdent -> Array JsStmt -> Boolean
onlyFieldReads target = all checkStmt
  where
  checkStmt = case _ of
    JsConst bs -> all (\(Tuple _ e) -> checkExpr e) bs
    JsLet bs -> all (\(Tuple _ mb) -> maybe true checkExpr mb) bs
    JsExprStmt e -> checkExpr e
    JsReturn Nothing -> true
    JsReturn (Just e) -> checkExpr e
    JsIf c t f -> checkExpr c && all checkStmt t && all checkStmt f
    JsWhile c b -> checkExpr c && all checkStmt b
    JsFor r ->
      checkExpr r.initExpr
        && maybe true (\(Tuple _ e) -> checkExpr e) r.endIdent
        && checkExpr r.cond
        && checkExpr r.step
        && all checkStmt r.body
    JsForIn r ->
      checkExpr r.objExpr && (r.keyIdent == target || all checkStmt r.body)
    JsContinue -> true
    JsBreak -> true

  checkExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) prop | id == target ->
      parseFieldIndex prop /= Nothing
    JsVar (Qualified Nothing id) | id == target -> false
    JsRuntimeCall _ args -> all checkExpr args
    JsArray elems -> all checkArr elems
    JsObject elems -> all checkObj elems
    JsProp e _ -> checkExpr e
    JsIndex a b -> checkExpr a && checkExpr b
    JsCall fn args -> checkExpr fn && all checkArr args
    JsNew fn args -> checkExpr fn && all checkArr args
    JsArrow params body -> Array.elem target params || all checkStmt body
    JsUnary _ e -> checkExpr e
    JsBinary _ a b -> checkExpr a && checkExpr b
    JsTernary c t f -> checkExpr c && checkExpr t && checkExpr f
    JsAssign a b -> checkExpr a && checkExpr b
    JsSeq es -> all checkExpr es
    JsPure e -> checkExpr e
    JsComment _ e -> checkExpr e
    _ -> true

  checkArr = case _ of
    JsArrayVal e -> checkExpr e
    JsArraySpread e -> checkExpr e

  checkObj = case _ of
    JsObjProp _ e -> checkExpr e
    JsObjSpread e -> checkExpr e

parseFieldIndex :: String -> Maybe Int
parseFieldIndex = case _ of
  "_1" -> Just 0
  "_2" -> Just 1
  "_3" -> Just 2
  "_4" -> Just 3
  "_5" -> Just 4
  "_6" -> Just 5
  "_7" -> Just 6
  "_8" -> Just 7
  _ -> Nothing

replaceFieldReads :: Boolean -> JsIdent -> Array JsExpr -> Array JsStmt -> Array JsStmt
replaceFieldReads hoistNonLit target fields body =
  let
    counts = countFieldReads target body
    isSafeInline e = case e of
      JsInt _ -> true
      JsNumber _ -> true
      JsString _ -> true
      JsBool _ -> true
      JsNull -> true
      JsUndefined -> true
      _ -> false
    prefixAndMap = foldl
      ( \acc ix -> case Array.index fields ix of
          Nothing -> acc
          Just fieldExpr ->
            let
              cnt = case Map.lookup ix counts of
                Just n -> n
                Nothing -> 0
            in
              if cnt == 0 then acc
              else if isSafeInline fieldExpr || (not hoistNonLit && (cnt == 1 || isSimpleAtom fieldExpr)) then
                acc { repl = Map.insert ix fieldExpr acc.repl }
              else
                let
                  tmp = JsGenIdent (identToString target <> "_f" <> show (ix + 1))
                in
                  { prefix: Array.snoc acc.prefix
                      (JsConst (NonEmptyArray.singleton (Tuple tmp fieldExpr)))
                  , repl: Map.insert ix (JsVar (Qualified Nothing tmp)) acc.repl
                  }
      )
      { prefix: [], repl: Map.empty :: Map Int JsExpr }
      (Array.range 0 (Array.length fields - 1))
  in
    prefixAndMap.prefix <> rewriteStmts target prefixAndMap.repl body

countFieldReads :: JsIdent -> Array JsStmt -> Map Int Int
countFieldReads target = foldl countStmt Map.empty
  where
  addIx ix m = Map.insertWith (+) ix 1 m
  merge m1 m2 = Map.unionWith (+) m1 m2

  countStmt acc = case _ of
    JsConst bs -> foldl (\m (Tuple _ e) -> merge m (countExpr e)) acc bs
    JsLet bs -> foldl (\m (Tuple _ mb) -> maybe m (\e -> merge m (countExpr e)) mb) acc bs
    JsExprStmt e -> merge acc (countExpr e)
    JsReturn Nothing -> acc
    JsReturn (Just e) -> merge acc (countExpr e)
    JsIf c t f -> merge acc
      (merge (countExpr c) (merge (countFieldReads target t) (countFieldReads target f)))
    JsWhile c b -> merge acc (merge (countExpr c) (countFieldReads target b))
    JsFor r ->
      merge acc
        $ merge (countExpr r.initExpr)
        $ merge (maybe Map.empty (\(Tuple _ e) -> countExpr e) r.endIdent)
        $
          merge (countExpr r.cond) (merge (countExpr r.step) (countFieldReads target r.body))
    JsForIn r ->
      merge acc $
        merge (countExpr r.objExpr)
          (if r.keyIdent == target then Map.empty else countFieldReads target r.body)
    JsContinue -> acc
    JsBreak -> acc

  countExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) prop
      | id == target
      , Just ix <- parseFieldIndex prop ->
          addIx ix Map.empty
    JsRuntimeCall _ args -> foldl (\m e -> merge m (countExpr e)) Map.empty args
    JsArray elems -> foldl (\m el -> merge m (countArr el)) Map.empty elems
    JsObject elems -> foldl (\m el -> merge m (countObj el)) Map.empty elems
    JsProp e _ -> countExpr e
    JsIndex a b -> merge (countExpr a) (countExpr b)
    JsCall fn args -> foldl (\m el -> merge m (countArr el)) (countExpr fn) args
    JsNew fn args -> foldl (\m el -> merge m (countArr el)) (countExpr fn) args
    JsArrow params body ->
      if Array.elem target params then Map.empty else countFieldReads target body
    JsUnary _ e -> countExpr e
    JsBinary _ a b -> merge (countExpr a) (countExpr b)
    JsTernary c t f -> merge (countExpr c) (merge (countExpr t) (countExpr f))
    JsAssign a b -> merge (countExpr a) (countExpr b)
    JsSeq es -> foldl (\m e -> merge m (countExpr e)) Map.empty es
    JsPure e -> countExpr e
    JsComment _ e -> countExpr e
    _ -> Map.empty

  countArr = case _ of
    JsArrayVal e -> countExpr e
    JsArraySpread e -> countExpr e

  countObj = case _ of
    JsObjProp _ e -> countExpr e
    JsObjSpread e -> countExpr e

rewriteStmts :: JsIdent -> Map Int JsExpr -> Array JsStmt -> Array JsStmt
rewriteStmts target repl = map rwStmt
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
    JsContinue -> JsContinue
    JsBreak -> JsBreak

  rwExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) prop
      | id == target
      , Just ix <- parseFieldIndex prop
      , Just e <- Map.lookup ix repl ->
          e
    JsRuntimeCall h args -> JsRuntimeCall h (map rwExpr args)
    JsArray elems -> JsArray (map rwArr elems)
    JsObject elems -> JsObject (map rwObj elems)
    JsProp e p -> JsProp (rwExpr e) p
    JsIndex a b -> JsIndex (rwExpr a) (rwExpr b)
    JsCall fn args -> JsCall (rwExpr fn) (map rwArr args)
    JsNew fn args -> JsNew (rwExpr fn) (map rwArr args)
    JsArrow params body ->
      if Array.elem target params then JsArrow params body
      else JsArrow params (map rwStmt body)
    JsUnary op e -> JsUnary op (rwExpr e)
    JsBinary op a b -> JsBinary op (rwExpr a) (rwExpr b)
    JsTernary c t f -> JsTernary (rwExpr c) (rwExpr t) (rwExpr f)
    JsAssign a b -> JsAssign (rwExpr a) (rwExpr b)
    JsSeq es -> JsSeq (map rwExpr es)
    JsPure e -> JsPure (rwExpr e)
    JsComment l e -> JsComment l (rwExpr e)
    other -> other

  rwArr = case _ of
    JsArrayVal e -> JsArrayVal (rwExpr e)
    JsArraySpread e -> JsArraySpread (rwExpr e)

  rwObj = case _ of
    JsObjProp k e -> JsObjProp k (rwExpr e)
    JsObjSpread e -> JsObjSpread (rwExpr e)
