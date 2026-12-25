-- | Field-read validation, counting, and substitution helpers for
-- | `Purjs.JsPass.MaybeDeforest`.
module Purjs.JsPass.MaybeDeforest.Fields
  ( CtorApp
  , onlyFieldReads
  , countFieldReads
  , hasTopDeclCapture
  , hasExprCapture
  , replaceFieldReads
  , rewriteStmts
  , extractCtorApp
  , extractIntTag
  , matchTagIf
  , matchGuardTag
  , negateCond
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, any, foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Set as Set
import Data.Traversable (traverse)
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
import Purjs.JsAst.Names (isCtorHelperName)
import Purjs.JsPass.AstUtil (declaredInStmts, isSimpleAtom, localRefsInExpr, localRefsInStmts)
import Purjs.JsPass.Scope (allBoundInExpr, allBoundInStmts, pickFresh)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

type CtorApp =
  { tag :: Int
  , fields :: Array JsExpr
  }

negateCond :: JsExpr -> JsExpr
negateCond = case _ of
  JsUnary JsNot e -> e
  JsBinary JsEq a b -> JsBinary JsNotEq a b
  JsBinary JsNotEq a b -> JsBinary JsEq a b
  other -> JsUnary JsNot other

matchGuardTag :: JsIdent -> JsExpr -> Maybe Int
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

extractCtorApp :: JsExpr -> Maybe CtorApp
extractCtorApp = case _ of
  JsCall (JsVar (Qualified (Just (ModuleName "Data.Either")) (JsUserIdent (Ident "Left"))))
    [ JsArrayVal e ] ->
    Just { tag: 0, fields: [ e ] }
  JsCall (JsVar (Qualified (Just (ModuleName "Data.Either")) (JsUserIdent (Ident "Right"))))
    [ JsArrayVal e ] ->
    Just { tag: 1, fields: [ e ] }
  JsCall (JsVar (Qualified (Just (ModuleName "Data.Maybe")) (JsUserIdent (Ident "Just"))))
    [ JsArrayVal e ] ->
    Just { tag: 1, fields: [ e ] }
  JsCall (JsVar (Qualified _ (JsGenIdent ctorName))) args
    | isCtorHelperName ctorName
    , Just { head: JsArrayVal (JsComment _ (JsInt tag)), tail } <- Array.uncons args -> do
        fields <- traverse
          ( case _ of
              JsArrayVal e -> Just e
              JsArraySpread _ -> Nothing
          )
          tail
        Just { tag, fields }
  JsObject elems -> extractObjectCtor elems
  JsVar (Qualified (Just (ModuleName "Data.Maybe")) id)
    | id == JsUserIdent (Ident "Nothing") -> Just { tag: 0, fields: [] }
  _ -> Nothing

extractObjectCtor :: Array JsObjElem -> Maybe CtorApp
extractObjectCtor elems = case Array.uncons elems of
  Just { head: JsObjProp "tag" tagExpr, tail } -> do
    tag <- extractIntTag tagExpr
    fields <- traverseObjFields 1 tail
    Just { tag, fields }
  _ -> case elems of
    [ JsObjProp "_1" v ] -> Just { tag: 1, fields: [ v ] }
    _ -> Nothing

traverseObjFields :: Int -> Array JsObjElem -> Maybe (Array JsExpr)
traverseObjFields start elems = go start elems []
  where
  go idx rem acc = case Array.uncons rem of
    Nothing -> Just acc
    Just { head: JsObjProp k v, tail }
      | k == ("_" <> show idx) -> go (idx + 1) tail (Array.snoc acc v)
    _ -> Nothing

extractIntTag :: JsExpr -> Maybe Int
extractIntTag = case _ of
  JsInt n -> Just n
  JsComment _ (JsInt n) -> Just n
  _ -> Nothing

matchTagIf :: JsIdent -> JsStmt -> Maybe (Tuple Int (Array JsStmt))
matchTagIf target = case _ of
  JsIf guard body [] -> do
    tag <- matchGuardTag target guard
    Just (Tuple tag body)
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
    JsLabeled _ b -> all checkStmt b
    JsBreakLabel _ -> true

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

-- | True if any referenced field's free variables collide with top-level
-- | declarations in `body` (which would cause JS TDZ or capture).
hasTopDeclCapture :: JsIdent -> Array JsExpr -> Array JsStmt -> Boolean
hasTopDeclCapture target fields body =
  let
    topDecls = declaredInStmts body
    counts = countFieldReads target body
  in
    not (Set.isEmpty topDecls) && any
      ( \ix -> case Map.lookup ix counts, Array.index fields ix of
          Just cnt, Just e | cnt > 0 ->
            not (Set.isEmpty (Set.intersection topDecls (localRefsInExpr e)))
          _, _ -> false
      )
      (Array.range 0 (Array.length fields - 1))

-- | True if any referenced field's free variables collide with any variable
-- | bound inside `expr` (e.g. an inner arrow parameter or declaration).
hasExprCapture :: JsIdent -> Array JsExpr -> JsExpr -> Boolean
hasExprCapture target fields expr =
  let
    bound = allBoundInExpr expr
    counts = countFieldReads target [ JsReturn (Just expr) ]
  in
    not (Set.isEmpty bound) && any
      ( \ix -> case Map.lookup ix counts, Array.index fields ix of
          Just cnt, Just e | cnt > 0 ->
            not (Set.isEmpty (Set.intersection bound (localRefsInExpr e)))
          _, _ -> false
      )
      (Array.range 0 (Array.length fields - 1))

replaceFieldReads :: Boolean -> JsIdent -> Array JsExpr -> Array JsStmt -> Array JsStmt
replaceFieldReads hoistNonLit target fields body =
  let
    counts = countFieldReads target body
    innerBound = allBoundInStmts body
    initUsed = Set.union innerBound (localRefsInStmts body)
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
              capturedInner =
                not (Set.isEmpty (Set.intersection innerBound (localRefsInExpr fieldExpr)))
            in
              if cnt == 0 then acc
              else if
                isSafeInline fieldExpr ||
                  (not hoistNonLit && not capturedInner && (cnt == 1 || isSimpleAtom fieldExpr)) then
                acc { repl = Map.insert ix fieldExpr acc.repl }
              else
                let
                  tmp = pickFresh acc.used (identToString target <> "_f" <> show (ix + 1))
                in
                  { used: Set.insert tmp acc.used
                  , prefix: Array.snoc acc.prefix
                      (JsConst (NonEmptyArray.singleton (Tuple tmp fieldExpr)))
                  , repl: Map.insert ix (JsVar (Qualified Nothing tmp)) acc.repl
                  }
      )
      { used: initUsed, prefix: [], repl: Map.empty :: Map Int JsExpr }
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
    JsLabeled _ b -> merge acc (countFieldReads target b)
    JsBreakLabel _ -> acc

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
    JsLabeled l b -> JsLabeled l (map rwStmt b)
    JsBreakLabel l -> JsBreakLabel l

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
