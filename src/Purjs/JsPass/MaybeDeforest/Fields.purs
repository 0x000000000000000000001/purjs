-- | Field-read validation, counting, and substitution helpers for
-- | `Purjs.JsPass.MaybeDeforest`.
module Purjs.JsPass.MaybeDeforest.Fields
  ( onlyFieldReads
  , countFieldReads
  , hasTopDeclCapture
  , hasExprCapture
  , refInsideLoopOrArrow
  , replaceFieldReads
  , rewriteStmts
  , module CtorMatch
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, any, foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( declaredInStmts
  , isImmutablePureExpr
  , isLiteralExpr
  , isPureExpr
  , isSimpleAtom
  , localRefsInExpr
  , localRefsInStmts
  )
import Purjs.JsPass.MaybeDeforest.CtorMatch
  ( CtorApp
  , extractCtorApp
  , extractIntTag
  , matchGuardTag
  , matchTagIf
  , negateCond
  ) as CtorMatch
import Purjs.JsPass.Scope (allBoundInExpr, allBoundInStmts, pickFresh)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

arrElemExpr :: JsArrayElem -> JsExpr
arrElemExpr = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objElemExpr :: JsObjElem -> JsExpr
objElemExpr = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e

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
      checkExpr r.initExpr && maybe true (\(Tuple _ e) -> checkExpr e) r.endIdent
        && checkExpr r.cond
        && checkExpr r.step
        && all checkStmt r.body
    JsForIn r -> checkExpr r.objExpr && (r.keyIdent == target || all checkStmt r.body)
    JsLabeled _ b -> all checkStmt b
    _ -> true

  checkExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) prop | id == target ->
      parseFieldIndex prop /= Nothing
    JsVar (Qualified Nothing id) | id == target -> false
    JsRuntimeCall _ args -> all checkExpr args
    JsIntrinsic _ args -> all checkExpr args
    JsArray elems -> all (checkExpr <<< arrElemExpr) elems
    JsObject elems -> all (checkExpr <<< objElemExpr) elems
    JsProp e _ -> checkExpr e
    JsIndex a b -> checkExpr a && checkExpr b
    JsCall fn args -> checkExpr fn && all (checkExpr <<< arrElemExpr) args
    JsNew fn args -> checkExpr fn && all (checkExpr <<< arrElemExpr) args
    JsArrow params body -> Array.elem target params || all checkStmt body
    JsUnary _ e -> checkExpr e
    JsBinary _ a b -> checkExpr a && checkExpr b
    JsTernary c t f -> checkExpr c && checkExpr t && checkExpr f
    JsAssign a b -> checkExpr a && checkExpr b
    JsSeq es -> all checkExpr es
    JsPure e -> checkExpr e
    JsComment _ e -> checkExpr e
    _ -> true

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

-- | True if any emitted field's free variables collide with top-level
-- | declarations in `body` (which would cause JS TDZ or capture).
hasTopDeclCapture :: JsIdent -> Array JsExpr -> Array JsStmt -> Boolean
hasTopDeclCapture target fields body =
  let
    topDecls = declaredInStmts body
    counts = countFieldReads target body
  in
    not (Set.isEmpty topDecls) && any
      ( \ix -> case Array.index fields ix of
          Just e ->
            let
              cnt = maybe 0 identity (Map.lookup ix counts)
            in
              (cnt > 0 || not (isPureExpr e))
                && not (Set.isEmpty (Set.intersection topDecls (localRefsInExpr e)))
          Nothing -> false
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

-- | True if `target._(ix+1)` is read inside a loop or nested arrow in `stmts`.
refInsideLoopOrArrow :: JsIdent -> Int -> Array JsStmt -> Boolean
refInsideLoopOrArrow target ix = any checkStmt
  where
  hasIn ss = Map.member ix (countFieldReads target ss)
  checkStmt = case _ of
    JsConst bs -> any (\(Tuple _ e) -> checkExpr e) bs
    JsLet bs -> any (\(Tuple _ mb) -> maybe false checkExpr mb) bs
    JsExprStmt e -> checkExpr e
    JsReturn mb -> maybe false checkExpr mb
    JsIf c t f -> checkExpr c || any checkStmt t || any checkStmt f
    JsWhile c b -> hasIn [ JsExprStmt c ] || hasIn b
    JsFor r ->
      checkExpr r.initExpr || maybe false (\(Tuple _ e) -> checkExpr e) r.endIdent
        || hasIn [ JsExprStmt r.cond, JsExprStmt r.step ]
        || hasIn r.body
    JsForIn r -> checkExpr r.objExpr || (r.keyIdent /= target && hasIn r.body)
    JsLabeled _ b -> any checkStmt b
    _ -> false

  checkExpr = case _ of
    JsArrow ps b -> not (Array.elem target ps) && hasIn b
    JsRuntimeCall _ es -> any checkExpr es
    JsIntrinsic _ es -> any checkExpr es
    JsArray es -> any (checkExpr <<< arrElemExpr) es
    JsObject es -> any (checkExpr <<< objElemExpr) es
    JsProp e _ -> checkExpr e
    JsIndex a b -> checkExpr a || checkExpr b
    JsCall fn es -> checkExpr fn || any (checkExpr <<< arrElemExpr) es
    JsNew fn es -> checkExpr fn || any (checkExpr <<< arrElemExpr) es
    JsUnary _ e -> checkExpr e
    JsBinary _ a b -> checkExpr a || checkExpr b
    JsTernary c t f -> checkExpr c || checkExpr t || checkExpr f
    JsAssign a b -> checkExpr a || checkExpr b
    JsSeq es -> any checkExpr es
    JsPure e -> checkExpr e
    JsComment _ e -> checkExpr e
    _ -> false

replaceFieldReads
  :: Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> JsIdent
  -> Array JsExpr
  -> Array JsStmt
  -> Array JsStmt
replaceFieldReads mutated enclosingUsed hoistNonLit target fields body =
  let
    counts = countFieldReads target body
    f1 = JsProp (JsVar (Qualified Nothing target)) "_1"
  in
    case fields, Map.lookup 0 counts of
      [ fieldExpr ], Just 1 -> case body of
        [ JsReturn (Just e) ] | e == f1 -> [ JsReturn (Just fieldExpr) ]
        _ -> case Array.uncons body of
          Just { head: JsConst bs, tail }
            | [ Tuple dst e ] <- NonEmptyArray.toArray bs, e == f1 ->
                Array.cons (JsConst (NonEmptyArray.singleton (Tuple dst fieldExpr))) tail
          _ -> replaceGeneral mutated enclosingUsed hoistNonLit target fields counts body
      _, _ -> replaceGeneral mutated enclosingUsed hoistNonLit target fields counts body

replaceGeneral
  :: Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> JsIdent
  -> Array JsExpr
  -> Map Int Int
  -> Array JsStmt
  -> Array JsStmt
replaceGeneral mutated enclosingUsed hoistNonLit target fields counts body =
  let
    innerBound = allBoundInStmts body
    fieldRefs = foldl (\s e -> Set.union s (localRefsInExpr e)) Set.empty fields
    initUsed = Set.unions [ enclosingUsed, innerBound, localRefsInStmts body, fieldRefs ]
    step acc ix = case Array.index fields ix of
      Nothing -> acc
      Just fieldExpr ->
        let
          cnt = maybe 0 identity (Map.lookup ix counts)
          capturedInner =
            not (Set.isEmpty (Set.intersection innerBound (localRefsInExpr fieldExpr)))
        in
          if cnt == 0 then
            if isPureExpr fieldExpr then acc
            else acc { prefix = Array.snoc acc.prefix (JsExprStmt fieldExpr) }
          else if
            isLiteralExpr fieldExpr ||
              ( not hoistNonLit && not capturedInner && isImmutablePureExpr mutated fieldExpr
                  &&
                    ( isSimpleAtom fieldExpr ||
                        (cnt == 1 && not (refInsideLoopOrArrow target ix body))
                    )
              ) then
            acc { repl = Map.insert ix fieldExpr acc.repl }
          else
            let
              tmp = pickFresh acc.used (identToString target <> "$f" <> show (ix + 1))
            in
              { used: Set.insert tmp acc.used
              , prefix: Array.snoc acc.prefix
                  (JsConst (NonEmptyArray.singleton (Tuple tmp fieldExpr)))
              , repl: Map.insert ix (JsVar (Qualified Nothing tmp)) acc.repl
              }
    res = foldl step { used: initUsed, prefix: [], repl: Map.empty :: Map Int JsExpr }
      (Array.range 0 (Array.length fields - 1))
  in
    res.prefix <> rewriteStmts target res.repl body

countFieldReads :: JsIdent -> Array JsStmt -> Map Int Int
countFieldReads target = foldl countStmt Map.empty
  where
  merge m1 m2 = Map.unionWith (+) m1 m2

  countStmt acc = case _ of
    JsConst bs -> foldl (\m (Tuple _ e) -> merge m (countExpr e)) acc bs
    JsLet bs -> foldl (\m (Tuple _ mb) -> maybe m (\e -> merge m (countExpr e)) mb) acc bs
    JsExprStmt e -> merge acc (countExpr e)
    JsReturn (Just e) -> merge acc (countExpr e)
    JsIf c t f -> merge acc
      (merge (countExpr c) (merge (countFieldReads target t) (countFieldReads target f)))
    JsWhile c b -> merge acc (merge (countExpr c) (countFieldReads target b))
    JsFor r ->
      merge acc
        $ merge (countExpr r.initExpr)
        $ merge (maybe Map.empty (\(Tuple _ e) -> countExpr e) r.endIdent)
        $ merge (countExpr r.cond) (merge (countExpr r.step) (countFieldReads target r.body))
    JsForIn r ->
      merge acc $
        merge (countExpr r.objExpr)
          (if r.keyIdent == target then Map.empty else countFieldReads target r.body)
    JsLabeled _ b -> merge acc (countFieldReads target b)
    _ -> acc

  countExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) prop
      | id == target, Just ix <- parseFieldIndex prop -> Map.singleton ix 1
    JsRuntimeCall _ args -> foldl (\m e -> merge m (countExpr e)) Map.empty args
    JsIntrinsic _ args -> foldl (\m e -> merge m (countExpr e)) Map.empty args
    JsArray elems -> foldl (\m el -> merge m (countExpr (arrElemExpr el))) Map.empty elems
    JsObject elems -> foldl (\m el -> merge m (countExpr (objElemExpr el))) Map.empty elems
    JsProp e _ -> countExpr e
    JsIndex a b -> merge (countExpr a) (countExpr b)
    JsCall fn args -> foldl (\m el -> merge m (countExpr (arrElemExpr el))) (countExpr fn) args
    JsNew fn args -> foldl (\m el -> merge m (countExpr (arrElemExpr el))) (countExpr fn) args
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
    JsLabeled l b -> JsLabeled l (map rwStmt b)
    other -> other

  rwExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) prop
      | id == target, Just ix <- parseFieldIndex prop, Just e <- Map.lookup ix repl -> e
    JsRuntimeCall h args -> JsRuntimeCall h (map rwExpr args)
    JsIntrinsic op args -> JsIntrinsic op (map rwExpr args)
    JsArray elems -> JsArray (map rwArr elems)
    JsObject elems -> JsObject (map rwObj elems)
    JsProp e p -> JsProp (rwExpr e) p
    JsIndex a b -> JsIndex (rwExpr a) (rwExpr b)
    JsCall fn args -> JsCall (rwExpr fn) (map rwArr args)
    JsNew fn args -> JsNew (rwExpr fn) (map rwArr args)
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

  rwArr = case _ of
    JsArrayVal e -> JsArrayVal (rwExpr e)
    JsArraySpread e -> JsArraySpread (rwExpr e)

  rwObj = case _ of
    JsObjProp k e -> JsObjProp k (rwExpr e)
    JsObjSpread e -> JsObjSpread (rwExpr e)
