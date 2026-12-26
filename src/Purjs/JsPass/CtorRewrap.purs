-- | Identity-constructor re-wrap elimination on JS AST:
-- | Under proven `v !== Data_Maybe.Nothing`, rewrites redundant 1-field `Just`
-- | clones `{ _1: v._1 }` back to `v`.
-- | Under proven `v.tag === 0 /* Left */` or `v.tag === 1 /* Right */`,
-- | rewrites redundant 1-field `Either` clones `{ tag: K, _1: v._1 }` back to `v`.
-- | Tracks immutable single-step aliases (`const a = v._1`) and nested paths
-- | (`v._1`) so double-wrapped `Just (Left x)` clones collapse in one pass.
module Purjs.JsPass.CtorRewrap
  ( run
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
  , JsIdent(..)
  , JsObjElem(..)
  , JsStmt(..)
  )
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

run :: Array JsStmt -> Array JsStmt
run = map rwTopStmt
  where
  rwTopStmt stmt
    | not (stmtHasGuard stmt) = stmt
    | otherwise =
        let
          mutated = assignedInStmts [ stmt ]
        in
          rwStmt { known: Map.empty, aliases: Map.empty, mutated } stmt

data Path
  = PathVar JsIdent
  | PathField1 Path

derive instance Eq Path
derive instance Ord Path

data ProvenCtor
  = ProvenJust
  | ProvenLeft
  | ProvenRight

derive instance Eq ProvenCtor

type Facts =
  { known :: Map Path ProvenCtor
  , aliases :: Map JsIdent Path
  , mutated :: Set JsIdent
  }

pathRoot :: Path -> JsIdent
pathRoot = case _ of
  PathVar id -> id
  PathField1 p -> pathRoot p

pruneVars :: Set JsIdent -> Facts -> Facts
pruneVars dirty f
  | Set.isEmpty dirty || (Map.isEmpty f.known && Map.isEmpty f.aliases) = f
  | otherwise =
      f
        { known = Map.filterKeys (\p -> not (Set.member (pathRoot p) dirty)) f.known
        , aliases = Map.filterWithKey
            (\k p -> not (Set.member k dirty) && not (Set.member (pathRoot p) dirty))
            f.aliases
        }

resolvePath :: Facts -> JsExpr -> Maybe Path
resolvePath f = case _ of
  JsVar (Qualified Nothing id)
    | Set.member id f.mutated -> Nothing
    | otherwise ->
        case Map.lookup id f.aliases of
          Just p -> Just p
          Nothing -> Just (PathVar id)
  JsProp e "_1" -> PathField1 <$> resolvePath f e
  _ -> Nothing

pathToExpr :: Path -> JsExpr
pathToExpr = case _ of
  PathVar id -> JsVar (Qualified Nothing id)
  PathField1 p -> JsProp (pathToExpr p) "_1"

rwStmts :: Facts -> Array JsStmt -> Array JsStmt
rwStmts facts0 stmts = go facts0 0 []
  where
  len = A.length stmts

  go facts ix acc
    | ix >= len = acc
    | otherwise = case A.index stmts ix of
        Nothing -> acc
        Just stmt ->
          let
            stmt' = rwStmt facts stmt
            facts' = extendAlias facts stmt'
          in
            go facts' (ix + 1) (A.snoc acc stmt')

extendAlias :: Facts -> JsStmt -> Facts
extendAlias facts = case _ of
  JsConst bs | [ Tuple id rhs ] <- NEA.toArray bs ->
    let
      f1 = pruneVars (Set.singleton id) facts
    in
      if Set.member id f1.mutated then f1
      else case resolvePath f1 rhs of
        Just p | pathRoot p /= id -> f1 { aliases = Map.insert id p f1.aliases }
        _ -> f1
  JsConst bs ->
    pruneVars (Set.fromFoldable (map (\(Tuple id _) -> id) (NEA.toArray bs))) facts
  JsLet bs ->
    pruneVars (Set.fromFoldable (map (\(Tuple id _) -> id) (NEA.toArray bs))) facts
  _ -> facts

rwStmt :: Facts -> JsStmt -> JsStmt
rwStmt facts = case _ of
  JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (rwExpr facts e)) bs)
  JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map (rwExpr facts) mb)) bs)
  JsExprStmt e -> JsExprStmt (rwExpr facts e)
  JsReturn mb -> JsReturn (map (rwExpr facts) mb)
  JsIf cond t f ->
    let
      cond' = rwExpr facts cond
      tFacts = case matchGuardFact facts cond' of
        Just (Tuple p tag) -> facts { known = Map.insert p tag facts.known }
        Nothing -> facts
    in
      JsIf cond' (rwStmts tFacts t) (rwStmts facts f)
  JsWhile c b ->
    JsWhile (rwExpr facts c) (rwStmts facts b)
  JsFor r ->
    let
      f' = pruneVars (Set.singleton r.initIdent) facts
    in
      JsFor
        ( r
            { initExpr = rwExpr facts r.initExpr
            , endIdent = map (\(Tuple id e) -> Tuple id (rwExpr facts e)) r.endIdent
            , cond = rwExpr f' r.cond
            , step = rwExpr f' r.step
            , body = rwStmts f' r.body
            }
        )
  JsForIn r ->
    let
      f' = pruneVars (Set.singleton r.keyIdent) facts
    in
      JsForIn (r { objExpr = rwExpr facts r.objExpr, body = rwStmts f' r.body })
  other -> other

rwExpr :: Facts -> JsExpr -> JsExpr
rwExpr facts expr = case expr of
  JsObject elems ->
    let
      elems' = map (rwObjElem facts) elems
    in
      simplifyRewrap facts elems' (JsObject elems')
  JsArray elems -> JsArray (map (rwArrElem facts) elems)
  JsProp e k -> JsProp (rwExpr facts e) k
  JsIndex a b -> JsIndex (rwExpr facts a) (rwExpr facts b)
  JsCall fn args -> JsCall (rwExpr facts fn) (map (rwArrElem facts) args)
  JsNew fn args -> JsNew (rwExpr facts fn) (map (rwArrElem facts) args)
  JsArrow ps body ->
    let
      f' = pruneVars (Set.fromFoldable ps) facts
    in
      JsArrow ps (rwStmts f' body)
  JsUnary op e -> JsUnary op (rwExpr facts e)
  JsBinary op a b -> JsBinary op (rwExpr facts a) (rwExpr facts b)
  JsTernary c t f ->
    let
      c' = rwExpr facts c
      tFacts = case matchGuardFact facts c' of
        Just (Tuple p tag) -> facts { known = Map.insert p tag facts.known }
        Nothing -> facts
    in
      JsTernary c' (rwExpr tFacts t) (rwExpr facts f)
  JsAssign a b -> JsAssign (rwExpr facts a) (rwExpr facts b)
  JsSeq es -> JsSeq (map (rwExpr facts) es)
  JsPure e -> JsPure (rwExpr facts e)
  JsComment c e -> JsComment c (rwExpr facts e)
  JsRuntimeCall n args -> JsRuntimeCall n (map (rwExpr facts) args)
  JsIntrinsic op args -> JsIntrinsic op (map (rwExpr facts) args)
  other -> other

rwArrElem :: Facts -> JsArrayElem -> JsArrayElem
rwArrElem facts = case _ of
  JsArrayVal e -> JsArrayVal (rwExpr facts e)
  JsArraySpread e -> JsArraySpread (rwExpr facts e)

rwObjElem :: Facts -> JsObjElem -> JsObjElem
rwObjElem facts = case _ of
  JsObjProp k e -> JsObjProp k (rwExpr facts e)
  JsObjSpread e -> JsObjSpread (rwExpr facts e)

simplifyRewrap :: Facts -> Array JsObjElem -> JsExpr -> JsExpr
simplifyRewrap facts elems orig = case elems of
  [ JsObjProp "_1" val ] -> case resolvePath facts val of
    Just (PathField1 parent) | Map.lookup parent facts.known == Just ProvenJust ->
      pathToExpr parent
    _ -> orig
  [ JsObjProp "tag" tagE, JsObjProp "_1" val ] ->
    case matchEitherTagExpr tagE, resolvePath facts val of
      Just provenTag, Just (PathField1 parent) | Map.lookup parent facts.known == Just provenTag ->
        pathToExpr parent
      _, _ -> orig
  _ -> orig

matchGuardFact :: Facts -> JsExpr -> Maybe (Tuple Path ProvenCtor)
matchGuardFact facts = case _ of
  JsBinary JsNotEq lhs rhs
    | isNothingRef rhs -> (\p -> Tuple p ProvenJust) <$> resolvePath facts lhs
    | isNothingRef lhs -> (\p -> Tuple p ProvenJust) <$> resolvePath facts rhs
  JsBinary JsEq (JsProp lhs "tag") tagE -> do
    provenTag <- matchEitherTagExpr tagE
    p <- resolvePath facts lhs
    Just (Tuple p provenTag)
  _ -> Nothing

matchEitherTagExpr :: JsExpr -> Maybe ProvenCtor
matchEitherTagExpr = case _ of
  JsComment "Left" (JsInt 0) -> Just ProvenLeft
  JsComment "Right" (JsInt 1) -> Just ProvenRight
  _ -> Nothing

isNothingRef :: JsExpr -> Boolean
isNothingRef = case _ of
  JsVar (Qualified (Just (ModuleName "Data.Maybe")) (JsUserIdent (Ident "Nothing"))) -> true
  _ -> false

stmtHasGuard :: JsStmt -> Boolean
stmtHasGuard = case _ of
  JsConst bs -> A.any (\(Tuple _ e) -> exprHasGuard e) (NEA.toArray bs)
  JsLet bs -> A.any (\(Tuple _ mb) -> maybe false exprHasGuard mb) (NEA.toArray bs)
  JsExprStmt e -> exprHasGuard e
  JsReturn mb -> maybe false exprHasGuard mb
  JsIf c t f -> isGuardCond c || exprHasGuard c || A.any stmtHasGuard t || A.any stmtHasGuard f
  JsWhile c b -> exprHasGuard c || A.any stmtHasGuard b
  JsFor r ->
    exprHasGuard r.initExpr
      || maybe false (\(Tuple _ e) -> exprHasGuard e) r.endIdent
      || exprHasGuard r.cond
      || exprHasGuard r.step
      || A.any stmtHasGuard r.body
  JsForIn r -> exprHasGuard r.objExpr || A.any stmtHasGuard r.body
  _ -> false
  where
  isGuardCond = case _ of
    JsBinary JsNotEq lhs rhs -> isNothingRef lhs || isNothingRef rhs
    JsBinary JsEq (JsProp _ "tag") tagE -> case matchEitherTagExpr tagE of
      Just _ -> true
      Nothing -> false
    _ -> false

  exprHasGuard = case _ of
    JsTernary c t f -> isGuardCond c || exprHasGuard c || exprHasGuard t || exprHasGuard f
    JsArrow _ b -> A.any stmtHasGuard b
    JsArray es -> A.any (exprHasGuard <<< arrE) es
    JsObject es -> A.any (exprHasGuard <<< objE) es
    JsProp e _ -> exprHasGuard e
    JsIndex a b -> exprHasGuard a || exprHasGuard b
    JsCall fn args -> exprHasGuard fn || A.any (exprHasGuard <<< arrE) args
    JsNew fn args -> exprHasGuard fn || A.any (exprHasGuard <<< arrE) args
    JsUnary _ e -> exprHasGuard e
    JsBinary _ a b -> exprHasGuard a || exprHasGuard b
    JsAssign a b -> exprHasGuard a || exprHasGuard b
    JsSeq es -> A.any exprHasGuard es
    JsPure e -> exprHasGuard e
    JsComment _ e -> exprHasGuard e
    JsRuntimeCall _ args -> A.any exprHasGuard args
    JsIntrinsic _ args -> A.any exprHasGuard args
    _ -> false

  arrE = case _ of
    JsArrayVal e -> e
    JsArraySpread e -> e

  objE = case _ of
    JsObjProp _ e -> e
    JsObjSpread e -> e

assignedInStmts :: Array JsStmt -> Set JsIdent
assignedInStmts = foldl goStmt Set.empty
  where
  goStmt acc = case _ of
    JsConst bs -> foldl (\a (Tuple _ e) -> goExpr a e) acc (NEA.toArray bs)
    JsLet bs -> foldl (\a (Tuple _ mb) -> maybe a (goExpr a) mb) acc (NEA.toArray bs)
    JsExprStmt e -> goExpr acc e
    JsReturn mb -> maybe acc (goExpr acc) mb
    JsIf c t f -> foldl goStmt (foldl goStmt (goExpr acc c) t) f
    JsWhile c b -> foldl goStmt (goExpr acc c) b
    JsFor r -> foldl goStmt
      ( goExpr
          ( goExpr
              (maybe (goExpr acc r.initExpr) (\(Tuple _ e) -> goExpr acc e) r.endIdent)
              r.cond
          )
          r.step
      )
      r.body
    JsForIn r -> foldl goStmt (goExpr acc r.objExpr) r.body
    _ -> acc

  goExpr acc = case _ of
    JsAssign (JsVar (Qualified Nothing id)) rhs -> goExpr (Set.insert id acc) rhs
    JsAssign lhs rhs -> goExpr (goExpr acc lhs) rhs
    JsArray es -> foldl (\a el -> goExpr a (arrE el)) acc es
    JsObject es -> foldl (\a el -> goExpr a (objE el)) acc es
    JsProp e _ -> goExpr acc e
    JsIndex a b -> goExpr (goExpr acc a) b
    JsCall fn args -> foldl (\a el -> goExpr a (arrE el)) (goExpr acc fn) args
    JsNew fn args -> foldl (\a el -> goExpr a (arrE el)) (goExpr acc fn) args
    JsArrow _ b -> foldl goStmt acc b
    JsUnary _ e -> goExpr acc e
    JsBinary _ a b -> goExpr (goExpr acc a) b
    JsTernary c t f -> goExpr (goExpr (goExpr acc c) t) f
    JsSeq es -> foldl goExpr acc es
    JsPure e -> goExpr acc e
    JsComment _ e -> goExpr acc e
    JsRuntimeCall _ args -> foldl goExpr acc args
    JsIntrinsic _ args -> foldl goExpr acc args
    _ -> acc

  arrE = case _ of
    JsArrayVal e -> e
    JsArraySpread e -> e

  objE = case _ of
    JsObjProp _ e -> e
    JsObjSpread e -> e
