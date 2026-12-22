-- | Loop and control-flow cleanup:
-- | 1. Propagates constant local integer tag bindings and proven equality /
-- |    inequality guards (`if (a === b) { return ...; } if (a !== b) { ... }`)
-- |    on pure immutable expressions, eliminating statically dead branches and
-- |    splicing statically taken ones (sound for all JS values including NaN).
-- | 2. Strips unreachable statements following an unconditional return, continue,
-- |    break, or exhaustive if/else return (e.g. dead trailing `$runtime.fail()`).
-- | 3. Strips redundant trailing `continue;` at the end of `while` / `for` bodies.
module Purjs.JsPass.LoopClean
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsArrayElem(..), JsBinaryOp(..), JsExpr(..), JsIdent, JsObjElem(..), JsStmt(..))
import Purjs.JsPass.AstUtil
  ( endsWithControlTransfer
  , isPureExpr
  , localRefsInExpr
  , mapBlocksBottomUp
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run = mapBlocksBottomUp false cleanBlock

cleanBlock :: Array JsStmt -> Array JsStmt
cleanBlock stmts =
  let
    mutated = mutatedVarsInStmts stmts
    folded = foldKnownGuards mutated stmts
    pruned = trimDeadAfterTransfer folded
  in
    map cleanLoopStmt pruned

foldKnownGuards :: Set JsIdent -> Array JsStmt -> Array JsStmt
foldKnownGuards mutated stmts =
  ( foldl step
      { constInts: Map.empty
      , knownEq: []
      , knownNotEq: []
      , out: []
      }
      stmts
  ).out
  where
  isImmutablePure e =
    isPureExpr e && Set.isEmpty (Set.intersection mutated (localRefsInExpr e))

  hasPair a b pairs =
    Array.any (\(Tuple x y) -> (x == a && y == b) || (x == b && y == a)) pairs

  step acc stmt = case stmt of
    JsConst bs ->
      let
        nextInts = foldl
          ( \m (Tuple id e) -> case extractInt e of
              Just n -> Map.insert id n m
              Nothing -> Map.delete id m
          )
          acc.constInts
          (NonEmptyArray.toArray bs)
      in
        acc { constInts = nextInts, out = Array.snoc acc.out stmt }
    JsIf cond thenBody elseBody ->
      case evalKnownCond acc cond of
        Just true ->
          acc { out = acc.out <> thenBody }
        Just false ->
          acc { out = acc.out <> elseBody }
        Nothing ->
          let
            acc' = acc { out = Array.snoc acc.out stmt }
          in
            if Array.null elseBody && endsWithControlTransfer thenBody then
              case cond of
                JsBinary JsEq a b | isImmutablePure a && isImmutablePure b ->
                  acc' { knownNotEq = Array.snoc acc'.knownNotEq (Tuple a b) }
                JsBinary JsNotEq a b | isImmutablePure a && isImmutablePure b ->
                  acc' { knownEq = Array.snoc acc'.knownEq (Tuple a b) }
                _ -> acc'
            else
              acc'
    _ ->
      acc { out = Array.snoc acc.out stmt }

  evalKnownCond acc = case _ of
    JsBinary JsEq (JsVar (Qualified Nothing id)) rhs
      | Just known <- Map.lookup id acc.constInts
      , Just k <- extractInt rhs ->
          Just (known == k)
    JsBinary JsNotEq (JsVar (Qualified Nothing id)) rhs
      | Just known <- Map.lookup id acc.constInts
      , Just k <- extractInt rhs ->
          Just (known /= k)
    JsBinary JsEq a b
      | hasPair a b acc.knownEq -> Just true
      | hasPair a b acc.knownNotEq -> Just false
    JsBinary JsNotEq a b
      | hasPair a b acc.knownNotEq -> Just true
      | hasPair a b acc.knownEq -> Just false
    _ -> Nothing

mutatedVarsInStmts :: Array JsStmt -> Set JsIdent
mutatedVarsInStmts = foldl (\acc s -> Set.union acc (mutatedInStmt s)) Set.empty
  where
  mutatedInStmt = case _ of
    JsConst bs -> foldl (\a (Tuple _ e) -> Set.union a (mutatedInExpr e)) Set.empty bs
    JsLet bs ->
      foldl
        ( \a (Tuple id mb) ->
            Set.insert id
              ( case mb of
                  Nothing -> a
                  Just e -> Set.union a (mutatedInExpr e)
              )
        )
        Set.empty
        bs
    JsExprStmt e -> mutatedInExpr e
    JsReturn Nothing -> Set.empty
    JsReturn (Just e) -> mutatedInExpr e
    JsIf c t f ->
      Set.union (mutatedInExpr c) (Set.union (mutatedVarsInStmts t) (mutatedVarsInStmts f))
    JsWhile c b -> Set.union (mutatedInExpr c) (mutatedVarsInStmts b)
    JsFor r ->
      Set.insert r.initIdent
        ( Set.union (mutatedInExpr r.initExpr)
            ( Set.union (mutatedInExpr r.cond)
                (Set.union (mutatedInExpr r.step) (mutatedVarsInStmts r.body))
            )
        )
    JsForIn r ->
      Set.insert r.keyIdent (Set.union (mutatedInExpr r.objExpr) (mutatedVarsInStmts r.body))
    JsContinue -> Set.empty
    JsBreak -> Set.empty

  mutatedInExpr = case _ of
    JsAssign (JsVar (Qualified Nothing id)) rhs -> Set.insert id (mutatedInExpr rhs)
    JsAssign lhs rhs -> Set.union (mutatedInExpr lhs) (mutatedInExpr rhs)
    JsRuntimeCall _ args -> foldl (\a e -> Set.union a (mutatedInExpr e)) Set.empty args
    JsArray elems -> foldl (\a el -> Set.union a (mutArr el)) Set.empty elems
    JsObject elems -> foldl (\a el -> Set.union a (mutObj el)) Set.empty elems
    JsProp e _ -> mutatedInExpr e
    JsIndex a b -> Set.union (mutatedInExpr a) (mutatedInExpr b)
    JsCall fn args -> foldl (\a el -> Set.union a (mutArr el)) (mutatedInExpr fn) args
    JsNew fn args -> foldl (\a el -> Set.union a (mutArr el)) (mutatedInExpr fn) args
    JsArrow _ body -> mutatedVarsInStmts body
    JsUnary _ e -> mutatedInExpr e
    JsBinary _ a b -> Set.union (mutatedInExpr a) (mutatedInExpr b)
    JsTernary c t f -> Set.union (mutatedInExpr c) (Set.union (mutatedInExpr t) (mutatedInExpr f))
    JsSeq es -> foldl (\a e -> Set.union a (mutatedInExpr e)) Set.empty es
    JsPure e -> mutatedInExpr e
    JsComment _ e -> mutatedInExpr e
    _ -> Set.empty

  mutArr = case _ of
    JsArrayVal e -> mutatedInExpr e
    JsArraySpread e -> mutatedInExpr e

  mutObj = case _ of
    JsObjProp _ e -> mutatedInExpr e
    JsObjSpread e -> mutatedInExpr e

extractInt :: JsExpr -> Maybe Int
extractInt = case _ of
  JsInt n -> Just n
  JsComment _ (JsInt n) -> Just n
  _ -> Nothing

trimDeadAfterTransfer :: Array JsStmt -> Array JsStmt
trimDeadAfterTransfer stmts = (foldl step { dead: false, out: [] } stmts).out
  where
  step acc stmt
    | acc.dead = acc
    | otherwise =
        let
          out' = Array.snoc acc.out stmt
          isTerminal = endsWithControlTransfer [ stmt ]
        in
          { dead: isTerminal, out: out' }

cleanLoopStmt :: JsStmt -> JsStmt
cleanLoopStmt = case _ of
  JsWhile c b -> JsWhile c (stripTrailingContinue b)
  JsFor r -> JsFor r { body = stripTrailingContinue r.body }
  JsForIn r -> JsForIn r { body = stripTrailingContinue r.body }
  other -> other

stripTrailingContinue :: Array JsStmt -> Array JsStmt
stripTrailingContinue stmts = case Array.unsnoc stmts of
  Just { init, last: JsContinue } -> init
  Just { init, last: JsIf c t f } ->
    let
      t' = stripTrailingContinue t
      f' = if Array.null f then [] else stripTrailingContinue f
    in
      Array.snoc init (JsIf c t' f')
  _ -> stmts
