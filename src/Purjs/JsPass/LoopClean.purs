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
  , runOpt
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsArrayElem(..), JsBinaryOp(..), JsExpr(..), JsIdent, JsObjElem(..), JsStmt(..))
import Purjs.JsPass.AstUtil
  ( endsWithControlTransfer
  , isPureExpr
  , localRefsInExpr
  , mapArrayOpt
  , mapBlocksBottomUpOpt
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run stmts = fromMaybe stmts (runOpt stmts)

runOpt :: Array JsStmt -> Maybe (Array JsStmt)
runOpt stmts = mapArrayOpt cleanTopStmtOpt stmts
  where
  cleanTopStmtOpt stmt
    | not (stmtNeedsClean stmt) = Nothing
    | otherwise =
        let
          mutated = mutatedVarsInStmts [ stmt ]
        in
          case mapBlocksBottomUpOpt false (cleanBlockOpt mutated) [ stmt ] of
            Just [ s' ] -> Just s'
            _ -> Nothing

stmtNeedsClean :: JsStmt -> Boolean
stmtNeedsClean = case _ of
  JsIf _ _ _ -> true
  JsWhile _ _ -> true
  JsFor _ -> true
  JsForIn _ -> true
  JsConst bs -> Array.any (\(Tuple _ e) -> exprHasControlOrFail e) (NonEmptyArray.toArray bs)
  JsLet bs -> Array.any
    ( \(Tuple _ mb) -> case mb of
        Just e -> exprHasControlOrFail e
        Nothing -> false
    )
    (NonEmptyArray.toArray bs)
  JsExprStmt e -> exprHasControlOrFail e
  JsReturn (Just e) -> exprHasControlOrFail e
  _ -> false
  where
  exprHasControlOrFail = case _ of
    JsRuntimeCall "fail" [] -> true
    JsArrow _ b -> Array.any stmtNeedsClean b || Array.length b > 1
    JsArray es -> Array.any (exprHasControlOrFail <<< arrE) es
    JsObject es -> Array.any (exprHasControlOrFail <<< objE) es
    JsProp e _ -> exprHasControlOrFail e
    JsIndex a b -> exprHasControlOrFail a || exprHasControlOrFail b
    JsCall fn args -> exprHasControlOrFail fn || Array.any (exprHasControlOrFail <<< arrE) args
    JsNew fn args -> exprHasControlOrFail fn || Array.any (exprHasControlOrFail <<< arrE) args
    JsUnary _ e -> exprHasControlOrFail e
    JsBinary _ a b -> exprHasControlOrFail a || exprHasControlOrFail b
    JsTernary c t f -> exprHasControlOrFail c || exprHasControlOrFail t || exprHasControlOrFail f
    JsAssign a b -> exprHasControlOrFail a || exprHasControlOrFail b
    JsSeq es -> Array.any exprHasControlOrFail es
    JsPure e -> exprHasControlOrFail e
    JsComment _ e -> exprHasControlOrFail e
    JsRuntimeCall _ args -> Array.any exprHasControlOrFail args
    _ -> false

  arrE = case _ of
    JsArrayVal e -> e
    JsArraySpread e -> e

  objE = case _ of
    JsObjProp _ e -> e
    JsObjSpread e -> e

cleanBlockOpt :: Set JsIdent -> Array JsStmt -> Maybe (Array JsStmt)
cleanBlockOpt mutated stmts =
  let
    mFolded =
      if Array.any needsGuardFold stmts then foldKnownGuardsOpt mutated Map.empty stmts
      else Nothing
    s1 = fromMaybe stmts mFolded
    mPruned =
      if Array.length s1 <= 1 then Nothing
      else trimDeadAfterTransferOpt s1
    s2 = fromMaybe s1 mPruned
    mLooped =
      if Array.any isLoopStmt s2 then mapArrayOpt cleanLoopStmtOpt s2
      else Nothing
  in
    case mFolded, mPruned, mLooped of
      Nothing, Nothing, Nothing -> Nothing
      _, _, Just s3 -> Just s3
      _, Just s2', Nothing -> Just s2'
      Just s1', Nothing, Nothing -> Just s1'
  where
  needsGuardFold = case _ of
    JsIf _ _ _ -> true
    JsConst bs -> case NonEmptyArray.toArray bs of
      [ Tuple _ (JsRuntimeCall "fail" []) ] -> true
      _ -> false
    _ -> false

  isLoopStmt = case _ of
    JsWhile _ _ -> true
    JsFor _ -> true
    JsForIn _ -> true
    _ -> false

type GuardState =
  { constInts :: Map.Map JsIdent Int
  , knownTags :: Map.Map JsIdent Int
  , knownEq :: Array (Tuple JsExpr JsExpr)
  , knownNotEq :: Array (Tuple JsExpr JsExpr)
  , out :: Array JsStmt
  }

foldKnownGuardsOpt :: Set JsIdent -> Map.Map JsIdent Int -> Array JsStmt -> Maybe (Array JsStmt)
foldKnownGuardsOpt mutated initTags stmts =
  let
    Tuple changed finalSt = foldl step
      ( Tuple false
          { constInts: Map.empty, knownTags: initTags, knownEq: [], knownNotEq: [], out: [] }
      )
      stmts
  in
    if changed then Just finalSt.out else Nothing
  where
  isImmutablePure e =
    isPureExpr e && Set.isEmpty (Set.intersection mutated (localRefsInExpr e))

  step (Tuple ch acc) stmt = case stmt of
    JsConst bs
      | [ Tuple _ (JsRuntimeCall "fail" []) ] <- NonEmptyArray.toArray bs ->
          Tuple true (acc { out = Array.snoc acc.out (JsExprStmt (JsRuntimeCall "fail" [])) })
      | otherwise ->
          let
            arr = NonEmptyArray.toArray bs
            nextInts = foldl
              ( \m (Tuple id e) -> case extractInt e of
                  Just n -> Map.insert id n m
                  Nothing -> Map.delete id m
              )
              acc.constInts
              arr
            nextTags = foldl (\m (Tuple id _) -> Map.delete id m) acc.knownTags arr
          in
            Tuple ch
              (acc { constInts = nextInts, knownTags = nextTags, out = Array.snoc acc.out stmt })
    JsIf cond thenBody elseBody -> case evalKnownCond acc cond of
      Just true -> Tuple true (acc { out = acc.out <> thenBody })
      Just false -> Tuple true (acc { out = acc.out <> elseBody })
      Nothing ->
        let
          thenTags = refineTagsFromCond mutated acc.knownTags cond
          Tuple ch' thenBody' =
            if Map.isEmpty thenTags then Tuple ch thenBody
            else case foldKnownGuardsOpt mutated thenTags thenBody of
              Just tb' -> Tuple true tb'
              Nothing -> Tuple ch thenBody
          acc' = acc { out = Array.snoc acc.out (JsIf cond thenBody' elseBody) }
        in
          if Array.null elseBody && endsWithControlTransfer thenBody' then
            case cond of
              JsBinary JsEq a b | isImmutablePure a && isImmutablePure b ->
                Tuple ch' (acc' { knownNotEq = Array.snoc acc'.knownNotEq (Tuple a b) })
              JsBinary JsNotEq a b | isImmutablePure a && isImmutablePure b ->
                Tuple ch' (acc' { knownEq = Array.snoc acc'.knownEq (Tuple a b) })
              _ -> Tuple ch' acc'
          else Tuple ch' acc'
    _ -> Tuple ch (acc { out = Array.snoc acc.out stmt })

evalKnownCond :: GuardState -> JsExpr -> Maybe Boolean
evalKnownCond acc = case _ of
  JsBinary JsEq (JsProp (JsVar (Qualified Nothing id)) "tag") rhs
    | Just known <- Map.lookup id acc.knownTags, Just k <- extractInt rhs -> Just (known == k)
  JsBinary JsEq (JsVar (Qualified Nothing id)) rhs
    | Just known <- Map.lookup id acc.constInts, Just k <- extractInt rhs -> Just (known == k)
  JsBinary JsNotEq (JsVar (Qualified Nothing id)) rhs
    | Just known <- Map.lookup id acc.constInts, Just k <- extractInt rhs -> Just (known /= k)
  JsBinary JsEq a b
    | hasPair a b acc.knownEq -> Just true
    | hasPair a b acc.knownNotEq -> Just false
  JsBinary JsNotEq a b
    | hasPair a b acc.knownNotEq -> Just true
    | hasPair a b acc.knownEq -> Just false
  _ -> Nothing
  where
  hasPair a b pairs =
    Array.any (\(Tuple x y) -> (x == a && y == b) || (x == b && y == a)) pairs

refineTagsFromCond :: Set JsIdent -> Map.Map JsIdent Int -> JsExpr -> Map.Map JsIdent Int
refineTagsFromCond mutated cur = case _ of
  JsBinary JsEq (JsProp (JsVar (Qualified Nothing id)) "tag") rhs
    | not (Set.member id mutated)
    , Just k <- extractInt rhs ->
        Map.insert id k cur
  _ -> cur

mutatedVarsInStmts :: Array JsStmt -> Set JsIdent
mutatedVarsInStmts stmts = addMutStmts Set.empty stmts
  where
  addMutStmts acc xs = foldl addMutStmt acc xs

  addMutStmt acc = case _ of
    JsConst bs -> foldl (\a (Tuple _ e) -> addMutExpr a e) acc bs
    JsLet bs ->
      foldl
        ( \a (Tuple id mb) ->
            let
              a1 = if Set.member id a then a else Set.insert id a
            in
              case mb of
                Nothing -> a1
                Just e -> addMutExpr a1 e
        )
        acc
        bs
    JsExprStmt e -> addMutExpr acc e
    JsReturn Nothing -> acc
    JsReturn (Just e) -> addMutExpr acc e
    JsIf c t f -> addMutStmts (addMutStmts (addMutExpr acc c) t) f
    JsWhile c b -> addMutStmts (addMutExpr acc c) b
    JsFor r ->
      let
        a0 = if Set.member r.initIdent acc then acc else Set.insert r.initIdent acc
      in
        addMutStmts (addMutExpr (addMutExpr (addMutExpr a0 r.initExpr) r.cond) r.step) r.body
    JsForIn r ->
      let
        a0 = if Set.member r.keyIdent acc then acc else Set.insert r.keyIdent acc
      in
        addMutStmts (addMutExpr a0 r.objExpr) r.body
    JsLabeled _ b -> addMutStmts acc b
    _ -> acc

  addMutExpr acc = case _ of
    JsAssign (JsVar (Qualified Nothing id)) rhs ->
      addMutExpr (if Set.member id acc then acc else Set.insert id acc) rhs
    JsAssign lhs rhs -> addMutExpr (addMutExpr acc lhs) rhs
    JsRuntimeCall _ args -> foldl addMutExpr acc args
    JsArray elems -> foldl mutArr acc elems
    JsObject elems -> foldl mutObj acc elems
    JsProp e _ -> addMutExpr acc e
    JsIndex a b -> addMutExpr (addMutExpr acc a) b
    JsCall fn args -> foldl mutArr (addMutExpr acc fn) args
    JsNew fn args -> foldl mutArr (addMutExpr acc fn) args
    JsArrow _ body -> addMutStmts acc body
    JsUnary _ e -> addMutExpr acc e
    JsBinary _ a b -> addMutExpr (addMutExpr acc a) b
    JsTernary c t f -> addMutExpr (addMutExpr (addMutExpr acc c) t) f
    JsSeq es -> foldl addMutExpr acc es
    JsPure e -> addMutExpr acc e
    JsComment _ e -> addMutExpr acc e
    _ -> acc

  mutArr a = case _ of
    JsArrayVal e -> addMutExpr a e
    JsArraySpread e -> addMutExpr a e

  mutObj a = case _ of
    JsObjProp _ e -> addMutExpr a e
    JsObjSpread e -> addMutExpr a e

extractInt :: JsExpr -> Maybe Int
extractInt = case _ of
  JsInt n -> Just n
  JsComment _ (JsInt n) -> Just n
  _ -> Nothing

trimDeadAfterTransferOpt :: Array JsStmt -> Maybe (Array JsStmt)
trimDeadAfterTransferOpt stmts =
  let
    n = Array.length stmts
    scan i
      | i + 1 >= n = Nothing
      | otherwise = case Array.index stmts i of
          Just s | endsWithControlTransfer [ s ] -> Just (Array.take (i + 1) stmts)
          _ -> scan (i + 1)
  in
    scan 0

cleanLoopStmtOpt :: JsStmt -> Maybe JsStmt
cleanLoopStmtOpt = case _ of
  JsWhile c b -> map (JsWhile c) (stripTrailingContinueOpt b)
  JsFor r -> map (\b' -> JsFor r { body = b' }) (stripTrailingContinueOpt r.body)
  JsForIn r -> map (\b' -> JsForIn r { body = b' }) (stripTrailingContinueOpt r.body)
  _ -> Nothing

stripTrailingContinueOpt :: Array JsStmt -> Maybe (Array JsStmt)
stripTrailingContinueOpt stmts = case Array.unsnoc stmts of
  Just { init, last: JsContinue } -> Just init
  Just { init, last: JsIf c t f } ->
    let
      mt = stripTrailingContinueOpt t
      mf = if Array.null f then Nothing else stripTrailingContinueOpt f
    in
      case mt, mf of
        Nothing, Nothing -> Nothing
        _, _ -> Just (Array.snoc init (JsIf c (fromMaybe t mt) (fromMaybe f mf)))
  _ -> Nothing
