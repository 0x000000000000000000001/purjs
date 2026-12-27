-- | Module-level cleanup helpers for `Purjs.CodeGen.Convert`:
-- | 1. Pure total-prefix check so curried `Effect`/`ST` wrappers can delegate
-- |    directly to `() => worker(args...)` without duplicating function bodies.
-- | 2. Module-level dead private declaration elimination removing unreferenced
-- |    pure top-level bindings not present in `localExports`.
module Purjs.CodeGen.ModuleCleanup
  ( isDirectlyEffectful
  , isTotalPureTco
  , pruneDeadPrivateDecls
  , optimizeModuleDecls
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..), snd)
import Purjs.JsAst (JsIdent, JsStmt(..))
import Purjs.JsPass.AstUtil (isPureExpr, localRefsInExpr, localRefsInStmt)
import Purjs.JsPass.IntArrayOpt.Analyze (ExtSafeMap)
import Purjs.JsPass.Pipeline as JsPass
import PureScript.Backend.Optimizer.Codegen.Tco (TcoExpr(..))
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))
import PureScript.Backend.Optimizer.Syntax
  ( BackendOperator(..)
  , BackendOperator1(..)
  , BackendOperator2(..)
  , BackendSyntax(..)
  , Pair(..)
  )

-- | True when evaluating the body up to its Effect/ST action performs only
-- | guaranteed-total pure computations, so the curried wrapper can emit
-- | `() => worker(args...)` without duplicating the function body.
isDirectlyEffectful :: TcoExpr -> Boolean
isDirectlyEffectful (TcoExpr _ syn) = case syn of
  EffectBind _ _ _ _ -> true
  EffectPure _ -> true
  EffectDefer _ -> true
  PrimEffect _ -> true
  UncurriedEffectApp _ _ -> true
  Let _ _ rhs body -> isTotalPureTco rhs && isDirectlyEffectful body
  Branch bs def ->
    all (\(Pair c rhs) -> isTotalPureTco c && isDirectlyEffectful rhs) bs
      && isDirectlyEffectful def
  Fail _ -> true
  _ -> false

-- | Conservatively true when evaluating `tcoExpr` cannot throw, perform side
-- | effects, or read mutable heap state, so deferring it into `() => worker(...)`
-- | preserves exact PureScript semantics.
isTotalPureTco :: TcoExpr -> Boolean
isTotalPureTco (TcoExpr _ syn) = case syn of
  Lit lit -> all isTotalPureTco lit
  Local _ _ -> true
  Var (Qualified (Just _) _) -> true
  Accessor lhs _ -> isTotalPureTco lhs
  PrimUndefined -> true
  CtorSaturated _ _ _ _ vals -> all (isTotalPureTco <<< snd) vals
  Typed _ a -> isTotalPureTco a
  Let _ _ rhs body -> isTotalPureTco rhs && isTotalPureTco body
  Branch bs def -> all (\(Pair c r) -> isTotalPureTco c && isTotalPureTco r) bs && isTotalPureTco
    def
  PrimOp op -> case op of
    Op1 OpArrayLength a -> isTotalPureTco a
    Op1 OpBooleanNot a -> isTotalPureTco a
    Op1 OpIntBitNot a -> isTotalPureTco a
    Op1 OpIntNegate a -> isTotalPureTco a
    Op1 OpNumberNegate a -> isTotalPureTco a
    Op1 (OpIsTag _) a -> isTotalPureTco a
    Op2 OpArrayIndex _ _ -> false
    Op2 _ a b -> isTotalPureTco a && isTotalPureTco b
  _ -> false

-- | Prune top-level pure `const` declarations that are not in `exports` and
-- | not transitively referenced by any exported or side-effecting top-level
-- | statement.
pruneDeadPrivateDecls :: Array JsIdent -> Array JsStmt -> Array JsStmt
pruneDeadPrivateDecls exportList stmts =
  let
    collected = foldl collect { roots: exports, pureDefs: Map.empty } stmts
    live = closeLiveness collected.pureDefs collected.roots
  in
    Array.mapMaybe (filterTop live) stmts
  where
  exports = Set.fromFoldable exportList
  collect acc stmt = case stmt of
    JsConst bs ->
      foldl
        ( \a (Tuple id e) ->
            let
              refs = localRefsInExpr e
            in
              if isPureExpr e && not (Set.member id exports) then
                a { pureDefs = Map.insertWith Set.union id refs a.pureDefs }
              else
                a { roots = Set.insert id (Set.union a.roots refs) }
        )
        acc
        (NonEmptyArray.toArray bs)
    _ -> acc { roots = Set.union acc.roots (localRefsInStmt stmt) }

  filterTop live stmt = case stmt of
    JsConst bs ->
      let
        kept = Array.filter
          (\(Tuple id e) -> Set.member id live || not (isPureExpr e) || Set.member id exports)
          (NonEmptyArray.toArray bs)
      in
        map JsConst (NonEmptyArray.fromArray kept)
    _ -> Just stmt

optimizeModuleDecls
  :: Boolean
  -> ExtSafeMap
  -> Array JsIdent
  -> Array JsStmt
  -> { decls :: Array JsStmt, intSafe :: Map JsIdent (Set Int) }
optimizeModuleDecls devMode extSafe exports stmts
  | devMode = { decls: stmts, intSafe: Map.empty }
  | otherwise =
      let
        r = JsPass.optimizeDeclsWithExt extSafe stmts
        expSet = Set.fromFoldable exports
      in
        { decls: pruneDeadPrivateDecls exports r.stmts
        , intSafe: Map.filterKeys (\id -> Set.member id expSet) r.safeParams
        }

closeLiveness :: Map JsIdent (Set JsIdent) -> Set JsIdent -> Set JsIdent
closeLiveness pureDefs roots =
  if Map.isEmpty pureDefs then roots
  else bfs roots (Array.filter (\id -> Map.member id pureDefs) (Array.fromFoldable roots))
  where
  bfs live frontier
    | Array.null frontier = live
    | otherwise =
        let
          step st id = case Map.lookup id pureDefs of
            Nothing -> st
            Just refs ->
              foldl
                ( \s r ->
                    if Set.member r s.live then s
                    else
                      { live: Set.insert r s.live
                      , next:
                          if Map.member r pureDefs then Array.snoc s.next r else s.next
                      }
                )
                st
                refs
          res = foldl step { live, next: [] } frontier
        in
          bfs res.live res.next
