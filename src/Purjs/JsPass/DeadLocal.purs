-- | Dead local pure binding elimination inside function/block bodies.
-- | Drops unused pure `const` declarations (e.g. unused local curried wrappers
-- | when all calls were uncurried, or unused intermediate record snapshots) and
-- | pure no-op expression statements. Never drops module top-level bindings.
-- |
-- | Uses a worklist fixpoint across all declarations in the block so mutually
-- | recursive closures (e.g. `const go$u = ... go(...) ...; const go = ... go$u(...)`)
-- | keep every mutually reachable binding regardless of declaration order, while
-- | still eliminating unreachable pure cycles.
module Purjs.JsPass.DeadLocal
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsIdent, JsStmt(..))
import Purjs.JsPass.AstUtil
  ( isPureExpr
  , localRefsInExpr
  , localRefsInStmt
  , mapBlocksBottomUp
  )

run :: Array JsStmt -> Array JsStmt
run = mapBlocksBottomUp false elimBlock

elimBlock :: Array JsStmt -> Array JsStmt
elimBlock stmts =
  if not (Array.any isDropCandidate stmts) then stmts
  else
    let
      collected = foldl collectStmt { roots: Set.empty, pureDefs: Map.empty } stmts
      live = closeLiveness collected.pureDefs collected.roots
    in
      Array.mapMaybe (filterStmt live) stmts
  where
  isDropCandidate = case _ of
    JsConst _ -> true
    JsExprStmt _ -> true
    _ -> false

collectStmt
  :: { roots :: Set JsIdent, pureDefs :: Map JsIdent (Set JsIdent) }
  -> JsStmt
  -> { roots :: Set JsIdent, pureDefs :: Map JsIdent (Set JsIdent) }
collectStmt acc stmt = case stmt of
  JsConst bs ->
    foldl
      ( \a (Tuple id e) ->
          let
            refs = localRefsInExpr e
          in
            if isPureExpr e then
              a { pureDefs = Map.insertWith Set.union id refs a.pureDefs }
            else
              a { roots = Set.union a.roots refs }
      )
      acc
      (NonEmptyArray.toArray bs)
  JsExprStmt e | isPureExpr e -> acc
  _ -> acc { roots = Set.union acc.roots (localRefsInStmt stmt) }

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

filterStmt :: Set JsIdent -> JsStmt -> Maybe JsStmt
filterStmt live stmt = case stmt of
  JsConst bs ->
    let
      kept = Array.filter (\(Tuple id e) -> Set.member id live || not (isPureExpr e))
        (NonEmptyArray.toArray bs)
    in
      map JsConst (NonEmptyArray.fromArray kept)
  JsExprStmt e | isPureExpr e -> Nothing
  _ -> Just stmt
