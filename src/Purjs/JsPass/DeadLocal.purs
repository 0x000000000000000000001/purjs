-- | Dead local pure binding elimination inside function/block bodies.
-- | Drops unused pure `const` declarations (e.g. unused local curried wrappers
-- | when all calls were uncurried, or unused intermediate record snapshots) and
-- | pure no-op expression statements. Never drops module top-level bindings.
module Purjs.JsPass.DeadLocal
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldr)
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
      res = foldr step { used: Set.empty :: Set JsIdent, out: [] } stmts
    in
      Array.reverse res.out
  where
  isDropCandidate = case _ of
    JsConst _ -> true
    JsExprStmt _ -> true
    _ -> false

  step stmt acc = case stmt of
    JsConst bs ->
      let
        kept = foldr
          ( \(Tuple id e) a ->
              if Set.member id a.used || not (isPureExpr e) then
                { used: Set.union a.used (localRefsInExpr e)
                , items: Array.snoc a.items (Tuple id e)
                }
              else
                a
          )
          { used: acc.used, items: [] }
          (NonEmptyArray.toArray bs)
      in
        case NonEmptyArray.fromArray (Array.reverse kept.items) of
          Nothing -> { used: kept.used, out: acc.out }
          Just bs' -> { used: kept.used, out: Array.snoc acc.out (JsConst bs') }
    JsExprStmt e | isPureExpr e ->
      acc
    _ ->
      { used: Set.union acc.used (localRefsInStmt stmt)
      , out: Array.snoc acc.out stmt
      }
