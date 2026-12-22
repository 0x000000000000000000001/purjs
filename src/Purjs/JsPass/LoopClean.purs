-- | Loop and control-flow cleanup:
-- | 1. Strips unreachable statements following an unconditional return, continue,
-- |    break, or exhaustive if/else return (e.g. dead trailing `$runtime.fail()`).
-- | 2. Strips redundant trailing `continue;` at the end of `while` / `for` bodies.
module Purjs.JsPass.LoopClean
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..))
import Purjs.JsAst (JsStmt(..))
import Purjs.JsPass.AstUtil (endsWithControlTransfer, mapBlocksBottomUp)

run :: Array JsStmt -> Array JsStmt
run = mapBlocksBottomUp false cleanBlock

cleanBlock :: Array JsStmt -> Array JsStmt
cleanBlock stmts =
  let
    pruned = trimDeadAfterTransfer stmts
  in
    map cleanLoopStmt pruned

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
