-- | Lower consecutive pure literal-equality `if` chains (>= 4 distinct arms on
-- | the same pure scrutinee, e.g. ADT `.tag === K`, enum `x === K`, or string
-- | dispatch `c === " "`) into native ES `switch` jump tables.
-- | Preserves exact control flow: skips any arm containing an unlabeled `break`
-- | so enclosing loop breaks are never hijacked by `switch`.
module Purjs.JsPass.SwitchLower
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsBinaryOp(..), JsExpr(..), JsStmt(..))
import Purjs.JsPass.AstUtil
  ( endsWithControlTransfer
  , hasUnlabeledBreak
  , mapBlocksBottomUp
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

minSwitchArms :: Int
minSwitchArms = 4

data SwitchKey
  = KeyInt Int
  | KeyStr String

derive instance Eq SwitchKey
derive instance Ord SwitchKey

run :: Array JsStmt -> Array JsStmt
run = mapBlocksBottomUp false lowerBlock

lowerBlock :: Array JsStmt -> Array JsStmt
lowerBlock stmts = go 0 []
  where
  len = Array.length stmts

  go ix acc
    | ix >= len = acc
    | otherwise = case Array.index stmts ix of
        Nothing -> acc
        Just stmt -> case tryLowerElseIfChain stmt of
          Just sw -> go (ix + 1) (Array.snoc acc sw)
          Nothing -> case tryLowerSeqIfs stmts ix of
            Just { nextIx, sw } -> go nextIx (Array.snoc acc sw)
            Nothing -> go (ix + 1) (Array.snoc acc stmt)

-- | Match `if (scrut === K1) ... else if (scrut === K2) ... else ...`.
tryLowerElseIfChain :: JsStmt -> Maybe JsStmt
tryLowerElseIfChain = case _ of
  JsIf cond t f | not (Array.null f), Just arm0 <- matchEqArm cond ->
    let
      res = collectElseIf arm0.scrut arm0.key
        (Set.singleton arm0.key)
        [ Tuple arm0.keyExpr (ensureBreak t) ]
        (not (hasUnlabeledBreak t))
        f
    in
      if res.ok && Array.length res.cases >= minSwitchArms then
        Just (JsSwitch arm0.scrut res.cases res.def)
      else Nothing
  _ -> Nothing

collectElseIf
  :: JsExpr
  -> SwitchKey
  -> Set SwitchKey
  -> Array (Tuple JsExpr (Array JsStmt))
  -> Boolean
  -> Array JsStmt
  -> { ok :: Boolean, cases :: Array (Tuple JsExpr (Array JsStmt)), def :: Array JsStmt }
collectElseIf scrut kind seen cases ok elseStmts
  | not ok = { ok: false, cases, def: [] }
  | otherwise = case elseStmts of
      [ JsIf c t f ]
        | Just arm <- matchEqArm c
        , arm.scrut == scrut
        , sameKeyKind kind arm.key
        , not (Set.member arm.key seen)
        , not (hasUnlabeledBreak t) ->
            let
              seen' = Set.insert arm.key seen
              cases' = Array.snoc cases (Tuple arm.keyExpr (ensureBreak t))
            in
              if Array.null f then { ok: true, cases: cases', def: [] }
              else collectElseIf scrut kind seen' cases' true f
      _ ->
        if hasUnlabeledBreak elseStmts then { ok: false, cases, def: [] }
        else { ok: true, cases, def: elseStmts }

-- | Match >= 4 consecutive terminating `if (scrut === Ki) { ... return/continue/fail; }`
-- | statements (with an optional final `if (scrut === Kn) { ... } else { ... }`).
tryLowerSeqIfs :: Array JsStmt -> Int -> Maybe { nextIx :: Int, sw :: JsStmt }
tryLowerSeqIfs stmts startIx = case Array.index stmts startIx of
  Just (JsIf cond t [])
    | endsWithControlTransfer t
    , not (hasUnlabeledBreak t)
    , Just arm0 <- matchEqArm cond ->
        let
          res = gatherSeq arm0.scrut arm0.key (Set.singleton arm0.key)
            [ Tuple arm0.keyExpr t ]
            (startIx + 1)
        in
          if Array.length res.cases >= minSwitchArms then
            Just { nextIx: res.nextIx, sw: JsSwitch arm0.scrut res.cases res.def }
          else Nothing
  _ -> Nothing
  where
  len = Array.length stmts

  gatherSeq scrut kind seen cases ix
    | ix >= len = { nextIx: ix, cases, def: [] }
    | otherwise = case Array.index stmts ix of
        Just (JsIf c t [])
          | endsWithControlTransfer t
          , not (hasUnlabeledBreak t)
          , Just arm <- matchEqArm c
          , arm.scrut == scrut
          , sameKeyKind kind arm.key
          , not (Set.member arm.key seen) ->
              gatherSeq scrut kind (Set.insert arm.key seen)
                (Array.snoc cases (Tuple arm.keyExpr t))
                (ix + 1)
        Just (JsIf c t f)
          | not (Array.null f)
          , not (hasUnlabeledBreak t)
          , Just arm <- matchEqArm c
          , arm.scrut == scrut
          , sameKeyKind kind arm.key
          , not (Set.member arm.key seen) ->
              let
                tailRes = collectElseIf scrut kind (Set.insert arm.key seen)
                  (Array.snoc cases (Tuple arm.keyExpr (ensureBreak t)))
                  true
                  f
              in
                if tailRes.ok then { nextIx: ix + 1, cases: tailRes.cases, def: tailRes.def }
                else { nextIx: ix, cases, def: [] }
        _ -> { nextIx: ix, cases, def: [] }

ensureBreak :: Array JsStmt -> Array JsStmt
ensureBreak body =
  if endsWithControlTransfer body then body else Array.snoc body JsBreak

sameKeyKind :: SwitchKey -> SwitchKey -> Boolean
sameKeyKind a b = case a, b of
  KeyInt _, KeyInt _ -> true
  KeyStr _, KeyStr _ -> true
  _, _ -> false

matchEqArm :: JsExpr -> Maybe { scrut :: JsExpr, key :: SwitchKey, keyExpr :: JsExpr }
matchEqArm = case _ of
  JsBinary JsEq lhs rhs
    | isSwitchScrut lhs, Just key <- extractSwitchKey rhs ->
        Just { scrut: lhs, key, keyExpr: rhs }
    | isSwitchScrut rhs, Just key <- extractSwitchKey lhs ->
        Just { scrut: rhs, key, keyExpr: lhs }
  _ -> Nothing

isSwitchScrut :: JsExpr -> Boolean
isSwitchScrut = case _ of
  JsVar (Qualified Nothing _) -> true
  JsProp (JsVar (Qualified Nothing _)) _ -> true
  _ -> false

extractSwitchKey :: JsExpr -> Maybe SwitchKey
extractSwitchKey = case _ of
  JsInt n -> Just (KeyInt n)
  JsComment _ (JsInt n) -> Just (KeyInt n)
  JsString s -> Just (KeyStr s)
  _ -> Nothing
