-- | Local algebraic and statement-level peephole optimizations:
-- | 1. Exact equality negation and boolean/constant folding (never flips
-- |    `<`/`<=`/`>`/`>=` to preserve IEEE-754 `NaN` semantics).
-- | 2. Exact 32-bit split-multiply fusion:
-- |    `((x & 65535) * C | 0) + (Math.imul(x >>> 16, C & 65535) << 16) | 0`
-- |    -> `Math.imul(x, C)` (bit-exact across all 2^32 signed 32-bit integers).
-- | 3. Redundant Int32 coercion cleanup: `(x | 0)` and `(x + 0) | 0` -> `x` when
-- |    `x` is already a provably signed 32-bit integer expression.
-- | 4. Consecutive pure `.push(...)` coalescing and IEEE-754 exact `Ord` branch
-- |    merging (`if (a < b) T else if (a === b) T` -> `if (a <= b) T`).
module Purjs.JsPass.Peephole
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Int.Bits as Bits
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import Purjs.RuntimeNames as RN
import Purjs.JsPass.AstUtil
  ( isImmutablePureExpr
  , isPureExpr
  , localRefsInExpr
  , mapBlocksBottomUpWithParams
  , mapExprsBottomUp
  , mutatedVarsInStmts
  )
import Purjs.JsPass.Scope (spliceBranchClean)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run = map runTopStmt
  where
  runTopStmt stmt =
    let
      mutated = mutatedVarsInStmts [ stmt ]
      step1 = mapExprsBottomUp (peepholeExpr mutated) [ stmt ]
      step2 = mapBlocksBottomUpWithParams false (simplifyBlock mutated) step1
    in
      case step2 of
        [ s' ] -> s'
        _ -> stmt

simplifyBlock :: Set JsIdent -> Set JsIdent -> Array JsStmt -> Array JsStmt
simplifyBlock mutated scopeParams stmts =
  coalescePushes mutated (go 0 [])
  where
  len = Array.length stmts
  go ix acc
    | ix >= len = acc
    | otherwise = case Array.index stmts ix of
        Nothing -> acc
        Just stmt ->
          let
            rest = Array.drop (ix + 1) stmts
          in
            case stmt of
              JsIf (JsBool true) t _ ->
                go (ix + 1) (acc <> spliceBranchClean scopeParams acc t rest)
              JsIf (JsBool false) _ f ->
                go (ix + 1) (acc <> spliceBranchClean scopeParams acc f rest)
              _ -> go (ix + 1) (acc <> simplifyIfStmt stmt)

peepholeExpr :: Set JsIdent -> JsExpr -> JsExpr
peepholeExpr mutated = case _ of
  JsUnary op e -> simplifyUnary op e
  JsBinary op a b -> simplifyBinary mutated op a b
  JsTernary c t f -> simplifyTernary c t f
  JsRuntimeCall h [ JsCall (JsProp arr "slice") [ JsArrayVal s, JsArrayVal e ] ]
    | h == RN.fromCodePointArrayHelper ->
        JsRuntimeCall RN.fromCodePointArraySliceHelper [ arr, s, e ]
  other -> other

simplifyUnary :: JsUnaryOp -> JsExpr -> JsExpr
simplifyUnary op e = case op, e of
  JsNot, JsBool b -> JsBool (not b)
  JsNot, JsUnary JsNot inner | isBoolExpr inner -> inner
  JsNot, JsBinary JsEq a b -> JsBinary JsNotEq a b
  JsNot, JsBinary JsNotEq a b -> JsBinary JsEq a b
  _, _ -> JsUnary op e

simplifyBinary :: Set JsIdent -> JsBinaryOp -> JsExpr -> JsExpr -> JsExpr
simplifyBinary mutated op a b = case op of
  JsAnd -> case a, b of
    JsBool true, _ -> b
    JsBool false, _ -> JsBool false
    _, JsBool true | isBoolExpr a -> a
    _, JsBinary JsAnd a2 c | a == a2 && isImmutablePureExpr mutated a -> JsBinary JsAnd a c
    _, _ -> JsBinary JsAnd a b
  JsOr -> case a, b of
    JsBool true, _ -> JsBool true
    JsBool false, _ -> b
    _, JsBool false | isBoolExpr a -> a
    _, JsBinary JsOr a2 c | a == a2 && isImmutablePureExpr mutated a -> JsBinary JsOr a c
    _, _ -> JsBinary JsOr a b
  JsBitOr -> case b of
    JsInt 0 -> simplifyInt32Coerce mutated a
    _ -> JsBinary JsBitOr a b
  _ -> case a, b of
    JsInt x, JsInt y | Just bval <- evalIntCmp op x y -> JsBool bval
    _, _ -> JsBinary op a b

simplifyTernary :: JsExpr -> JsExpr -> JsExpr -> JsExpr
simplifyTernary c t f = case c of
  JsBool true -> t
  JsBool false -> f
  _ -> case t, f of
    JsBool true, JsBool false | isBoolExpr c -> c
    JsBool false, JsBool true | isBoolExpr c -> JsUnary JsNot c
    JsBool false, _ -> JsBinary JsAnd (JsUnary JsNot c) f
    _, JsBool false | isBoolExpr c -> JsBinary JsAnd c t
    JsBool true, _ | isBoolExpr c -> JsBinary JsOr c f
    _, _ -> JsTernary c t f

evalIntCmp :: JsBinaryOp -> Int -> Int -> Maybe Boolean
evalIntCmp op a b = case op of
  JsEq -> Just (a == b)
  JsNotEq -> Just (a /= b)
  JsLt -> Just (a < b)
  JsLte -> Just (a <= b)
  JsGt -> Just (a > b)
  JsGte -> Just (a >= b)
  _ -> Nothing

isBoolExpr :: JsExpr -> Boolean
isBoolExpr = case _ of
  JsBool _ -> true
  JsUnary JsNot _ -> true
  JsBinary op _ _ -> case op of
    JsEq -> true
    JsNotEq -> true
    JsLt -> true
    JsLte -> true
    JsGt -> true
    JsGte -> true
    JsInstanceOf -> true
    _ -> false
  JsComment _ e -> isBoolExpr e
  _ -> false

-- | Constant-fold `if (true/false)` and merge identical 3-way `Ord` arms:
-- | `if (a < b) T else if (a === b) T else E` -> `if (a <= b) T else E`
-- | (and `>` + `===` -> `>=`). IEEE-754 `NaN`-exact because `NaN < x`,
-- | `NaN === x`, and `NaN <= x` are all `false`.
simplifyIfStmt :: JsStmt -> Array JsStmt
simplifyIfStmt = case _ of
  JsIf (JsBinary op1 a b) t1 [ JsIf (JsBinary op2 a2 b2) t2 f2 ]
    | Just mergedOp <- mergeOrdOps op1 op2
    , a == a2 && b == b2
    , t1 == t2
    , isPureExpr a && isPureExpr b ->
        [ JsIf (JsBinary mergedOp a b) t1 f2 ]
  JsExprStmt (JsTernary cond (JsObject [ JsObjProp _ eff ]) f)
    | isPureExpr f -> [ JsIf cond [ JsExprStmt eff ] [] ]
  JsExprStmt (JsTernary cond t (JsObject [ JsObjProp _ eff ]))
    | isPureExpr t -> [ JsIf (JsUnary JsNot cond) [ JsExprStmt eff ] [] ]
  other -> [ other ]

mergeOrdOps :: JsBinaryOp -> JsBinaryOp -> Maybe JsBinaryOp
mergeOrdOps op1 op2 = case op1, op2 of
  JsLt, JsEq -> Just JsLte
  JsEq, JsLt -> Just JsLte
  JsGt, JsEq -> Just JsGte
  JsEq, JsGt -> Just JsGte
  _, _ -> Nothing

simplifyInt32Coerce :: Set JsIdent -> JsExpr -> JsExpr
simplifyInt32Coerce mutated lhs = case lhs of
  JsBinary JsAdd a (JsInt 0) | isGuaranteedInt32 a -> a
  JsBinary JsAdd (JsInt 0) b | isGuaranteedInt32 b -> b
  JsBinary JsAdd a b
    | Just imulExpr <- matchSplitMul mutated a b -> imulExpr
    | Just accImul <- matchAccSplitMul mutated a b -> accImul
  e | isGuaranteedInt32 e -> e
  _ -> JsBinary JsBitOr lhs (JsInt 0)

-- | True ONLY when `e` is guaranteed to already be a signed 32-bit integer
-- | (`-2147483648..2147483647`). Excludes `>>>` (unsigned 0..2^32-1) and variables.
isGuaranteedInt32 :: JsExpr -> Boolean
isGuaranteedInt32 = case _ of
  JsInt _ -> true
  JsUnary JsBitNot _ -> true
  JsBinary JsBitOr _ _ -> true
  JsBinary JsBitAnd _ _ -> true
  JsBinary JsBitXor _ _ -> true
  JsBinary JsShl _ _ -> true
  JsBinary JsShr _ _ -> true
  JsCall (JsProp (JsGlobal "Math") "imul") _ -> true
  JsComment _ e -> isGuaranteedInt32 e
  _ -> false

-- | Match `((x & 65535) * C | 0)` and `(Math.imul(x >>> 16, C & 65535) << 16)`
-- | in either order -> `Math.imul(x, C)`.
matchSplitMul :: Set JsIdent -> JsExpr -> JsExpr -> Maybe JsExpr
matchSplitMul mutated a b = case tryPair a b of
  Just res -> Just res
  Nothing -> tryPair b a
  where
  tryPair lo hi = do
    Tuple x c <- matchLoMul lo
    Tuple x2 cLo <- matchHiMul hi
    if x == x2 && cLo == Bits.and c 65535 && isImmutablePureExpr mutated x then
      Just (mkImul x (JsInt c))
    else Nothing

-- | Match `(acc + ((x & 65535) * C | 0) | 0) + (Math.imul(x >>> 16, C & 65535) << 16)`
-- | -> `acc + Math.imul(x, C) | 0`.
matchAccSplitMul :: Set JsIdent -> JsExpr -> JsExpr -> Maybe JsExpr
matchAccSplitMul mutated a b = case a of
  JsBinary JsBitOr (JsBinary JsAdd acc lo) (JsInt 0) ->
    case matchSplitMul mutated lo b of
      Just imulExpr -> Just (JsBinary JsBitOr (JsBinary JsAdd acc imulExpr) (JsInt 0))
      Nothing -> case matchSplitMul mutated acc b of
        Just imulExpr -> Just (JsBinary JsBitOr (JsBinary JsAdd lo imulExpr) (JsInt 0))
        Nothing -> Nothing
  _ -> Nothing

matchLoMul :: JsExpr -> Maybe (Tuple JsExpr Int)
matchLoMul = case _ of
  JsBinary JsBitOr (JsBinary JsMul lhs (JsInt c)) (JsInt 0) ->
    map (\x -> Tuple x c) (matchMask16 lhs)
  JsBinary JsBitOr (JsBinary JsMul (JsInt c) rhs) (JsInt 0) ->
    map (\x -> Tuple x c) (matchMask16 rhs)
  JsCall (JsProp (JsGlobal "Math") "imul") [ JsArrayVal lhs, JsArrayVal (JsInt c) ] ->
    map (\x -> Tuple x c) (matchMask16 lhs)
  JsCall (JsProp (JsGlobal "Math") "imul") [ JsArrayVal (JsInt c), JsArrayVal rhs ] ->
    map (\x -> Tuple x c) (matchMask16 rhs)
  _ -> Nothing

matchMask16 :: JsExpr -> Maybe JsExpr
matchMask16 = case _ of
  JsBinary JsBitAnd x (JsInt 65535) -> Just x
  JsBinary JsBitAnd (JsInt 65535) x -> Just x
  _ -> Nothing

matchHiMul :: JsExpr -> Maybe (Tuple JsExpr Int)
matchHiMul = case _ of
  JsBinary JsShl inner (JsInt 16) -> case inner of
    JsCall (JsProp (JsGlobal "Math") "imul") [ JsArrayVal lhs, JsArrayVal (JsInt cLo) ] ->
      map (\x -> Tuple x cLo) (matchShift16 lhs)
    JsCall (JsProp (JsGlobal "Math") "imul") [ JsArrayVal (JsInt cLo), JsArrayVal rhs ] ->
      map (\x -> Tuple x cLo) (matchShift16 rhs)
    JsBinary JsBitOr (JsBinary JsMul lhs (JsInt cLo)) (JsInt 0) ->
      map (\x -> Tuple x cLo) (matchShift16 lhs)
    JsBinary JsBitOr (JsBinary JsMul (JsInt cLo) rhs) (JsInt 0) ->
      map (\x -> Tuple x cLo) (matchShift16 rhs)
    _ -> Nothing
  _ -> Nothing

matchShift16 :: JsExpr -> Maybe JsExpr
matchShift16 = case _ of
  JsBinary JsZshr x (JsInt 16) -> Just x
  _ -> Nothing

mkImul :: JsExpr -> JsExpr -> JsExpr
mkImul a b = JsCall (JsProp (JsGlobal "Math") "imul") [ JsArrayVal a, JsArrayVal b ]

-- | Coalesce consecutive discarded `arr.push(e1); arr.push(e2); ...` statements
-- | into `arr.push(e1, e2, ...)` when `arr` is an unmutated local binding and
-- | all coalesced subsequent arguments are immutable pure and do not mention `arr`.
coalescePushes :: Set JsIdent -> Array JsStmt -> Array JsStmt
coalescePushes mutated stmts = go 0 []
  where
  len = Array.length stmts

  go i acc
    | i >= len = acc
    | otherwise = case Array.index stmts i of
        Nothing -> acc
        Just stmt -> case matchLocalPush mutated stmt of
          Just { arrId, args } ->
            let
              res = gatherMore arrId args (i + 1)
            in
              if res.nextIx == i + 1 then go (i + 1) (Array.snoc acc stmt)
              else
                let
                  merged = JsExprStmt
                    (JsCall (JsProp (JsVar (Qualified Nothing arrId)) "push") res.args)
                in
                  go res.nextIx (Array.snoc acc merged)
          Nothing -> go (i + 1) (Array.snoc acc stmt)

  gatherMore arrId accArgs j
    | j >= len || Array.length accArgs >= 32 = { args: accArgs, nextIx: j }
    | otherwise = case Array.index stmts j of
        Just nextStmt
          | Just { arrId: arrId2, args: moreArgs } <- matchLocalPush mutated nextStmt
          , arrId2 == arrId
          , Array.all (isSafeCoalescedArg mutated arrId) moreArgs ->
              gatherMore arrId (accArgs <> moreArgs) (j + 1)
        _ -> { args: accArgs, nextIx: j }

matchLocalPush
  :: Set JsIdent -> JsStmt -> Maybe { arrId :: JsIdent, args :: Array JsArrayElem }
matchLocalPush mutated = case _ of
  JsExprStmt (JsCall (JsProp (JsVar (Qualified Nothing arrId)) "push") args)
    | not (Set.member arrId mutated)
    , not (Array.null args) ->
        Just { arrId, args }
  _ -> Nothing

isSafeCoalescedArg :: Set JsIdent -> JsIdent -> JsArrayElem -> Boolean
isSafeCoalescedArg mutated arrId = case _ of
  JsArrayVal e ->
    isImmutablePureExpr mutated e && not (Set.member arrId (localRefsInExpr e))
  JsArraySpread _ -> false
