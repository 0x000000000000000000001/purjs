-- | Standard PureScript Prelude primitive operator inlining for `--dev` direct
-- | codegen (matching `purs` `InlineCommonOperators` semantics for IEEE-754
-- | comparisons, Int32 bitwise-or arithmetic, and short-circuit `&&`/`||`).
module Purjs.CodeGen.DevDirect.Ops
  ( matchBoolShortCircuit
  , tryInlineOp
  ) where

import Prelude

import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types as Mu
import Purjs.CodeGen.DevDirect.Case (DevEnv)
import Purjs.CodeGen.DevDirect.SelfTco (peelAppSpine, stripTypeApps)
import Purjs.JsAst (JsBinaryOp(..), JsExpr(..), JsUnaryOp(..))

-- | Match saturated `Data.HeytingAlgebra.conj heytingAlgebraBoolean a b` or
-- | `disj heytingAlgebraBoolean a b` for stack-safe short-circuit tail calls.
matchBoolShortCircuit :: Mu.Expr -> Maybe { isAnd :: Boolean, lhs :: Mu.Expr, rhs :: Mu.Expr }
matchBoolShortCircuit expr =
  let
    Tuple hd args = peelAppSpine expr
  in
    case stripTypeApps hd, args of
      Mu.Var _ (Mu.Qualified (Just [ "Data", "HeytingAlgebra" ]) fn), [ dict, lhs, rhs ]
        | isQual [ "Data", "HeytingAlgebra" ] "heytingAlgebraBoolean" dict ->
            case fn of
              "conj" -> Just { isAnd: true, lhs, rhs }
              "disj" -> Just { isAnd: false, lhs, rhs }
              _ -> Nothing
      _, _ -> Nothing

-- | Inline saturated primitive Prelude dictionary calls directly to JS
-- | operators in O(1) without traversing PBO.
tryInlineOp
  :: (DevEnv -> Mu.Expr -> Tuple JsExpr DevEnv)
  -> DevEnv
  -> Mu.Expr
  -> Array Mu.Expr
  -> Maybe (Tuple JsExpr DevEnv)
tryInlineOp emitExpr env hd args = case hd of
  Mu.Var _ (Mu.Qualified (Just modParts) fn) -> case modParts, fn, args of
    [ "Data", "HeytingAlgebra" ], "conj", [ d, a, b ]
      | isQual [ "Data", "HeytingAlgebra" ] "heytingAlgebraBoolean" d ->
          Just (emitBin emitExpr env JsAnd a b)
    [ "Data", "HeytingAlgebra" ], "disj", [ d, a, b ]
      | isQual [ "Data", "HeytingAlgebra" ] "heytingAlgebraBoolean" d ->
          Just (emitBin emitExpr env JsOr a b)
    [ "Data", "HeytingAlgebra" ], "not", [ d, a ]
      | isQual [ "Data", "HeytingAlgebra" ] "heytingAlgebraBoolean" d ->
          Just (emitUnary emitExpr env JsNot a)
    [ "Data", "Eq" ], "eq", [ d, a, b ] | isPrimEqDict d ->
      Just (emitBin emitExpr env JsEq a b)
    [ "Data", "Eq" ], "notEq", [ d, a, b ] | isPrimEqDict d ->
      Just (emitBin emitExpr env JsNotEq a b)
    [ "Data", "Ord" ], "lessThan", [ d, a, b ] | isPrimOrdDict d ->
      Just (emitBin emitExpr env JsLt a b)
    [ "Data", "Ord" ], "lessThanOrEq", [ d, a, b ] | isPrimOrdDict d ->
      Just (emitBin emitExpr env JsLte a b)
    [ "Data", "Ord" ], "greaterThan", [ d, a, b ] | isPrimOrdDict d ->
      Just (emitBin emitExpr env JsGt a b)
    [ "Data", "Ord" ], "greaterThanOrEq", [ d, a, b ] | isPrimOrdDict d ->
      Just (emitBin emitExpr env JsGte a b)
    [ "Data", "Semigroup" ], "append", [ d, a, b ]
      | isQual [ "Data", "Semigroup" ] "semigroupString" d ->
          Just (emitBin emitExpr env JsAdd a b)
    _, _, _ -> tryInlineArith emitExpr env modParts fn args
  _ -> Nothing

tryInlineArith
  :: (DevEnv -> Mu.Expr -> Tuple JsExpr DevEnv)
  -> DevEnv
  -> Array String
  -> String
  -> Array Mu.Expr
  -> Maybe (Tuple JsExpr DevEnv)
tryInlineArith emitExpr env modParts fn args = case modParts, fn, args of
  [ "Data", "Semiring" ], "add", [ d, a, b ]
    | isQual [ "Data", "Semiring" ] "semiringInt" d ->
        Just (emitIntBin emitExpr env JsAdd a b)
    | isQual [ "Data", "Semiring" ] "semiringNumber" d ->
        Just (emitBin emitExpr env JsAdd a b)
  [ "Data", "Semiring" ], "mul", [ d, a, b ]
    | isQual [ "Data", "Semiring" ] "semiringInt" d ->
        Just (emitIntBin emitExpr env JsMul a b)
    | isQual [ "Data", "Semiring" ] "semiringNumber" d ->
        Just (emitBin emitExpr env JsMul a b)
  [ "Data", "Ring" ], "sub", [ d, a, b ]
    | isQual [ "Data", "Ring" ] "ringInt" d ->
        Just (emitIntBin emitExpr env JsSub a b)
    | isQual [ "Data", "Ring" ] "ringNumber" d ->
        Just (emitBin emitExpr env JsSub a b)
  [ "Data", "Ring" ], "negate", [ d, a ]
    | isQual [ "Data", "Ring" ] "ringInt" d ->
        let
          Tuple aJs e1 = emitExpr env a
        in
          Just (Tuple (JsBinary JsBitOr (JsUnary JsNegate aJs) (JsInt 0)) e1)
    | isQual [ "Data", "Ring" ] "ringNumber" d ->
        Just (emitUnary emitExpr env JsNegate a)
  [ "Data", "EuclideanRing" ], "div", [ d, a, b ]
    | isQual [ "Data", "EuclideanRing" ] "euclideanRingNumber" d ->
        Just (emitBin emitExpr env JsDiv a b)
  [ "Data", "Int", "Bits" ], "and", [ a, b ] -> Just (emitBin emitExpr env JsBitAnd a b)
  [ "Data", "Int", "Bits" ], "or", [ a, b ] -> Just (emitBin emitExpr env JsBitOr a b)
  [ "Data", "Int", "Bits" ], "xor", [ a, b ] -> Just (emitBin emitExpr env JsBitXor a b)
  [ "Data", "Int", "Bits" ], "shl", [ a, b ] -> Just (emitBin emitExpr env JsShl a b)
  [ "Data", "Int", "Bits" ], "shr", [ a, b ] -> Just (emitBin emitExpr env JsShr a b)
  [ "Data", "Int", "Bits" ], "zshr", [ a, b ] -> Just (emitIntBin emitExpr env JsZshr a b)
  [ "Data", "Int", "Bits" ], "complement", [ a ] -> Just (emitUnary emitExpr env JsBitNot a)
  _, _, _ -> Nothing

emitUnary
  :: (DevEnv -> Mu.Expr -> Tuple JsExpr DevEnv)
  -> DevEnv
  -> JsUnaryOp
  -> Mu.Expr
  -> Tuple JsExpr DevEnv
emitUnary emitExpr env op a =
  let
    Tuple aJs e1 = emitExpr env a
  in
    Tuple (JsUnary op aJs) e1

emitBin
  :: (DevEnv -> Mu.Expr -> Tuple JsExpr DevEnv)
  -> DevEnv
  -> JsBinaryOp
  -> Mu.Expr
  -> Mu.Expr
  -> Tuple JsExpr DevEnv
emitBin emitExpr env op a b =
  let
    Tuple aJs e1 = emitExpr env a
    Tuple bJs e2 = emitExpr e1 b
  in
    Tuple (JsBinary op aJs bJs) e2

emitIntBin
  :: (DevEnv -> Mu.Expr -> Tuple JsExpr DevEnv)
  -> DevEnv
  -> JsBinaryOp
  -> Mu.Expr
  -> Mu.Expr
  -> Tuple JsExpr DevEnv
emitIntBin emitExpr env op a b =
  let
    Tuple binJs e2 = emitBin emitExpr env op a b
  in
    Tuple (JsBinary JsBitOr binJs (JsInt 0)) e2

isQual :: Array String -> String -> Mu.Expr -> Boolean
isQual modParts name expr = case stripTypeApps expr of
  Mu.Var _ (Mu.Qualified (Just m) n) -> m == modParts && n == name
  _ -> false

isPrimEqDict :: Mu.Expr -> Boolean
isPrimEqDict expr = case stripTypeApps expr of
  Mu.Var _ (Mu.Qualified (Just [ "Data", "Eq" ]) n) ->
    n == "eqInt" || n == "eqNumber" || n == "eqString" || n == "eqChar" || n == "eqBoolean"
  _ -> false

isPrimOrdDict :: Mu.Expr -> Boolean
isPrimOrdDict expr = case stripTypeApps expr of
  Mu.Var _ (Mu.Qualified (Just [ "Data", "Ord" ]) n) ->
    n == "ordInt" || n == "ordNumber" || n == "ordString" || n == "ordChar" || n == "ordBoolean"
  _ -> false
