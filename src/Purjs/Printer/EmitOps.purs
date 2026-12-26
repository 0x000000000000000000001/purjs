-- | Operator precedence, syntax predicates, and property key helpers for
-- | `Purjs.Printer.Emit`.
module Purjs.Printer.EmitOps
  ( accessProp
  , binPrec
  , binSymbol
  , formatObjKey
  , indentStr
  , intrinsicToExpr
  , needsArrowBodyParens
  , startsWithBrace
  , startsWithMinus
  , startsWithPlus
  , unaryPrefix
  ) where

import Prelude

import Data.Array as Array
import Data.Maybe (Maybe(..))
import Data.String as String
import Data.String.CodeUnits as SCU
import Purjs.JsAst (JsArrayElem(..), JsBinaryOp(..), JsExpr(..), JsIntrinsicOp(..), JsUnaryOp(..))
import Purjs.JsAst.Names (escapeProp, formatNumber)

pad64 :: String
pad64 = "                                                                "

indentStr :: Int -> String
indentStr n
  | n <= 0 = ""
  | n <= 64 = SCU.take n pad64
  | otherwise = String.joinWith "" (Array.replicate n " ")

formatObjKey :: String -> String
formatObjKey "__proto__" = "[\"__proto__\"]"
formatObjKey k = case escapeProp k of
  Nothing -> k
  Just q -> q

accessProp :: String -> String
accessProp prop = case escapeProp prop of
  Nothing -> "." <> prop
  Just q -> "[" <> q <> "]"

intrinsicToExpr :: JsIntrinsicOp -> Array JsExpr -> JsExpr
intrinsicToExpr op args = case op, args of
  JsStrCharAt, [ s, idx ] -> JsCall (JsProp s "charAt") [ JsArrayVal idx ]
  JsCharToCode, [ c ] -> JsCall (JsProp c "charCodeAt") [ JsArrayVal (JsInt 0) ]
  JsStrCharCodeAt, [ s, idx ] -> JsCall (JsProp s "charCodeAt") [ JsArrayVal idx ]
  _, _ -> JsUndefined

needsArrowBodyParens :: JsExpr -> Boolean
needsArrowBodyParens = case _ of
  JsObject _ -> true
  JsPure e -> needsArrowBodyParens e
  JsComment _ e -> needsArrowBodyParens e
  _ -> false

startsWithBrace :: Int -> JsExpr -> Boolean
startsWithBrace minPrec = case _ of
  JsObject _ -> true
  JsProp obj _ -> 13 >= minPrec && case obj of
    JsInt _ -> false
    JsNumber _ -> false
    _ -> startsWithBrace 13 obj
  JsIndex obj _ -> 13 >= minPrec && startsWithBrace 13 obj
  JsCall fn _ -> 13 >= minPrec && case fn of
    JsArrow _ _ -> false
    _ -> startsWithBrace 13 fn
  JsBinary op a _ ->
    let
      p = binPrec op
    in
      p >= minPrec && startsWithBrace p a
  JsTernary c _ _ -> 1 >= minPrec && startsWithBrace 2 c
  JsAssign lhs _ -> 1 >= minPrec && startsWithBrace 13 lhs
  JsIntrinsic op args -> startsWithBrace minPrec (intrinsicToExpr op args)
  JsComment _ e -> startsWithBrace minPrec e
  _ -> false

startsWithMinus :: JsExpr -> Boolean
startsWithMinus = case _ of
  JsUnary JsNegate _ -> true
  JsInt n -> n < 0
  JsNumber n -> SCU.take 1 (formatNumber n) == "-"
  JsComment _ e -> startsWithMinus e
  _ -> false

startsWithPlus :: JsExpr -> Boolean
startsWithPlus = case _ of
  JsUnary JsPlus _ -> true
  JsComment _ e -> startsWithPlus e
  _ -> false

binPrec :: JsBinaryOp -> Int
binPrec = case _ of
  JsOr -> 2
  JsAnd -> 3
  JsBitOr -> 4
  JsBitXor -> 5
  JsBitAnd -> 6
  JsEq -> 7
  JsNotEq -> 7
  JsLt -> 8
  JsLte -> 8
  JsGt -> 8
  JsGte -> 8
  JsInstanceOf -> 8
  JsShl -> 9
  JsShr -> 9
  JsZshr -> 9
  JsAdd -> 10
  JsSub -> 10
  JsMul -> 11
  JsDiv -> 11
  JsRem -> 11

binSymbol :: JsBinaryOp -> String
binSymbol = case _ of
  JsOr -> "||"
  JsAnd -> "&&"
  JsBitOr -> "|"
  JsBitXor -> "^"
  JsBitAnd -> "&"
  JsEq -> "==="
  JsNotEq -> "!=="
  JsLt -> "<"
  JsLte -> "<="
  JsGt -> ">"
  JsGte -> ">="
  JsInstanceOf -> "instanceof"
  JsShl -> "<<"
  JsShr -> ">>"
  JsZshr -> ">>>"
  JsAdd -> "+"
  JsSub -> "-"
  JsMul -> "*"
  JsDiv -> "/"
  JsRem -> "%"

unaryPrefix :: JsUnaryOp -> String
unaryPrefix = case _ of
  JsNot -> "!"
  JsBitNot -> "~"
  JsNegate -> "-"
  JsPlus -> "+"
  JsDelete -> "delete "
  JsTypeof -> "typeof "
  JsVoid -> "void "
