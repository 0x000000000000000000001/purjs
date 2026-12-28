-- | Pure JavaScript identifier, property, string, and number formatting helpers.
-- | Pure PureScript (zero regex FFI) for byte-for-byte JS/Rust/Go host parity.
module Purjs.JsAst.Names
  ( escapeIdent
  , escapeModuleIdent
  , escapeProp
  , escapeString
  , formatNumber
  , isCtorHelperName
  , isSimpleJsIdent
  , reservedNames
  ) where

import Prelude

import Data.Array as Array
import Data.Char (toCharCode)
import Data.Int (toStringAs, hexadecimal)
import Data.Maybe (Maybe(..))
import Data.Number (isFinite, isNaN)
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.String.CodeUnits as SCU

-- | True iff a `JsGenIdent` name matches `asCtorIdent (ProperName name)` from
-- | `Purjs.CodeGen.Convert` (`"$Upper..."` or `"$$$Upper..."`), never matching
-- | lowercase generated locals or hoisted callbacks like `$tf`, `$mf`, `$cmp`.
isCtorHelperName :: String -> Boolean
isCtorHelperName name =
  let
    rest =
      if SCU.take 3 name == "$$$" then SCU.drop 3 name
      else if SCU.take 1 name == "$" then SCU.drop 1 name
      else ""
  in
    case SCU.charAt 0 rest of
      Just c -> c >= 'A' && c <= 'Z'
      Nothing -> false

escapeModuleIdent :: String -> String
escapeModuleIdent mn =
  "$m$" <> String.joinWith "_" (map escapeIdent (String.split (String.Pattern ".") mn))

escapeIdent :: String -> String
escapeIdent str
  | isReservedName str = "$$" <> str
  | otherwise = escapeSpecial str

-- | O(1) first-character + length dispatch for JS reserved names (avoids both
-- | `Data.Set` binary search and 120-way linear string chains on AOT targets).
isReservedName :: String -> Boolean
isReservedName str =
  let
    len = SCU.length str
  in
    if len < 2 || len > 22 then false
    else case SCU.charAt 0 str of
      Just '$' -> str == "$runtime" || str == "$foreign"
      Just 'A' ->
        str == "AggregateError" || str == "Array" || str == "ArrayBuffer"
          || str == "AsyncFunction"
          || str == "AsyncGenerator"
          || str == "AsyncGeneratorFunction"
          || str == "Atomics"
      Just 'B' ->
        str == "BigInt" || str == "BigInt64Array" || str == "BigUint64Array" || str == "Boolean"
      Just 'D' -> str == "DataView" || str == "Date"
      Just 'E' -> str == "Error" || str == "EvalError"
      Just 'F' -> str == "Float32Array" || str == "Float64Array" || str == "Function"
      Just 'G' -> str == "Generator" || str == "GeneratorFunction"
      Just 'I' ->
        str == "Infinity" || str == "Int16Array" || str == "Int32Array"
          || str == "Int8Array"
          || str == "Intl"
      Just 'J' -> str == "JSON"
      Just 'M' -> str == "Map" || str == "Math"
      Just 'N' -> str == "NaN" || str == "Number"
      Just 'O' -> str == "Object"
      Just 'P' -> str == "Promise" || str == "Proxy"
      Just 'R' ->
        str == "RangeError" || str == "ReferenceError" || str == "Reflect" || str == "RegExp"
      Just 'S' ->
        str == "Set" || str == "SharedArrayBuffer" || str == "String"
          || str == "Symbol"
          || str == "SyntaxError"
      Just 'T' -> str == "TypeError"
      Just 'U' ->
        str == "URIError" || str == "Uint16Array" || str == "Uint32Array"
          || str == "Uint8Array"
          || str == "Uint8ClampedArray"
      Just 'W' -> str == "WeakMap" || str == "WeakSet" || str == "WebAssembly"
      Just 'a' -> str == "abstract" || str == "arguments" || str == "await"
      Just 'b' -> str == "boolean" || str == "break" || str == "byte"
      Just 'c' ->
        str == "case" || str == "catch" || str == "char" || str == "class"
          || str == "const"
          || str == "continue"
      Just 'd' ->
        str == "debugger" || str == "default" || str == "delete"
          || str == "do"
          || str == "double"
      Just 'e' ->
        str == "else" || str == "enum" || str == "eval" || str == "export" || str == "extends"
      Just 'f' ->
        str == "false" || str == "final" || str == "finally"
          || str == "float"
          || str == "for"
          || str == "function"
      Just 'g' -> str == "get" || str == "globalThis" || str == "goto"
      Just 'i' ->
        str == "if" || str == "implements" || str == "import" || str == "in"
          || str == "instanceof"
          || str == "int"
          || str == "interface"
      Just 'l' -> str == "let" || str == "long"
      Just 'n' -> str == "native" || str == "new" || str == "null"
      Just 'p' -> str == "package" || str == "private" || str == "protected" || str == "public"
      Just 'r' -> str == "return"
      Just 's' ->
        str == "set" || str == "short" || str == "static"
          || str == "super"
          || str == "switch"
          || str == "synchronized"
      Just 't' ->
        str == "this" || str == "throw" || str == "throws" || str == "transient"
          || str == "true"
          || str == "try"
          || str == "typeof"
      Just 'u' -> str == "undefined"
      Just 'v' -> str == "var" || str == "void" || str == "volatile"
      Just 'w' -> str == "while" || str == "with"
      Just 'y' -> str == "yield"
      _ -> false

escapeSpecial :: String -> String
escapeSpecial str
  | isSimpleJsIdent str = str
  | otherwise =
      let
        chars = SCU.toCharArray str
      in
        case Array.uncons chars of
          Nothing -> "$$empty"
          Just { head, tail } ->
            escapeStart head <> String.joinWith "" (map escapePart tail)
      where
      escapeStart c
        | isAsciiIdentStart c = SCU.singleton c
        | otherwise = escapeChar c

      escapePart c
        | isAsciiIdentPart c = SCU.singleton c
        | otherwise = escapeChar c

      escapeChar c = case c of
        '\'' -> "$p"
        '.' -> "$d"
        '-' -> "$m"
        _ -> "$x" <> toStringAs hexadecimal (toCharCode c)

isAsciiIdentStart :: Char -> Boolean
isAsciiIdentStart c =
  let
    code = toCharCode c
  in
    (code >= 65 && code <= 90)
      || (code >= 97 && code <= 122)
      || code == 95
      || code == 36

isAsciiIdentPart :: Char -> Boolean
isAsciiIdentPart c =
  let
    code = toCharCode c
  in
    isAsciiIdentStart c || (code >= 48 && code <= 57)

isSimpleJsIdent :: String -> Boolean
isSimpleJsIdent s = case SCU.charAt 0 s of
  Just c0 | isAsciiIdentStart c0 -> SCU.countPrefix isAsciiIdentPart s == SCU.length s
  _ -> false

-- | Returns Nothing if property can be accessed with dot notation (`a.prop`),
-- | or Just a quoted JS string literal if bracket notation (`a["prop"]`) is needed.
escapeProp :: String -> Maybe String
escapeProp prop
  | isSimpleJsIdent prop = Nothing
  | otherwise = Just (escapeString prop)

isCleanJsStringChar :: Char -> Boolean
isCleanJsStringChar c =
  let
    code = toCharCode c
  in
    code >= 32 && c /= '\\' && c /= '"' && code /= 0x2028 && code /= 0x2029
      && (code < 0xD800 || code > 0xDFFF)

-- | Encode a PureScript string as an exact double-quoted JS string literal.
escapeString :: String -> String
escapeString str
  | SCU.countPrefix isCleanJsStringChar str == SCU.length str = "\"" <> str <> "\""
  | otherwise =
      "\"" <> String.joinWith "" (map escapeUnit (SCU.toCharArray str)) <> "\""
      where
      escapeUnit c =
        let
          code = toCharCode c
        in
          case c of
            '\\' -> "\\\\"
            '"' -> "\\\""
            '\n' -> "\\n"
            '\r' -> "\\r"
            '\t' -> "\\t"
            _
              | code == 8 -> "\\b"
              | code == 12 -> "\\f"
              | code < 32 || code == 0x2028 || code == 0x2029 || (code >= 0xD800 && code <= 0xDFFF) ->
                  "\\u" <> padHex4 (toStringAs hexadecimal code)
              | otherwise -> SCU.singleton c

      padHex4 h =
        case SCU.length h of
          0 -> "0000"
          1 -> "000" <> h
          2 -> "00" <> h
          3 -> "0" <> h
          _ -> h

-- | Format an IEEE-754 Number preserving NaN, Infinity, -Infinity, and -0.
formatNumber :: Number -> String
formatNumber n
  | isNaN n = "NaN"
  | not (isFinite n) = if n < 0.0 then "-Infinity" else "Infinity"
  | n == 0.0 && (1.0 / n) < 0.0 = "-0.0"
  | otherwise = show n

reservedNames :: Set String
reservedNames = Set.fromFoldable
  [ "$runtime"
  , "$foreign"
  , "AggregateError"
  , "Array"
  , "ArrayBuffer"
  , "AsyncFunction"
  , "AsyncGenerator"
  , "AsyncGeneratorFunction"
  , "Atomics"
  , "BigInt"
  , "BigInt64Array"
  , "BigUint64Array"
  , "Boolean"
  , "DataView"
  , "Date"
  , "Error"
  , "EvalError"
  , "Float32Array"
  , "Float64Array"
  , "Function"
  , "Generator"
  , "GeneratorFunction"
  , "Infinity"
  , "Int16Array"
  , "Int32Array"
  , "Int8Array"
  , "Intl"
  , "JSON"
  , "Map"
  , "Math"
  , "NaN"
  , "Number"
  , "Object"
  , "Promise"
  , "Proxy"
  , "RangeError"
  , "ReferenceError"
  , "Reflect"
  , "RegExp"
  , "Set"
  , "SharedArrayBuffer"
  , "String"
  , "Symbol"
  , "SyntaxError"
  , "TypeError"
  , "URIError"
  , "Uint16Array"
  , "Uint32Array"
  , "Uint8Array"
  , "Uint8ClampedArray"
  , "WeakMap"
  , "WeakSet"
  , "WebAssembly"
  , "abstract"
  , "arguments"
  , "await"
  , "boolean"
  , "break"
  , "byte"
  , "case"
  , "catch"
  , "char"
  , "class"
  , "const"
  , "continue"
  , "debugger"
  , "default"
  , "delete"
  , "do"
  , "double"
  , "else"
  , "enum"
  , "eval"
  , "export"
  , "extends"
  , "false"
  , "final"
  , "finally"
  , "float"
  , "for"
  , "function"
  , "get"
  , "globalThis"
  , "goto"
  , "if"
  , "implements"
  , "import"
  , "in"
  , "instanceof"
  , "int"
  , "interface"
  , "let"
  , "long"
  , "native"
  , "new"
  , "null"
  , "package"
  , "private"
  , "protected"
  , "public"
  , "return"
  , "set"
  , "short"
  , "static"
  , "super"
  , "switch"
  , "synchronized"
  , "this"
  , "throw"
  , "throws"
  , "transient"
  , "true"
  , "try"
  , "typeof"
  , "undefined"
  , "var"
  , "void"
  , "volatile"
  , "while"
  , "with"
  , "yield"
  ]
