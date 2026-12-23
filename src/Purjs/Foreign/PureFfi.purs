-- | Conservative syntactic analyzer for pure curried JavaScript FFI wrappers.
-- | Extracts projection (`p0 => ... => p_i`), forwarding application
-- | (`p0 => ... => p_f(p_a0)...(p_am)`), and empty-object application
-- | (`p0 => ... => p_f({})`) rules from `foreign.js` modules that contain no
-- | top-level side effects, allowing `Purjs.TastPass.Simplify` to eliminate
-- | identity/wrapper FFI shims generically without hardcoded module names.
module Purjs.Foreign.PureFfi
  ( PureFfiRule(..)
  , PureFfiMap
  , extractPureFfiRules
  , hashPureFfiRules
  ) where

import Prelude

import Data.Array as A
import Data.Char (toCharCode)
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Newtype (unwrap)
import Data.Set as Set
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Purjs.Foreign.Contracts (sha256Hex)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName, Qualified(..))

data PureFfiRule
  = FfiProj { arity :: Int, index :: Int }
  | FfiApply { arity :: Int, fnIndex :: Int, argIndices :: Array Int }
  | FfiApplyEmptyObj { arity :: Int, fnIndex :: Int }

derive instance Eq PureFfiRule

type PureFfiMap = Map (Qualified Ident) PureFfiRule

extractPureFfiRules :: Map ModuleName String -> PureFfiMap
extractPureFfiRules foreignMap =
  foldl addModule Map.empty
    (Map.toUnfoldable foreignMap :: Array (Tuple ModuleName String))
  where
  addModule acc (Tuple mn src) = case stripComments src of
    Nothing -> acc
    Just cleaned ->
      let
        stmts = splitTopStatements cleaned
      in
        if not (A.all isPureTopStatement stmts) then acc
        else foldl (addExport mn) acc stmts

  addExport mn acc stmt = case parseExportConst stmt of
    Nothing -> acc
    Just (Tuple name rhs) -> case parsePureRule rhs of
      Nothing -> acc
      Just rule -> Map.insert (Qualified (Just mn) (Ident name)) rule acc

hashPureFfiRules :: PureFfiMap -> String
hashPureFfiRules rules
  | Map.isEmpty rules = "none"
  | otherwise =
      let
        entries = Map.toUnfoldable rules :: Array (Tuple (Qualified Ident) PureFfiRule)
        lines_ = map renderEntry entries
      in
        sha256Hex (String.joinWith "\n" (A.sort lines_))
      where
      renderEntry (Tuple (Qualified mbMn (Ident id)) rule) =
        let
          mnStr = case mbMn of
            Just mn -> unwrap mn
            Nothing -> ""
        in
          mnStr <> "." <> id <> "=" <> renderRule rule

      renderRule = case _ of
        FfiProj r -> "P:" <> show r.arity <> ":" <> show r.index
        FfiApply r ->
          "A:" <> show r.arity <> ":" <> show r.fnIndex <> ":"
            <> String.joinWith "," (map show r.argIndices)
        FfiApplyEmptyObj r -> "E:" <> show r.arity <> ":" <> show r.fnIndex

-- | Strip JS line (`//`) and block (`/* ... */`) comments while preserving
-- | string/template literals. Returns `Nothing` on unterminated block comments.
stripComments :: String -> Maybe String
stripComments src = go 0 (SCU.length src) []
  where
  go i len acc
    | i >= len = Just (String.joinWith "" acc)
    | otherwise = case SCU.charAt i src of
        Nothing -> Just (String.joinWith "" acc)
        Just c
          | c == '"' || c == '\'' || c == '`' ->
              let
                endIx = scanQuoted src (i + 1) len c
              in
                go endIx len (A.snoc acc (SCU.slice i endIx src))
          | c == '/' && SCU.charAt (i + 1) src == Just '/' ->
              go (scanLineEnd src (i + 2) len) len (A.snoc acc " ")
          | c == '/' && SCU.charAt (i + 1) src == Just '*' ->
              case scanBlockEnd src (i + 2) len of
                Nothing -> Nothing
                Just nextIx -> go nextIx len (A.snoc acc " ")
          | otherwise ->
              let
                endIx = scanPlain src (i + 1) len
              in
                go endIx len (A.snoc acc (SCU.slice i endIx src))

scanQuoted :: String -> Int -> Int -> Char -> Int
scanQuoted src i len quote
  | i >= len = len
  | otherwise = case SCU.charAt i src of
      Nothing -> len
      Just '\\' -> scanQuoted src (i + 2) len quote
      Just c | c == quote -> i + 1
      _ -> scanQuoted src (i + 1) len quote

scanLineEnd :: String -> Int -> Int -> Int
scanLineEnd src i len
  | i >= len = len
  | SCU.charAt i src == Just '\n' = i + 1
  | otherwise = scanLineEnd src (i + 1) len

scanBlockEnd :: String -> Int -> Int -> Maybe Int
scanBlockEnd src i len
  | i + 1 >= len = Nothing
  | SCU.charAt i src == Just '*' && SCU.charAt (i + 1) src == Just '/' = Just (i + 2)
  | otherwise = scanBlockEnd src (i + 1) len

scanPlain :: String -> Int -> Int -> Int
scanPlain src i len
  | i >= len = len
  | otherwise = case SCU.charAt i src of
      Just '"' -> i
      Just '\'' -> i
      Just '`' -> i
      Just '/' -> i
      _ -> scanPlain src (i + 1) len

-- | Split source into top-level statements at `;` or closing `}` at depth 0.
splitTopStatements :: String -> Array String
splitTopStatements src = go 0 0 0 (SCU.length src) []
  where
  go start i depth len acc
    | i >= len =
        let
          tail_ = String.trim (SCU.slice start len src)
        in
          if tail_ == "" then acc else A.snoc acc tail_
    | otherwise = case SCU.charAt i src of
        Nothing -> acc
        Just c
          | c == '"' || c == '\'' || c == '`' ->
              go start (scanQuoted src (i + 1) len c) depth len acc
          | c == '{' || c == '(' || c == '[' ->
              go start (i + 1) (depth + 1) len acc
          | c == '}' || c == ')' || c == ']' ->
              let
                d' = max 0 (depth - 1)
              in
                if c == '}' && d' == 0 then
                  let
                    piece = String.trim (SCU.slice start (i + 1) src)
                    acc' = if piece == "" then acc else A.snoc acc piece
                  in
                    go (i + 1) (i + 1) 0 len acc'
                else
                  go start (i + 1) d' len acc
          | c == ';' && depth == 0 ->
              let
                piece = String.trim (SCU.slice start i src)
                acc' = if piece == "" then acc else A.snoc acc piece
              in
                go (i + 1) (i + 1) 0 len acc'
          | otherwise ->
              go start (i + 1) depth len acc

-- | Require every top-level statement in the module to be side-effect-free:
-- | imports, pure function declarations, re-exports, or `export const` bound
-- | to an arrow function or primitive literal.
isPureTopStatement :: String -> Boolean
isPureTopStatement s
  | hasPrefix "import " s = true
  | hasPrefix "export function " s = true
  | hasPrefix "function " s = true
  | hasPrefix "export {" s = true
  | Just (Tuple _ rhs) <- parseExportConst s =
      isArrowExpr rhs || isSimpleLiteral rhs
  | otherwise = false

isArrowExpr :: String -> Boolean
isArrowExpr s = String.contains (String.Pattern "=>") s

isSimpleLiteral :: String -> Boolean
isSimpleLiteral s =
  let
    t = String.trim s
  in
    t == "true" || t == "false" || t == "null" || t == "undefined"
      || isAllDigits t
      || isJsIdent t

isAllDigits :: String -> Boolean
isAllDigits s =
  let
    len = SCU.length s
  in
    len > 0 && go 0 len
  where
  go i len
    | i >= len = true
    | otherwise = case SCU.charAt i s of
        Just c ->
          let
            code = toCharCode c
          in
            code >= 48 && code <= 57 && go (i + 1) len
        Nothing -> false

parseExportConst :: String -> Maybe (Tuple String String)
parseExportConst s = do
  rest <- stripPrefix "export const " s
  eqIx <- SCU.indexOf (String.Pattern "=") rest
  let
    name = String.trim (SCU.take eqIx rest)
    rhs = String.trim (SCU.drop (eqIx + 1) rest)
  if isJsIdent name && rhs /= "" then Just (Tuple name rhs)
  else Nothing

parsePureRule :: String -> Maybe PureFfiRule
parsePureRule rhs = do
  Tuple params body <- peelArrows rhs []
  let arity = A.length params
  if arity < 1 || Set.size (Set.fromFoldable params) /= arity then Nothing
  else parseBody params arity (String.trim body)

peelArrows :: String -> Array String -> Maybe (Tuple (Array String) String)
peelArrows expr acc = case SCU.indexOf (String.Pattern "=>") expr of
  Nothing ->
    if A.null acc then Nothing else Just (Tuple acc expr)
  Just ix ->
    let
      rawParam = String.trim (SCU.take ix expr)
      rest = String.trim (SCU.drop (ix + 2) expr)
    in
      case unwrapSingleParam rawParam of
        Nothing ->
          if A.null acc then Nothing else Just (Tuple acc expr)
        Just p -> peelArrows rest (A.snoc acc p)

unwrapSingleParam :: String -> Maybe String
unwrapSingleParam s =
  let
    inner =
      if SCU.take 1 s == "(" && SCU.takeRight 1 s == ")" then
        String.trim (SCU.slice 1 (SCU.length s - 1) s)
      else s
  in
    if isJsIdent inner then Just inner else Nothing

parseBody :: Array String -> Int -> String -> Maybe PureFfiRule
parseBody params arity body
  | Just idx <- A.elemIndex body params =
      Just (FfiProj { arity, index: idx })
  | otherwise = do
      openIx <- SCU.indexOf (String.Pattern "(") body
      let fnName = String.trim (SCU.take openIx body)
      fnIdx <- A.elemIndex fnName params
      let callChain = String.trim (SCU.drop openIx body)
      if callChain == "({})" then
        Just (FfiApplyEmptyObj { arity, fnIndex: fnIdx })
      else do
        argNames <- parseCurriedArgGroups callChain []
        argIdxs <- traverseIndex argNames params
        let allUsed = A.cons fnIdx argIdxs
        if A.null argIdxs || Set.size (Set.fromFoldable allUsed) /= A.length allUsed then
          Nothing
        else
          Just (FfiApply { arity, fnIndex: fnIdx, argIndices: argIdxs })

parseCurriedArgGroups :: String -> Array String -> Maybe (Array String)
parseCurriedArgGroups s acc
  | s == "" = Just acc
  | SCU.take 1 s /= "(" = Nothing
  | otherwise = do
      closeIx <- SCU.indexOf (String.Pattern ")") s
      let
        arg = String.trim (SCU.slice 1 closeIx s)
        rest = String.trim (SCU.drop (closeIx + 1) s)
      if isJsIdent arg then parseCurriedArgGroups rest (A.snoc acc arg)
      else Nothing

traverseIndex :: Array String -> Array String -> Maybe (Array Int)
traverseIndex names params = go 0 []
  where
  go i acc = case A.index names i of
    Nothing -> Just acc
    Just n -> case A.elemIndex n params of
      Nothing -> Nothing
      Just idx -> go (i + 1) (A.snoc acc idx)

isJsIdent :: String -> Boolean
isJsIdent s =
  let
    len = SCU.length s
  in
    len > 0 && case SCU.charAt 0 s of
      Just c0 -> isIdentStart c0 && go 1 len
      Nothing -> false
  where
  go i len
    | i >= len = true
    | otherwise = case SCU.charAt i s of
        Just c -> isIdentPart c && go (i + 1) len
        Nothing -> false

isIdentStart :: Char -> Boolean
isIdentStart c =
  let
    n = toCharCode c
  in
    (n >= 65 && n <= 90) || (n >= 97 && n <= 122) || c == '_' || c == '$'

isIdentPart :: Char -> Boolean
isIdentPart c =
  let
    n = toCharCode c
  in
    isIdentStart c || (n >= 48 && n <= 57)

hasPrefix :: String -> String -> Boolean
hasPrefix p s = SCU.take (SCU.length p) s == p

stripPrefix :: String -> String -> Maybe String
stripPrefix p s =
  let
    plen = SCU.length p
  in
    if SCU.take plen s == p then Just (SCU.drop plen s) else Nothing
