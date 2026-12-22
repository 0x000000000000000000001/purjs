-- | Fast pure-string ES2022+ printer, shared runtime emitter, and ESM entrypoints.
-- | Zero external pretty-printer dependencies for native Rust/Go host compilation.
module Purjs.Printer
  ( printModule
  , printModuleWithSourceMap
  , printRuntime
  , printEntrypoint
  , printBundle
  , printBundleFromBlocks
  , processBundleModule
  , BundleModuleInput
  , BundleBlock
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.String.Pattern (Pattern(..))
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsModule
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  , identToString
  )
import Purjs.JsAst.Names (escapeIdent, escapeModuleIdent, escapeProp, escapeString, formatNumber)
import Purjs.RuntimeNames as RN
import Purjs.SourceMap (BindingSpans, SourceMapping, buildSourceMapJson)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

type BundleModuleInput =
  { jsModule :: JsModule
  , foreignSource :: Maybe String
  }

type BundleBlock =
  { name :: ModuleName
  , imports :: Array ModuleName
  , runtimeHelpers :: Set String
  , foreignRefs :: Array String
  , hoistedImports :: Array String
  , code :: String
  }

-- | Shared runtime inspired by purescript-iris/compiler-backend/javascript/src/runtime.js.
printRuntime :: Set String -> String
printRuntime helpers =
  let
    need h = Set.isEmpty helpers || Set.member h helpers
    parts = Array.catMaybes
      [ if need RN.bindingHelper then Just runtimeBinding else Nothing
      , if need RN.intDivHelper then Just runtimeIntDiv else Nothing
      , if need RN.intModHelper then Just runtimeIntMod else Nothing
      , if need RN.failHelper then Just runtimeFail else Nothing
      ]
  in
    String.joinWith "\n\n" parts <> "\n"

runtimeBinding :: String
runtimeBinding = String.joinWith "\n"
  [ "export function binding(name, initialize) {"
  , "  let state = 0;"
  , "  let value;"
  , "  return () => {"
  , "    if (state === 2) return value;"
  , "    if (state === 1) {"
  , "      throw new ReferenceError(`${name} was needed before it finished initializing`);"
  , "    }"
  , "    state = 1;"
  , "    value = initialize();"
  , "    state = 2;"
  , "    return value;"
  , "  };"
  , "}"
  ]

runtimeIntDiv :: String
runtimeIntDiv = String.joinWith "\n"
  [ "export function intDiv(x, y) {"
  , "  if (y === 0) return 0;"
  , "  return (y > 0 ? Math.floor(x / y) : -Math.floor(x / -y)) | 0;"
  , "}"
  ]

runtimeIntMod :: String
runtimeIntMod = String.joinWith "\n"
  [ "export function intMod(x, y) {"
  , "  if (y === 0) return 0;"
  , "  const yy = Math.abs(y);"
  , "  return (((x % yy) + yy) % yy) | 0;"
  , "}"
  ]

runtimeFail :: String
runtimeFail = String.joinWith "\n"
  [ "export function fail() {"
  , "  throw new Error(\"Failed pattern match\");"
  , "}"
  ]

-- | Emit modular ESM file (`output/<Module>/index.js`) alongside a Source Map v3
-- | JSON file (`output/<Module>/index.js.map`) mapping generated declarations back
-- | to the original `.purs` source lines and names.
printModuleWithSourceMap
  :: { sourceFile :: String, bindingSpans :: BindingSpans }
  -> JsModule
  -> { code :: String, sourceMap :: String }
printModuleWithSourceMap smCfg mod =
  let
    headerLines = moduleHeaderLines mod
    allBodyStmts = mod.ctors <> mod.decls
    footerLines = moduleFooterLines mod
    bodyStartLine =
      if Array.null headerLines then 0
      else Array.length headerLines + 1
    bodyAcc = Array.foldl (stepStmt bodyStartLine) { line: bodyStartLine, stmts: [], mappings: [] }
      allBodyStmts
    sections = Array.filter (not <<< Array.null)
      [ headerLines
      , bodyAcc.stmts
      , footerLines
      ]
    baseCode = String.joinWith "\n\n" (map (String.joinWith "\n") sections)
    code = baseCode <> "\n//# sourceMappingURL=index.js.map\n"
    totalLines = Array.length (String.split (Pattern "\n") code)
    sourceMap = buildSourceMapJson "index.js" smCfg.sourceFile totalLines bodyAcc.mappings
  in
    { code, sourceMap }
  where
  stepStmt _ acc stmt =
    let
      rendered = printStmt 0 stmt
      lineCount = Array.length (String.split (Pattern "\n") rendered)
      newMappings = case stmtPrimaryIdent stmt of
        Just ident@(Ident rawName) -> case Map.lookup ident smCfg.bindingSpans of
          Just pos ->
            map
              ( \offset ->
                  { genLine: acc.line + offset
                  , genCol: 0
                  , origLine: pos.line
                  , origCol: pos.column
                  , name: Just rawName
                  } :: SourceMapping
              )
              (Array.range 0 (lineCount - 1))
          Nothing -> []
        Nothing -> []
    in
      { line: acc.line + lineCount
      , stmts: Array.snoc acc.stmts rendered
      , mappings: acc.mappings <> newMappings
      }

stmtPrimaryIdent :: JsStmt -> Maybe Ident
stmtPrimaryIdent = case _ of
  JsConst bs -> case NonEmptyArray.head bs of
    Tuple (JsUserIdent id) _ -> Just id
    Tuple (JsSuffixedIdent id _) _ -> Just id
    _ -> Nothing
  JsLet bs -> case NonEmptyArray.head bs of
    Tuple (JsUserIdent id) _ -> Just id
    Tuple (JsSuffixedIdent id _) _ -> Just id
    _ -> Nothing
  _ -> Nothing

moduleHeaderLines :: JsModule -> Array String
moduleHeaderLines mod =
  let
    runtimeImport =
      if mod.usesRuntime then
        [ "import * as " <> RN.runtimeNamespace <> " from \"../" <> RN.runtimeModuleFile <> "\";" ]
      else []
    depImports =
      map
        ( \(ModuleName mn) ->
            "import * as " <> escapeModuleIdent mn <> " from \"../" <> mn <> "/index.js\";"
        )
        mod.imports
    foreignImport =
      if mod.hasForeign then
        [ "import * as " <> RN.foreignNamespace <> " from \"./foreign.js\";" ]
      else []
  in
    runtimeImport <> depImports <> foreignImport

moduleFooterLines :: JsModule -> Array String
moduleFooterLines mod =
  let
    localExportLine =
      if Array.null mod.localExports then []
      else
        [ "export { " <> String.joinWith ", " (map identToString mod.localExports) <> " };" ]
    foreignExportLine =
      if Array.null mod.foreignExports then []
      else
        let
          items = Array.concatMap
            ( \(Ident raw) ->
                let
                  esc = escapeIdent raw
                in
                  if esc == raw then [ raw ]
                  else if raw == "default" then [ "default as " <> esc ]
                  else [ raw, raw <> " as " <> esc ]
            )
            mod.foreignExports
        in
          [ "export { " <> String.joinWith ", " items <> " } from \"./foreign.js\";" ]
    reExportLines =
      let
        grouped = groupReExports mod.reExports
      in
        map
          ( \{ mod: ModuleName mn, idents } ->
              let
                names = map (\(Ident r) -> escapeIdent r) idents
              in
                "export { " <> String.joinWith ", " names <> " } from \"../" <> mn <> "/index.js\";"
          )
          grouped
  in
    localExportLine <> foreignExportLine <> reExportLines

-- | Emit modular ESM file (`output/<Module>/index.js`).
printModule :: JsModule -> String
printModule mod =
  let
    headerLines = moduleHeaderLines mod
    bodyStmts = map (printStmt 0) (mod.ctors <> mod.decls)
    footerLines = moduleFooterLines mod
    sections = Array.filter (not <<< Array.null)
      [ headerLines
      , bodyStmts
      , footerLines
      ]
  in
    String.joinWith "\n\n" (map (String.joinWith "\n") sections) <> "\n"

groupReExports
  :: Array { mod :: ModuleName, ident :: Ident }
  -> Array { mod :: ModuleName, idents :: Array Ident }
groupReExports items =
  Array.foldl insert [] items
  where
  insert acc item =
    case Array.findIndex (\g -> g.mod == item.mod) acc of
      Nothing -> Array.snoc acc { mod: item.mod, idents: [ item.ident ] }
      Just ix ->
        case Array.modifyAt ix (\g -> g { idents = Array.snoc g.idents item.ident }) acc of
          Nothing -> acc
          Just acc' -> acc'

-- | Modular runnable ESM entrypoint (`output/<Main>/main.mjs`).
printEntrypoint :: String -> String
printEntrypoint _ =
  "import { main } from \"./index.js\";\nmain();\n"

-- | Single-file self-contained ESM bundle (`output/<Main>/main.bundle.mjs`).
-- | Hoists external imports from foreign `.js` modules, embeds `$runtime` once,
-- | wraps each module cleanly in topological order, and invokes `main()`.
printBundle :: ModuleName -> Array BundleModuleInput -> String
printBundle mainMod mods =
  printBundleFromBlocks mainMod (map processBundleModule mods)

-- | Assemble a self-contained ESM bundle from pre-rendered per-module blocks
-- | (used by both fresh builds and modular incremental cache hits).
printBundleFromBlocks :: ModuleName -> Array BundleBlock -> String
printBundleFromBlocks (ModuleName mainMod) blocks =
  let
    allHelpers = Array.foldl (\acc b -> Set.union acc b.runtimeHelpers) Set.empty blocks
    runtimeBlock =
      if Set.isEmpty allHelpers then ""
      else
        "const " <> RN.runtimeNamespace <> " = (() => {\n"
          <> indentBlock 2 (stripExportKeywords (printRuntime allHelpers))
          <> "\n  return { "
          <> String.joinWith ", " (Array.fromFoldable allHelpers)
          <> " };\n})();"
    ordered = orderBundleBlocks blocks
    hoistedImports = Array.nub (Array.concatMap _.hoistedImports ordered)
    modBlocks = map _.code ordered
    mainCall = escapeModuleIdent mainMod <> ".main();"
    sections = Array.filter (_ /= "")
      ( [ String.joinWith "\n" hoistedImports
        , runtimeBlock
        ]
          <> modBlocks
          <> [ mainCall ]
      )
  in
    String.joinWith "\n\n" sections <> "\n"

processBundleModule :: BundleModuleInput -> BundleBlock
processBundleModule { jsModule: mod, foreignSource } =
  let
    ModuleName mn = mod.name
    modVar = escapeModuleIdent mn
    foreignParsed = case foreignSource of
      Just src | mod.hasForeign -> transformForeignForBundle modVar mod.foreignExports src
      _ -> { hoistedImports: [], body: "" }
    foreignRefs = case foreignSource of
      Just src -> Array.mapMaybe parseFromRelativeModule (String.split (Pattern "\n") src)
      Nothing -> []
    foreignBlock =
      if foreignParsed.body == "" then []
      else
        [ "const " <> RN.foreignNamespace <> " = (() => {\n" <> indentBlock 2 foreignParsed.body <>
            "\n})();"
        ]
    bodyStmts = map (printStmt 0) (mod.ctors <> mod.decls)
    returnEntries =
      map (\id -> let s = identToString id in s <> ": " <> s) mod.localExports
        <> Array.concatMap
          ( \(Ident raw) ->
              let
                esc = escapeIdent raw
                access = RN.foreignNamespace <> accessProp raw
                rawEntry = formatObjKey raw <> ": " <> access
              in
                if esc == raw then [ rawEntry ]
                else [ rawEntry, esc <> ": " <> access ]
          )
          mod.foreignExports
        <> map
          ( \{ mod: ModuleName reMn, ident: Ident raw } ->
              let
                esc = escapeIdent raw
              in
                esc <> ": " <> escapeModuleIdent reMn <> "." <> esc
          )
          mod.reExports
    retLine = "return { " <> String.joinWith ", " returnEntries <> " };"
    inner = String.joinWith "\n" (foreignBlock <> bodyStmts <> [ retLine ])
    code = "const " <> modVar <> " = (() => {\n" <> indentBlock 2 inner <> "\n})();"
  in
    { name: mod.name
    , imports: mod.imports
    , runtimeHelpers: mod.runtimeHelpers
    , foreignRefs
    , hoistedImports: foreignParsed.hoistedImports
    , code
    }

-- | Lightweight ESM -> IIFE rewriter for standard PureScript `foreign.js` files.
-- | Hoists static external `import ... from "..."` lines to bundle top with
-- | module-scoped aliases (preventing identifier collisions across FFI files)
-- | and converts `export const/let/var/function` and `export { ... }` into an
-- | IIFE return object.
transformForeignForBundle
  :: String
  -> Array Ident
  -> String
  -> { hoistedImports :: Array String, body :: String }
transformForeignForBundle modVar expectedExports src =
  let
    rawLines = joinMultilineImports (String.split (Pattern "\n") src)
    step acc rawLine =
      let
        trimmed = String.trim rawLine
      in
        if SCU.take 7 trimmed == "import " then
          case parseRelativeModuleImport trimmed of
            Just localDecl -> acc { body = Array.snoc acc.body localDecl }
            Nothing ->
              let
                idx = acc.impIdx
              in
                case rewriteExternalImport modVar idx trimmed of
                  Just { hoisted, local } ->
                    acc
                      { impIdx = idx + 1
                      , imports = Array.snoc acc.imports hoisted
                      , body = Array.snoc acc.body local
                      }
                  Nothing ->
                    acc { imports = Array.snoc acc.imports rawLine }
        else if SCU.take 13 trimmed == "export const " then
          let
            rest = SCU.drop 13 trimmed
            name = takeIdentName rest
          in
            acc
              { body = Array.snoc acc.body ("const " <> rest)
              , exports =
                  if name /= "" then Array.snoc acc.exports { local: name, exported: name }
                  else acc.exports
              }
        else if SCU.take 11 trimmed == "export var " then
          let
            rest = SCU.drop 11 trimmed
            name = takeIdentName rest
          in
            acc
              { body = Array.snoc acc.body ("var " <> rest)
              , exports =
                  if name /= "" then Array.snoc acc.exports { local: name, exported: name }
                  else acc.exports
              }
        else if SCU.take 11 trimmed == "export let " then
          let
            rest = SCU.drop 11 trimmed
            name = takeIdentName rest
          in
            acc
              { body = Array.snoc acc.body ("let " <> rest)
              , exports =
                  if name /= "" then Array.snoc acc.exports { local: name, exported: name }
                  else acc.exports
              }
        else if SCU.take 16 trimmed == "export function " then
          let
            rest = SCU.drop 16 trimmed
            name = takeIdentName rest
          in
            acc
              { body = Array.snoc acc.body ("function " <> rest)
              , exports =
                  if name /= "" then Array.snoc acc.exports { local: name, exported: name }
                  else acc.exports
              }
        else if SCU.take 8 trimmed == "export {" then
          let
            pairs = parseExportBraces trimmed
            rewritten = case parseFromRelativeModule trimmed of
              Just targetMod ->
                let
                  tVar = escapeModuleIdent targetMod
                in
                  map (\p -> { local: tVar <> accessProp p.local, exported: p.exported }) pairs
              Nothing -> pairs
          in
            acc { exports = acc.exports <> rewritten }
        else
          acc { body = Array.snoc acc.body rawLine }
    res = Array.foldl step { impIdx: 0, imports: [], body: [], exports: [] } rawLines
    exportPairs =
      if Array.null res.exports then
        map (\(Ident raw) -> { local: raw, exported: raw }) expectedExports
      else
        res.exports
    retProps = map (\p -> formatObjKey p.exported <> ": " <> p.local) exportPairs
    bodyStr = String.joinWith "\n"
      (res.body <> [ "return { " <> String.joinWith ", " retProps <> " };" ])
  in
    { hoistedImports: res.imports, body: bodyStr }

joinMultilineImports :: Array String -> Array String
joinMultilineImports lines =
  let
    res = Array.foldl step { pending: Nothing, out: [] } lines
  in
    case res.pending of
      Nothing -> res.out
      Just p -> Array.snoc res.out p
  where
  isCompleteImport s =
    String.contains (Pattern " from ") s
      || SCU.take 8 s == "import \""
      || SCU.take 8 s == "import '"
  step acc rawLine = case acc.pending of
    Just prev ->
      let
        joined = prev <> " " <> String.trim rawLine
      in
        if isCompleteImport joined then
          { pending: Nothing, out: Array.snoc acc.out joined }
        else
          { pending: Just joined, out: acc.out }
    Nothing ->
      let
        trimmed = String.trim rawLine
      in
        if SCU.take 7 trimmed == "import " && not (isCompleteImport trimmed) then
          { pending: Just trimmed, out: acc.out }
        else
          { pending: Nothing, out: Array.snoc acc.out rawLine }

-- | Rewrite an external `import ... from "<spec>"` to a collision-free top-level
-- | alias plus a local destructuring binding inside the module's `$foreign` IIFE.
rewriteExternalImport
  :: String -> Int -> String -> Maybe { hoisted :: String, local :: String }
rewriteExternalImport modVar idx line = do
  fromIdx <- String.lastIndexOf (Pattern " from ") line
  let
    clause = String.trim (SCU.drop 7 (SCU.take fromIdx line))
    specWithSemi = String.trim (SCU.drop (fromIdx + 6) line)
    spec =
      if SCU.takeRight 1 specWithSemi == ";" then specWithSemi
      else specWithSemi <> ";"
    alias = "$imp$" <> modVar <> "$" <> show idx
  if SCU.take 5 clause == "* as " then
    let
      localName = String.trim (SCU.drop 5 clause)
    in
      if localName == "" then Nothing
      else Just
        { hoisted: "import * as " <> alias <> " from " <> spec
        , local: "const " <> localName <> " = " <> alias <> ";"
        }
  else if SCU.take 1 clause == "{" then
    let
      pairs = parseExportBraces clause
      bindings = map
        ( \p ->
            if p.local == p.exported then p.local
            else formatObjKey p.local <> ": " <> p.exported
        )
        pairs
    in
      if Array.null bindings then Nothing
      else Just
        { hoisted: "import * as " <> alias <> " from " <> spec
        , local: "const { " <> String.joinWith ", " bindings <> " } = " <> alias <> ";"
        }
  else case String.indexOf (Pattern ",") clause of
    Just commaIdx ->
      let
        defName = String.trim (SCU.take commaIdx clause)
        rest = String.trim (SCU.drop (commaIdx + 1) clause)
        defAlias = alias <> "$d"
        nsAlias = alias <> "$n"
      in
        if defName == "" then Nothing
        else if SCU.take 1 rest == "{" then
          let
            pairs = parseExportBraces rest
            bindings = map
              ( \p ->
                  if p.local == p.exported then p.local
                  else formatObjKey p.local <> ": " <> p.exported
              )
              pairs
          in
            Just
              { hoisted: "import " <> defAlias <> ", * as " <> nsAlias <> " from " <> spec
              , local: "const " <> defName <> " = " <> defAlias <> "; const { "
                  <> String.joinWith ", " bindings
                  <> " } = "
                  <> nsAlias
                  <> ";"
              }
        else Nothing
    Nothing ->
      if clause == "" then Nothing
      else Just
        { hoisted: "import " <> alias <> " from " <> spec
        , local: "const " <> clause <> " = " <> alias <> ";"
        }

takeIdentName :: String -> String
takeIdentName s =
  let
    chars = SCU.toCharArray s
    valid c =
      let
        sc = SCU.singleton c
      in
        sc /= " " && sc /= "=" && sc /= "(" && sc /= ";" && sc /= "\t" && sc /= "\r"
  in
    SCU.fromCharArray (Array.takeWhile valid chars)

parseExportBraces :: String -> Array { local :: String, exported :: String }
parseExportBraces line =
  case String.indexOf (Pattern "{") line, String.indexOf (Pattern "}") line of
    Just i, Just j | j > i ->
      let
        inner = SCU.slice (i + 1) j line
        parts = map String.trim (String.split (Pattern ",") inner)
      in
        Array.mapMaybe parseOne parts
    _, _ -> []
  where
  parseOne p
    | p == "" = Nothing
    | otherwise = case String.indexOf (Pattern " as ") p of
        Just idx ->
          Just
            { local: String.trim (SCU.take idx p)
            , exported: String.trim (SCU.drop (idx + 4) p)
            }
        Nothing -> Just { local: p, exported: p }

-- | Extract target PureScript module name from `... from "../Mod/index.js"` or `'../Mod/index.js'`.
parseFromRelativeModule :: String -> Maybe String
parseFromRelativeModule line =
  matchQuote "\"" line # case _ of
    Just m -> Just m
    Nothing -> matchQuote "'" line
  where
  matchQuote q s =
    let
      prefix = "from " <> q <> "../"
      suffix = "/index.js" <> q
    in
      case String.indexOf (Pattern prefix) s of
        Nothing -> Nothing
        Just idx ->
          let
            rest = SCU.drop (idx + SCU.length prefix) s
          in
            case String.indexOf (Pattern suffix) rest of
              Just end | end > 0 -> Just (SCU.take end rest)
              _ -> Nothing

-- | Rewrite `import * as X from "../Mod/index.js"` or `import { a, b as c } from "../Mod/index.js"`
-- | into a local bundle binding referencing `$m$Mod`.
parseRelativeModuleImport :: String -> Maybe String
parseRelativeModuleImport line = do
  targetMod <- parseFromRelativeModule line
  let modVar = escapeModuleIdent targetMod
  if SCU.take 12 line == "import * as " then
    let
      rest = String.trim (SCU.drop 12 line)
      alias = takeIdentName rest
    in
      if alias /= "" then Just ("const " <> alias <> " = " <> modVar <> ";")
      else Nothing
  else if SCU.take 8 line == "import {" then
    let
      pairs = parseExportBraces line
      bindings = map
        ( \p ->
            if p.local == p.exported then p.local else formatObjKey p.local <> ": " <> p.exported
        )
        pairs
    in
      if Array.null bindings then Nothing
      else Just ("const { " <> String.joinWith ", " bindings <> " } = " <> modVar <> ";")
  else
    Nothing

-- | Ensure any module referenced via `../<Mod>/index.js` inside another module's
-- | `foreign.js` is emitted before the referencing module in `main.bundle.mjs`.
orderBundleBlocks :: Array BundleBlock -> Array BundleBlock
orderBundleBlocks blocks =
  let
    hasExtra = Array.any (not <<< Array.null <<< _.foreignRefs) blocks
  in
    if not hasExtra then blocks
    else
      let
        byName = map (\b -> Tuple (case b.name of ModuleName n -> n) b) blocks
        lookupMod mn = map (\(Tuple _ v) -> v) (Array.find (\(Tuple k _) -> k == mn) byName)
        visit acc mn =
          if Set.member mn acc.done then acc
          else case lookupMod mn of
            Nothing -> acc
            Just b ->
              let
                deps = map (\(ModuleName n) -> n) b.imports <> b.foreignRefs
                acc1 = acc { done = Set.insert mn acc.done }
                acc2 = Array.foldl visit acc1 deps
              in
                acc2 { out = Array.snoc acc2.out b }
      in
        (Array.foldl (\acc (Tuple mn _) -> visit acc mn) { done: Set.empty, out: [] } byName).out

stripExportKeywords :: String -> String
stripExportKeywords s =
  String.joinWith "\n"
    ( map
        (\line -> if SCU.take 7 line == "export " then SCU.drop 7 line else line)
        (String.split (Pattern "\n") s)
    )

indentStr :: Int -> String
indentStr n = String.joinWith "" (Array.replicate n " ")

indentBlock :: Int -> String -> String
indentBlock n s =
  let
    pad = indentStr n
  in
    String.joinWith "\n"
      (map (\l -> if l == "" then "" else pad <> l) (String.split (Pattern "\n") s))

printStmt :: Int -> JsStmt -> String
printStmt ind =
  let
    pad = indentStr ind
  in
    case _ of
      JsConst bs ->
        let
          items = map (\(Tuple id e) -> identToString id <> " = " <> printExpr ind 0 e)
            (NonEmptyArray.toArray bs)
        in
          pad <> "const " <> String.joinWith ", " items <> ";"
      JsLet bs ->
        let
          items = map
            ( \(Tuple id mb) -> case mb of
                Nothing -> identToString id
                Just e -> identToString id <> " = " <> printExpr ind 0 e
            )
            (NonEmptyArray.toArray bs)
        in
          pad <> "let " <> String.joinWith ", " items <> ";"
      JsExprStmt e ->
        let
          rendered = printExpr ind 0 e
          needsParens = SCU.take 1 rendered == "{"
        in
          pad <> (if needsParens then "(" <> rendered <> ")" else rendered) <> ";"
      JsReturn Nothing ->
        pad <> "return;"
      JsReturn (Just e) ->
        pad <> "return " <> printExpr ind 0 e <> ";"
      JsIf cond thenStmts elseStmts ->
        let
          header = pad <> "if (" <> printExpr ind 0 cond <> ") {\n"
          thenBody = String.joinWith "\n" (map (printStmt (ind + 2)) thenStmts)
          closeThen = "\n" <> pad <> "}"
        in
          if Array.null elseStmts then
            header <> thenBody <> closeThen
          else
            case elseStmts of
              [ nested@(JsIf _ _ _) ] ->
                header <> thenBody <> closeThen <> " else " <> SCU.drop ind (printStmt ind nested)
              _ ->
                header <> thenBody <> closeThen <> " else {\n"
                  <> String.joinWith "\n" (map (printStmt (ind + 2)) elseStmts)
                  <> "\n"
                  <> pad
                  <> "}"
      JsWhile cond body ->
        pad <> "while (" <> printExpr ind 0 cond <> ") {\n"
          <> String.joinWith "\n" (map (printStmt (ind + 2)) body)
          <> "\n"
          <> pad
          <> "}"
      JsFor r ->
        let
          initPart =
            "let " <> identToString r.initIdent <> " = " <> printExpr ind 0 r.initExpr
              <> case r.endIdent of
                Nothing -> ""
                Just (Tuple endId endExpr) ->
                  ", " <> identToString endId <> " = " <> printExpr ind 0 endExpr
        in
          pad <> "for (" <> initPart <> "; " <> printExpr ind 0 r.cond <> "; "
            <> printExpr ind 0 r.step
            <> ") {\n"
            <> String.joinWith "\n" (map (printStmt (ind + 2)) r.body)
            <> "\n"
            <> pad
            <> "}"
      JsForIn r ->
        pad <> "for (const " <> identToString r.keyIdent <> " in " <> printExpr ind 0 r.objExpr
          <> ") {\n"
          <> String.joinWith "\n" (map (printStmt (ind + 2)) r.body)
          <> "\n"
          <> pad
          <> "}"
      JsContinue ->
        pad <> "continue;"
      JsBreak ->
        pad <> "break;"

-- | Precedence levels (higher binds tighter).
-- | 0: seq/top, 1: assign/arrow/ternary, 2: ||, 3: &&, 4: |, 5: ^, 6: &,
-- | 7: ==/!=, 8: </<=/>/>=, 9: <</>>/>>>, 10: +/-, 11: */ / / %, 12: unary, 13: call/member, 14: atom
printExpr :: Int -> Int -> JsExpr -> String
printExpr ind minPrec = case _ of
  JsVar (Qualified Nothing id) -> identToString id
  JsVar (Qualified (Just (ModuleName mn)) id) -> escapeModuleIdent mn <> "." <> identToString id
  JsForeignVar (Ident raw) -> RN.foreignNamespace <> accessProp raw
  JsRuntimeCall helper args ->
    let
      s = RN.runtimeNamespace <> "." <> helper <> "("
        <> String.joinWith ", " (map (printExpr ind 0) args)
        <> ")"
    in
      wrapPrec minPrec 13 s
  JsGlobal name -> name
  JsInt n ->
    if n < 0 then wrapPrec minPrec 12 (show n) else show n
  JsNumber n ->
    let
      s = formatNumber n
    in
      if SCU.take 1 s == "-" then wrapPrec minPrec 12 s else s
  JsString str -> escapeString str
  JsBool true -> "true"
  JsBool false -> "false"
  JsNull -> "null"
  JsUndefined -> "undefined"
  JsArray elems ->
    "[" <> String.joinWith ", " (map (printArrayElem ind) elems) <> "]"
  JsObject elems ->
    if Array.null elems then "{}"
    else "{ " <> String.joinWith ", " (map (printObjElem ind) elems) <> " }"
  JsProp obj prop ->
    let
      lhs = case obj of
        JsInt _ -> "(" <> printExpr ind 0 obj <> ")"
        JsNumber _ -> "(" <> printExpr ind 0 obj <> ")"
        _ -> printExpr ind 13 obj
    in
      wrapPrec minPrec 13 (lhs <> accessProp prop)
  JsIndex obj ix ->
    wrapPrec minPrec 13 (printExpr ind 13 obj <> "[" <> printExpr ind 0 ix <> "]")
  JsCall fn args ->
    let
      fnStr = case fn of
        JsArrow _ _ -> "(" <> printExpr ind 0 fn <> ")"
        _ -> printExpr ind 13 fn
    in
      wrapPrec minPrec 13
        (fnStr <> "(" <> String.joinWith ", " (map (printArrayElem ind) args) <> ")")
  JsNew fn args ->
    wrapPrec minPrec 13
      ( "new " <> printExpr ind 13 fn <> "(" <> String.joinWith ", " (map (printArrayElem ind) args)
          <> ")"
      )
  JsArrow params body ->
    let
      paramStr = "(" <> String.joinWith ", " (map identToString params) <> ")"
      rendered = case body of
        [ JsReturn (Just e) ] ->
          let
            eStr = printExpr ind 1 e
            wrapped = if needsArrowBodyParens e then "(" <> eStr <> ")" else eStr
          in
            paramStr <> " => " <> wrapped
        [] ->
          paramStr <> " => {}"
        _ ->
          paramStr <> " => {\n"
            <> String.joinWith "\n" (map (printStmt (ind + 2)) body)
            <> "\n"
            <> indentStr ind
            <> "}"
    in
      wrapPrec minPrec 1 rendered
  JsUnary op e ->
    let
      prefix = case op of
        JsNot -> "!"
        JsBitNot -> "~"
        JsNegate -> "-"
        JsPlus -> "+"
        JsDelete -> "delete "
        JsTypeof -> "typeof "
        JsVoid -> "void "
      operand = printExpr ind 12 e
      -- Avoid `--x` or `++x` ambiguity when negating a negative literal/unary.
      sep =
        if
          (op == JsNegate && SCU.take 1 operand == "-")
            || (op == JsPlus && SCU.take 1 operand == "+") then " "
        else ""
    in
      wrapPrec minPrec 12 (prefix <> sep <> operand)
  JsBinary op a b ->
    let
      p = binPrec op
      lhs = printExpr ind p a
      rhs = printExpr ind (p + 1) b
    in
      wrapPrec minPrec p (lhs <> " " <> binSymbol op <> " " <> rhs)
  JsTernary c t f ->
    wrapPrec minPrec 1
      (printExpr ind 2 c <> " ? " <> printExpr ind 1 t <> " : " <> printExpr ind 1 f)
  JsAssign lhs rhs ->
    wrapPrec minPrec 1 (printExpr ind 13 lhs <> " = " <> printExpr ind 1 rhs)
  JsSeq es ->
    "(" <> String.joinWith ", " (map (printExpr ind 1) es) <> ")"
  JsPure e ->
    "/*#__PURE__*/ " <> printExpr ind minPrec e
  JsComment label e ->
    printExpr ind minPrec e <> " /* " <> label <> " */"

needsArrowBodyParens :: JsExpr -> Boolean
needsArrowBodyParens = case _ of
  JsObject _ -> true
  JsPure e -> needsArrowBodyParens e
  JsComment _ e -> needsArrowBodyParens e
  _ -> false

printArrayElem :: Int -> JsArrayElem -> String
printArrayElem ind = case _ of
  JsArrayVal e -> printExpr ind 0 e
  JsArraySpread e -> "..." <> printExpr ind 0 e

printObjElem :: Int -> JsObjElem -> String
printObjElem ind = case _ of
  JsObjSpread e -> "..." <> printExpr ind 0 e
  JsObjProp k e -> case e of
    JsVar (Qualified Nothing id) | identToString id == k && escapeProp k == Nothing ->
      k
    _ ->
      formatObjKey k <> ": " <> printExpr ind 0 e

formatObjKey :: String -> String
formatObjKey k = case escapeProp k of
  Nothing -> k
  Just q -> q

accessProp :: String -> String
accessProp prop = case escapeProp prop of
  Nothing -> "." <> prop
  Just q -> "[" <> q <> "]"

wrapPrec :: Int -> Int -> String -> String
wrapPrec minPrec actual s
  | actual < minPrec = "(" <> s <> ")"
  | otherwise = s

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
  JsShl -> "<<"
  JsShr -> ">>"
  JsZshr -> ">>>"
  JsAdd -> "+"
  JsSub -> "-"
  JsMul -> "*"
  JsDiv -> "/"
  JsRem -> "%"
