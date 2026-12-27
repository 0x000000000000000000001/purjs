-- | Whole-program binding-level tree-shaking for single-file ESM bundles
-- | (`--bundle` / `main.bundle.mjs`).
-- | Runs a link-time reachability BFS from `<Main>.main` over cached per-module
-- | `BundleBlock` metadata to drop unreachable modules, unreachable pure
-- | bindings, unused curried wrappers, and unused `$runtime` helpers.
module Purjs.Printer.BundleShake
  ( BundleReExport
  , BundleForeignExport
  , BundleBlock
  , module BundleRefs
  , assembleShakenBundle
  ) where

import Prelude

import Data.Array as Array
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Purjs.JsAst.Names (escapeModuleIdent)
import Purjs.Printer.BundleRefs (BundleStmt, buildBundleStmt) as BundleRefs
import Purjs.Printer.BundleRefs (BundleStmt)
import Purjs.Printer.Emit (indentStr)
import Purjs.Printer.Runtime (printRuntime)
import Purjs.RuntimeNames as RN
import PureScript.Backend.Optimizer.CoreFn (ModuleName(..))

type BundleReExport =
  { exported :: String
  , targetMod :: String
  , targetIdent :: String
  }

type BundleForeignExport =
  { exported :: String
  , entry :: String
  }

type BundleBlock =
  { name :: ModuleName
  , imports :: Array ModuleName
  , runtimeHelpers :: Set String
  , foreignRefs :: Array String
  , hoistedImports :: Array String
  , foreignCode :: String
  , stmts :: Array BundleStmt
  , localExports :: Array String
  , foreignExports :: Array BundleForeignExport
  , reExports :: Array BundleReExport
  }

type ShakeState =
  { liveMods :: Set String
  , liveForeign :: Set String
  , liveIdents :: Map String (Set String)
  , liveStmts :: Map String (Set Int)
  , queue :: Array (Tuple String String)
  }

type ModIndex =
  { block :: BundleBlock
  , byIdent :: Map String (Array Int)
  , foreignSet :: Set String
  , reExportMap :: Map String BundleReExport
  }

-- | Shake `blocks` from `(mainMod, "main")` and emit the self-contained bundle.
assembleShakenBundle :: ModuleName -> Array BundleBlock -> String
assembleShakenBundle (ModuleName mainMod) blocks =
  let
    idxMap = Map.fromFoldable (map buildModIndex blocks)
    shaken = bfs idxMap
      { liveMods: Set.empty
      , liveForeign: Set.empty
      , liveIdents: Map.empty
      , liveStmts: Map.empty
      , queue: [ Tuple mainMod "main" ]
      }
    liveBlocks = Array.filter (\b -> Set.member (modNameStr b.name) shaken.liveMods) blocks
    ordered = orderLiveBlocks shaken liveBlocks
    allHelpers = collectLiveHelpers shaken ordered
    runtimeBlock =
      if Set.isEmpty allHelpers then ""
      else
        "const " <> RN.runtimeNamespace <> " = (() => {\n"
          <> indentBlock 2 (stripExportKeywords (printRuntime allHelpers))
          <> "\n  return { "
          <> String.joinWith ", " (Array.fromFoldable allHelpers)
          <> " };\n})();"
    hoistedImports = Array.nub $ Array.concatMap
      (\b -> if Set.member (modNameStr b.name) shaken.liveForeign then b.hoistedImports else [])
      ordered
    modCodes = map (renderShakenBlock shaken) ordered
    mainCall = escapeModuleIdent mainMod <> ".main();"
    sections = Array.filter (_ /= "")
      ([ String.joinWith "\n" hoistedImports, runtimeBlock ] <> modCodes <> [ mainCall ])
  in
    String.joinWith "\n\n" sections <> "\n"

modNameStr :: ModuleName -> String
modNameStr (ModuleName s) = s

buildModIndex :: BundleBlock -> Tuple String ModIndex
buildModIndex block =
  let
    mn = modNameStr block.name
    addStmt ix acc st = foldl (\m id -> Map.insertWith append id [ ix ] m) acc st.idents
    byIdent =
      ( foldl (\s st -> { ix: s.ix + 1, m: addStmt s.ix s.m st }) { ix: 0, m: Map.empty }
          block.stmts
      ).m
    foreignSet = Set.fromFoldable (map _.exported block.foreignExports)
    reExportMap = Map.fromFoldable (map (\r -> Tuple r.exported r) block.reExports)
  in
    Tuple mn { block, byIdent, foreignSet, reExportMap }

bfs :: Map String ModIndex -> ShakeState -> ShakeState
bfs idxMap st = case Array.uncons st.queue of
  Nothing -> st
  Just { head: Tuple mn ident, tail } ->
    let
      st2 = touchModule idxMap mn (st { queue = tail })
    in
      case Map.lookup mn idxMap of
        Nothing -> bfs idxMap st2
        Just mi ->
          let
            seen = fromMaybe Set.empty (Map.lookup mn st2.liveIdents)
          in
            if Set.member ident seen then bfs idxMap st2
            else
              let
                st3 = st2 { liveIdents = Map.insert mn (Set.insert ident seen) st2.liveIdents }
              in
                bfs idxMap (activateIdent idxMap mn mi ident st3)

touchModule :: Map String ModIndex -> String -> ShakeState -> ShakeState
touchModule idxMap mn st
  | Set.member mn st.liveMods = st
  | otherwise =
      let
        st1 = st { liveMods = Set.insert mn st.liveMods }
      in
        case Map.lookup mn idxMap of
          Nothing -> st1
          Just mi ->
            let
              step acc ix stmt =
                if stmt.isPure then acc else activateStmt idxMap mn mi.block ix stmt acc
            in
              ( foldl (\s stmt -> { ix: s.ix + 1, acc: step s.acc s.ix stmt })
                  { ix: 0, acc: st1 }
                  mi.block.stmts
              ).acc

activateIdent :: Map String ModIndex -> String -> ModIndex -> String -> ShakeState -> ShakeState
activateIdent idxMap mn mi ident st =
  let
    st1 = case Map.lookup ident mi.byIdent of
      Nothing -> st
      Just ixs ->
        foldl
          ( \acc ix -> case Array.index mi.block.stmts ix of
              Just stmt -> activateStmt idxMap mn mi.block ix stmt acc
              Nothing -> acc
          )
          st
          ixs
    st2 = if Set.member ident mi.foreignSet then activateForeign idxMap mn mi.block st1 else st1
  in
    case Map.lookup ident mi.reExportMap of
      Just re -> st2 { queue = Array.snoc st2.queue (Tuple re.targetMod re.targetIdent) }
      Nothing -> st2

activateStmt
  :: Map String ModIndex -> String -> BundleBlock -> Int -> BundleStmt -> ShakeState -> ShakeState
activateStmt idxMap mn block ix stmt st =
  let
    cur = fromMaybe Set.empty (Map.lookup mn st.liveStmts)
  in
    if Set.member ix cur then st
    else
      let
        st1 = st { liveStmts = Map.insert mn (Set.insert ix cur) st.liveStmts }
        localPairs = map (Tuple mn) stmt.localRefs
        modPairs = map (\r -> Tuple r.mod r.ident) stmt.modRefs
        st2 = st1 { queue = st1.queue <> localPairs <> modPairs }
      in
        if stmt.usesForeign then activateForeign idxMap mn block st2 else st2

activateForeign :: Map String ModIndex -> String -> BundleBlock -> ShakeState -> ShakeState
activateForeign idxMap mn block st
  | Set.member mn st.liveForeign = st
  | otherwise =
      foldl enqueueAllExports (st { liveForeign = Set.insert mn st.liveForeign }) block.foreignRefs
      where
      enqueueAllExports acc depMn = case Map.lookup depMn idxMap of
        Nothing -> acc
        Just depMi ->
          let
            allIds =
              depMi.block.localExports
                <> map _.exported depMi.block.foreignExports
                <> map _.exported depMi.block.reExports
          in
            acc { queue = acc.queue <> map (Tuple depMn) allIds }

collectLiveHelpers :: ShakeState -> Array BundleBlock -> Set String
collectLiveHelpers shaken = foldl stepBlock Set.empty
  where
  stepBlock acc b =
    let
      kept = fromMaybe Set.empty (Map.lookup (modNameStr b.name) shaken.liveStmts)
    in
      ( foldl
          ( \s st ->
              { ix: s.ix + 1
              , h:
                  if Set.member s.ix kept then foldl (flip Set.insert) s.h st.runtimeHelpers
                  else s.h
              }
          )
          { ix: 0, h: acc }
          b.stmts
      ).h

renderShakenBlock :: ShakeState -> BundleBlock -> String
renderShakenBlock shaken b =
  let
    mn = modNameStr b.name
    modVar = escapeModuleIdent mn
    kept = fromMaybe Set.empty (Map.lookup mn shaken.liveStmts)
    liveIds = fromMaybe Set.empty (Map.lookup mn shaken.liveIdents)
    hasFgn = Set.member mn shaken.liveForeign && b.foreignCode /= ""
    foreignArr = if hasFgn then [ b.foreignCode ] else []
    bodyCodes =
      ( foldl
          ( \s st ->
              { ix: s.ix + 1
              , out: if Set.member s.ix kept then Array.snoc s.out st.code else s.out
              }
          )
          { ix: 0, out: [] }
          b.stmts
      ).out
    localRet = Array.mapMaybe
      (\s -> if Set.member s liveIds then Just (s <> ": " <> s) else Nothing)
      b.localExports
    foreignRet = if hasFgn then map _.entry b.foreignExports else []
    reRet = Array.mapMaybe
      ( \r ->
          if Set.member r.exported liveIds then
            Just (r.exported <> ": " <> escapeModuleIdent r.targetMod <> "." <> r.targetIdent)
          else Nothing
      )
      b.reExports
    retLine = "return { " <> String.joinWith ", " (localRet <> foreignRet <> reRet) <> " };"
    inner = String.joinWith "\n" (foreignArr <> bodyCodes <> [ retLine ])
  in
    "const " <> modVar <> " = (() => {\n" <> indentBlock 2 inner <> "\n})();"

orderLiveBlocks :: ShakeState -> Array BundleBlock -> Array BundleBlock
orderLiveBlocks shaken blocks =
  let
    hasExtra = Array.any
      (\b -> Set.member (modNameStr b.name) shaken.liveForeign && not (Array.null b.foreignRefs))
      blocks
  in
    if not hasExtra then blocks
    else
      let
        byName = Map.fromFoldable (map (\b -> Tuple (modNameStr b.name) b) blocks)
        visit acc mn =
          if Set.member mn acc.done then acc
          else case Map.lookup mn byName of
            Nothing -> acc
            Just b ->
              let
                extra = if Set.member mn shaken.liveForeign then b.foreignRefs else []
                deps = map modNameStr b.imports <> extra
                acc1 = acc { done = Set.insert mn acc.done }
                acc2 = foldl visit acc1 deps
              in
                acc2 { out = Array.snoc acc2.out b }
      in
        (foldl (\acc b -> visit acc (modNameStr b.name)) { done: Set.empty, out: [] } blocks).out

stripExportKeywords :: String -> String
stripExportKeywords s =
  String.joinWith "\n"
    ( map
        (\line -> if SCU.take 7 line == "export " then SCU.drop 7 line else line)
        (String.split (String.Pattern "\n") s)
    )

indentBlock :: Int -> String -> String
indentBlock n s =
  let
    pad = indentStr n
  in
    String.joinWith "\n"
      (map (\l -> if l == "" then "" else pad <> l) (String.split (String.Pattern "\n") s))
