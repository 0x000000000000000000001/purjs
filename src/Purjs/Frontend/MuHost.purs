-- | Host services and native acceleration facade used by the embedded Mu frontend.
module Purjs.Frontend.MuHost
  ( muHost
  , module FsExports
  , module DagExports
  , module PerfExports
  ) where

import Data.Maybe (Maybe(..))
import Mu.Api (MuHost, MuPerfOps)
import Purjs.Frontend.MuHost.Dag (parMap) as DagExports
import Purjs.Frontend.MuHost.Dag as Dag
import Purjs.Frontend.MuHost.Fs
  ( FastSpagoResult
  , MuLock
  , expandGlobs
  , fileExists
  , hasCorefnOutput
  , mkdirAll
  , newMuLock
  , printErrLine
  , printLine
  , readTextFile
  , saveFastSpagoScope
  , tryFastSpagoScope
  , withMuLock
  , writeTextFile
  ) as FsExports
import Purjs.Frontend.MuHost.Fs as Fs
import Purjs.Frontend.MuHost.Pack as Pack
import Purjs.Frontend.MuHost.Perf (newPtrMemo) as PerfExports
import Purjs.Frontend.MuHost.Perf as Perf

-- | Go/JS-accelerated `MuPerfOps` owned by `purjs` (zero FFI dependency inside `mu`).
-- | Explicit lambda wrappers preserve `gopurs` closure arity wrapping across FFI calls.
perfOps :: MuPerfOps
perfOps =
  { newPtrMemo: Perf.newPtrMemo
  , newStrInterner: Perf.newStrInterner
  , joinStrings: \sep xs -> Perf.joinStrings sep xs
  , joinInts: \sep xs -> Perf.joinInts sep xs
  , escapeJsonString: \s -> Perf.escapeJsonString s
  , escapeLine: \s -> Perf.escapeLine s
  , unescapeLine: \s -> Perf.unescapeLine s
  , splitLines: \s -> Perf.splitLines s
  , parseNumber: \s -> Perf.parseNumber s
  , parseHexInt: \s -> Perf.parseHexInt s
  , charFromCode: \c -> Perf.charFromCode c
  , mkCodePointSource: \s -> Perf.mkCodePointSource s
  , codePointsToString: \cps -> Perf.codePointsToString cps
  , isUnicodeLower: \c -> Perf.isUnicodeLower c
  , isUnicodeUpper: \c -> Perf.isUnicodeUpper c
  , isUnicodeOp: \c -> Perf.isUnicodeOp c
  , buildDagPlan: \ns cs -> Dag.buildDagPlan ns cs
  , computeAncestors: \os fs ss -> Dag.computeAncestors os fs ss
  }

-- | `MuHost` capability adapter implemented on the `purjs` side.
muHost :: MuHost
muHost =
  { expandGlobs: Fs.expandGlobs
  , readTextFile: Fs.readTextFile
  , readTextFilesPar: Fs.readTextFilesPar
  , statFilesPar: Fs.statFilesPar
  , writeTextFile: Fs.writeTextFile
  , writeFilesPar: Fs.writeFilesPar
  , writeOutputsPar: Fs.writeOutputsPar
  , fileExists: Fs.fileExists
  , mkdirAll: Fs.mkdirAll
  , packExistingKeys: Pack.packExistingKeys
  , readPackEntries: Pack.readPackEntries
  , writePackEntries: Pack.writePackEntries
  , writeColdCache: Pack.writeColdCache
  , startAsyncOutputWriter: Fs.startAsyncOutputWriter
  , enqueueOutputFile: Fs.enqueueOutputFile
  , flushAsyncOutputWriter: Fs.flushAsyncOutputWriter
  , sha256Hex: Dag.sha256Hex
  , parMap: Dag.parMap
  , runDag: Dag.runDag
  , printLine: Fs.printLine
  , printErrLine: Fs.printErrLine
  , printCompiledSummary: Fs.printCompiledSummary
  , perf: perfOps
  , encodeModuleJson: Nothing
  }
