-- | Orchestrated JS AST optimization pipeline (`Purjs.JsPass`).
-- | Runs a single read-only feature scan to skip guaranteed no-op passes while
-- | preserving exact optimization semantics and import/runtime pruning.
module Purjs.JsPass.Pipeline
  ( optimizeDecls
  , optimizeDeclsWithExt
  ) where

import Prelude

import Data.Map (Map)
import Data.Map as Map
import Data.Set (Set)
import Purjs.JsAst (JsIdent, JsStmt)
import Purjs.JsPass.CtorRewrap as CtorRewrap
import Purjs.JsPass.DeadLocal as DeadLocal
import Purjs.JsPass.EitherUnbox as EitherUnbox
import Purjs.JsPass.Features (scanFeatures)
import Purjs.JsPass.IifeSimplify as IifeSimplify
import Purjs.JsPass.IifeSimplify.InlineLocal as InlineLocal
import Purjs.JsPass.IntArrayOpt as IntArrayOpt
import Purjs.JsPass.IntArrayOpt.Analyze (ExtSafeMap)
import Purjs.JsPass.LoopClean as LoopClean
import Purjs.JsPass.MaybeDeforest as MaybeDeforest
import Purjs.JsPass.OrdDeforest as OrdDeforest
import Purjs.JsPass.Peephole as Peephole
import Purjs.JsPass.ProductDeforest as ProductDeforest
import Purjs.JsPass.ScalarInduction as ScalarInduction
import Purjs.JsPass.StringBuilderOpt as StringBuilderOpt
import Purjs.JsPass.TcoClean as TcoClean
import Purjs.JsPass.TcoRecordOpt as TcoRecordOpt

optimizeDecls :: Array JsStmt -> Array JsStmt
optimizeDecls = _.stmts <<< optimizeDeclsWithExt Map.empty

optimizeDeclsWithExt
  :: ExtSafeMap -> Array JsStmt -> { stmts :: Array JsStmt, safeParams :: Map JsIdent (Set Int) }
optimizeDeclsWithExt extSafe stmts =
  let
    f = scanFeatures stmts
    canLocalConst = f.hasLocalConst || f.hasArrowCall
    s1 = if f.hasBlockStmt then DeadLocal.run stmts else stmts
    s2 = LoopClean.run s1
    runIife0 = f.hasArrowCall || f.hasLocalConst || f.hasBranch || f.hasBinary
    s3 = if runIife0 then IifeSimplify.run s2 else s2
    runMaybe0 = canLocalConst && (f.hasBranch || f.hasArrowCall)
    s4 = if runMaybe0 then MaybeDeforest.run s3 else s3
    s5 = if runMaybe0 then IifeSimplify.run s4 else s4
    s6 = if runMaybe0 then MaybeDeforest.run s5 else s5
    s7 = if f.hasDataOrd then OrdDeforest.run s6 else s6
    runProd0 = f.hasObjSpread || (canLocalConst && (f.hasObject || f.hasCtorCall))
    s8 = if runProd0 then ProductDeforest.run s7 else s7
    mid1 = f.hasDataOrd || runProd0
    s9 = if mid1 then IifeSimplify.run s8 else s8
    mid2 = runMaybe0 || mid1
    s10 = if mid2 then DeadLocal.run s9 else s9
    s11 = if f.hasWhile then TcoRecordOpt.run s10 else s10
    s11b = if f.hasWhile then TcoClean.run s11 else s11
    s12 = if f.hasWhile then ScalarInduction.run s11b else s11b
    mid3 = mid2 || f.hasWhile
    s13 = if mid3 then LoopClean.run s12 else s12
    runRewrap0 = f.hasField1 && (f.hasBranch || f.hasDataOrd)
    s14 = if runRewrap0 then CtorRewrap.run s13 else s13
    s15 = if f.hasEitherCtor then EitherUnbox.run s14 else s14
    s16 = if f.hasEitherCtor then CtorRewrap.run s15 else s15
    runInlineLocal = f.hasLocalArrow
    late = mid1 || f.hasWhile || runRewrap0 || f.hasEitherCtor || runInlineLocal
    s17 = if late then MaybeDeforest.run s16 else s16
    s18 = if late then IifeSimplify.run s17 else s17
    s18b = if runInlineLocal then InlineLocal.inlineConstLocalCalls s18 else s18
    s19 = if late then ProductDeforest.run s18b else s18b
    s20 = if late then DeadLocal.run s19 else s19
    runFinalIife = late || f.hasArrowCall
    s21 = if runFinalIife then IifeSimplify.runFinal s20 else s20
    s22 = if runFinalIife then LoopClean.run s21 else s21
    s23 = if f.hasWhile then TcoClean.run s22 else s22
    s24 = if f.hasReplicate then IntArrayOpt.runWithExt extSafe s23 else s23
    s25 = if f.hasJoinEmpty then StringBuilderOpt.run s24 else s24
    s26 = Peephole.run s25
    safeParams = IntArrayOpt.exportSafeParams extSafe s26
  in
    { stmts: s26, safeParams }
