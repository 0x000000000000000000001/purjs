-- | Orchestrated JS AST optimization pipeline (`Purjs.JsPass`).
-- | Uses a zero-allocation bitmask feature scan and sharing-preserving `Maybe`
-- | passes to skip guaranteed no-op passes without cloning the AST.
module Purjs.JsPass.Pipeline
  ( optimizeDecls
  , optimizeDeclsWithExt
  ) where

import Prelude

import Data.Int.Bits ((.|.))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe, fromMaybe)
import Data.Set (Set)
import Purjs.JsAst (JsIdent, JsStmt)
import Purjs.JsPass.CtorRewrap as CtorRewrap
import Purjs.JsPass.DeadLocal as DeadLocal
import Purjs.JsPass.DictCse as DictCse
import Purjs.JsPass.EitherUnbox as EitherUnbox
import Purjs.JsPass.Features
  ( bitArrowCall
  , bitBinary
  , bitBlockStmt
  , bitBranch
  , bitCtorCall
  , bitDataOrd
  , bitEitherCtor
  , bitField1
  , bitJoinEmpty
  , bitLocalArrow
  , bitLocalConst
  , bitObjSpread
  , bitObject
  , bitReplicate
  , bitWhile
  , hasFlag
  , scanStmtsFlags
  )
import Purjs.JsPass.IifeSimplify as IifeSimplify
import Purjs.JsPass.IifeSimplify.InlineLocal as InlineLocal
import Purjs.JsPass.InlineSmallTop as InlineSmallTop
import Purjs.JsPass.IntArrayOpt as IntArrayOpt
import Purjs.JsPass.IntArrayOpt.Analyze (ExtSafeMap)
import Purjs.JsPass.LambdaLift as LambdaLift
import Purjs.JsPass.LoopClean as LoopClean
import Purjs.JsPass.MaybeDeforest as MaybeDeforest
import Purjs.JsPass.OrdDeforest as OrdDeforest
import Purjs.JsPass.Peephole as Peephole
import Purjs.JsPass.ProductDeforest as ProductDeforest
import Purjs.JsPass.ScalarInduction as ScalarInduction
import Purjs.JsPass.StringBuilderOpt as StringBuilderOpt
import Purjs.JsPass.SwitchLower as SwitchLower
import Purjs.JsPass.TcoClean as TcoClean
import Purjs.JsPass.TcoRecordOpt as TcoRecordOpt
import Purjs.JsPass.ThunkSink as ThunkSink

applyOpt :: Boolean -> (Array JsStmt -> Maybe (Array JsStmt)) -> Array JsStmt -> Array JsStmt
applyOpt cond pass stmts =
  if not cond then stmts
  else fromMaybe stmts (pass stmts)

optimizeDecls :: Array JsStmt -> Array JsStmt
optimizeDecls = _.stmts <<< optimizeDeclsWithExt Map.empty

optimizeDeclsWithExt
  :: ExtSafeMap -> Array JsStmt -> { stmts :: Array JsStmt, safeParams :: Map JsIdent (Set Int) }
optimizeDeclsWithExt extSafe stmts =
  let
    m = scanStmtsFlags stmts
    sEarly = runEarlyPhase m stmts
    sMid = runMidPhase m sEarly
    sLate = runLatePhase m sMid
    sFinal = runFinalPhase m extSafe sLate
    safeParams = IntArrayOpt.exportSafeParams extSafe sFinal
    sOut = SwitchLower.run sFinal
  in
    { stmts: sOut, safeParams }

runEarlyPhase :: Int -> Array JsStmt -> Array JsStmt
runEarlyPhase m stmts =
  let
    s1 = applyOpt (hasFlag m bitBlockStmt) DeadLocal.runOpt stmts
    s1b = if hasFlag m (bitLocalConst .|. bitArrowCall) then ThunkSink.run s1 else s1
    s2 = applyOpt true LoopClean.runOpt s1b
    runIife0 = hasFlag m (bitArrowCall .|. bitLocalConst .|. bitBranch .|. bitBinary)
  in
    applyOpt runIife0 IifeSimplify.runOpt s2

runMidPhase :: Int -> Array JsStmt -> Array JsStmt
runMidPhase m s3 =
  let
    canLocalConst = hasFlag m (bitLocalConst .|. bitArrowCall)
    hasBranch = hasFlag m bitBranch
    hasDataOrd = hasFlag m bitDataOrd
    hasWhile = hasFlag m bitWhile
    hasEither = hasFlag m bitEitherCtor
    runMaybe0 = canLocalConst && hasFlag m (bitBranch .|. bitArrowCall)
    s4 = applyOpt runMaybe0 MaybeDeforest.runOpt s3
    s5 = applyOpt runMaybe0 IifeSimplify.runOpt s4
    s6 = applyOpt runMaybe0 MaybeDeforest.runOpt s5
    s7 = applyOpt hasDataOrd OrdDeforest.runOpt s6
    runProd0 = hasFlag m bitObjSpread || (canLocalConst && hasFlag m (bitObject .|. bitCtorCall))
    s8 = applyOpt runProd0 ProductDeforest.runOpt s7
    mid1 = hasDataOrd || runProd0
    s9 = applyOpt mid1 IifeSimplify.runOpt s8
    mid2 = runMaybe0 || mid1
    s10 = applyOpt mid2 DeadLocal.runOpt s9
    s11 = applyOpt hasWhile TcoRecordOpt.runOpt s10
    s11b = if hasWhile then TcoClean.run s11 else s11
    s12 = applyOpt hasWhile ScalarInduction.runOpt s11b
    s13 = applyOpt (mid2 || hasWhile) LoopClean.runOpt s12
    runRewrap0 = hasFlag m bitField1 && (hasBranch || hasDataOrd)
    s14 = if runRewrap0 then CtorRewrap.run s13 else s13
    s15 = applyOpt hasEither EitherUnbox.runOpt s14
  in
    if hasEither then CtorRewrap.run s15 else s15

runLatePhase :: Int -> Array JsStmt -> Array JsStmt
runLatePhase m s16 =
  let
    canLocalConst = hasFlag m (bitLocalConst .|. bitArrowCall)
    hasDataOrd = hasFlag m bitDataOrd
    hasWhile = hasFlag m bitWhile
    hasLocalArrow = hasFlag m bitLocalArrow
    runProd0 = hasFlag m bitObjSpread || (canLocalConst && hasFlag m (bitObject .|. bitCtorCall))
    mid1 = hasDataOrd || runProd0
    runRewrap0 = hasFlag m bitField1 && (hasFlag m bitBranch || hasDataOrd)
    late = mid1 || hasWhile || runRewrap0 || hasFlag m bitEitherCtor || hasLocalArrow
    s17 = applyOpt late MaybeDeforest.runOpt s16
    s18 = applyOpt late IifeSimplify.runOpt s17
    s18b = if hasLocalArrow then InlineLocal.inlineConstLocalCalls s18 else s18
    s19 = applyOpt late ProductDeforest.runOpt s18b
    s20 = applyOpt late DeadLocal.runOpt s19
    runFinalIife = late || hasFlag m bitArrowCall
    s20b = if hasFlag m (bitLocalArrow .|. bitLocalConst) then ThunkSink.run s20 else s20
    s21 = applyOpt runFinalIife IifeSimplify.runFinalOpt s20b
    s21c = if hasLocalArrow then runThunkFixpoint 4 s21 else s21
    s21d = applyOpt hasLocalArrow DeadLocal.runOpt s21c
    s21e = if hasLocalArrow then LambdaLift.run s21d else s21d
    s21f = applyOpt (hasFlag m bitBranch) MaybeDeforest.runOpt s21e
    s21g = applyOpt hasWhile TcoRecordOpt.runOpt s21f
    s21h = if hasFlag m bitLocalConst then DictCse.run s21g else s21g
    s22 = applyOpt runFinalIife LoopClean.runOpt s21h
    s23 = if hasWhile then TcoClean.run s22 else s22
  in
    applyOpt (hasFlag m bitLocalConst) DeadLocal.runOpt s23

runFinalPhase :: Int -> ExtSafeMap -> Array JsStmt -> Array JsStmt
runFinalPhase m extSafe s23b =
  let
    s23c = IifeSimplify.runFinal (InlineSmallTop.run s23b)
    s24 = if hasFlag m bitReplicate then IntArrayOpt.runWithExt extSafe s23c else s23c
    s25 = if hasFlag m bitJoinEmpty then StringBuilderOpt.run s24 else s24
  in
    Peephole.run s25

runThunkFixpoint :: Int -> Array JsStmt -> Array JsStmt
runThunkFixpoint n stmts
  | n <= 0 = stmts
  | otherwise =
      let
        next = DeadLocal.run (IifeSimplify.runFinal (ThunkSink.run stmts))
      in
        if next == stmts then next else runThunkFixpoint (n - 1) next
