-- | Orchestrated JS AST optimization pipeline (`Purjs.JsPass`).
-- | Runs a zero-allocation bitmask feature scan per top-level declaration and
-- | chains sharing-preserving `Maybe` passes with exact `changed` tracking to
-- | eliminate redundant whole-AST traversals while preserving exact JS output.
module Purjs.JsPass.Pipeline
  ( optimizeDecls
  ) where

import Prelude

import Data.Array as Array
import Data.Foldable (foldl)
import Data.Int.Bits ((.|.))
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsStmt)
import Purjs.JsPass.CtorRewrap as CtorRewrap
import Purjs.JsPass.DeadLocal as DeadLocal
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
  , bitLocalConst
  , bitObjSpread
  , bitObject
  , bitWhile
  , hasFlag
  , scanStmtFlags
  )
import Purjs.JsPass.IifeSimplify as IifeSimplify
import Purjs.JsPass.LoopClean as LoopClean
import Purjs.JsPass.MaybeDeforest as MaybeDeforest
import Purjs.JsPass.MaybeDeforest.IifeCtor (collectConstTagFns)
import Purjs.JsPass.OrdDeforest as OrdDeforest
import Purjs.JsPass.ProductDeforest as ProductDeforest
import Purjs.JsPass.ScalarInduction as ScalarInduction
import Purjs.JsPass.TcoRecordOpt as TcoRecordOpt

applyOpt
  :: Boolean
  -> (Array JsStmt -> Maybe (Array JsStmt))
  -> Array JsStmt
  -> Tuple Boolean (Array JsStmt)
applyOpt cond pass stmts =
  if not cond then Tuple false stmts
  else case pass stmts of
    Nothing -> Tuple false stmts
    Just s' -> Tuple true s'

applyDeclOpt :: Boolean -> (Array JsStmt -> Maybe (Array JsStmt)) -> JsStmt -> Tuple Boolean JsStmt
applyDeclOpt cond pass stmt =
  if not cond then Tuple false stmt
  else case pass [ stmt ] of
    Just [ s' ] -> Tuple true s'
    _ -> Tuple false stmt

chBit :: Boolean -> Int -> Int
chBit b bit = if b then bit else 0

optimizeDecls :: Array JsStmt -> Array JsStmt
optimizeDecls stmts =
  let
    -- Phase 1 (per-declaration): DeadLocal -> LoopClean -> IifeSimplify
    -- Dirty bit layout:
    --   1=deadDirty, 2=loopDirty, 4=iifeDirty, 8=maybeDirty, 16=prodDirty,
    --   32=anyChanged, 64=ranRewrap, 128=runMaybe0, 256=runProd0
    allDirty = 1 .|. 2 .|. 4 .|. 8 .|. 16

    updateDirty :: Int -> Int -> Boolean -> Int
    updateDirty d selfBit changed =
      if changed then d .|. allDirty .|. 32
      else d - (if hasFlag d selfBit then selfBit else 0)

    prePass stmt =
      let
        m0 = scanStmtFlags stmt
        d0 = allDirty
        runDead0 = hasFlag m0 bitBlockStmt
        Tuple c1 s1 = applyDeclOpt runDead0 DeadLocal.runOpt stmt
        d1 = if runDead0 then updateDirty d0 1 c1 else d0
        Tuple c2 s2 = applyDeclOpt true LoopClean.runOpt s1
        d2 = updateDirty d1 2 c2
        runIife0 = hasFlag m0 (bitArrowCall .|. bitLocalConst .|. bitBranch .|. bitBinary) || c1 ||
          c2
        Tuple c3 s3 = applyDeclOpt runIife0 IifeSimplify.runOpt s2
        d3 = if runIife0 then updateDirty d2 4 c3 else d2
        m = if c1 || c2 || c3 then m0 .|. scanStmtFlags s3 else m0
      in
        Tuple s3 (Tuple m d3)

    preRes = map prePass stmts
    stmts3 = map (\(Tuple s _) -> s) preRes
    modFlags = foldl (\a (Tuple _ (Tuple m _)) -> a .|. m) 0 preRes
    modCanLocalConst = hasFlag modFlags (bitLocalConst .|. bitArrowCall)
    modRunMaybe = modCanLocalConst && hasFlag modFlags (bitBranch .|. bitArrowCall)
    modRunProd = hasFlag modFlags bitObjSpread
      || (modCanLocalConst && hasFlag modFlags (bitObject .|. bitCtorCall))
    modMid1 = hasFlag modFlags bitDataOrd || modRunProd
    modMid2 = modRunMaybe || modMid1
    modMid3 = modMid2 || hasFlag modFlags bitWhile
    modRunRewrap = hasFlag modFlags bitField1 && hasFlag modFlags (bitBranch .|. bitDataOrd)
    modHasEither = hasFlag modFlags bitEitherCtor
    modLate = modMid1 || hasFlag modFlags bitWhile || modRunRewrap || modHasEither
    constTags =
      if modRunMaybe then collectConstTagFns stmts3
      else collectConstTagFns []

    -- Phase 2 (per-declaration): MaybeDeforest -> IifeSimplify -> MaybeDeforest ->
    -- OrdDeforest -> ProductDeforest -> IifeSimplify -> DeadLocal ->
    -- TcoRecordOpt -> ScalarInduction -> LoopClean -> CtorRewrap
    midPass (Tuple s3 (Tuple m d3)) =
      let
        hasLocalConst = hasFlag m bitLocalConst
        hasArrowCall = hasFlag m bitArrowCall
        hasBranch = hasFlag m bitBranch
        hasDataOrd = hasFlag m bitDataOrd
        hasWhile = hasFlag m bitWhile
        hasField1 = hasFlag m bitField1
        hasObject = hasFlag m bitObject
        hasObjSpread = hasFlag m bitObjSpread
        hasCtorCall = hasFlag m bitCtorCall
        canLocalConst = hasLocalConst || hasArrowCall
        runMaybe0 = modRunMaybe && canLocalConst && (hasBranch || hasArrowCall)

        Tuple c4 s4 = applyDeclOpt (runMaybe0 && hasFlag d3 8)
          (MaybeDeforest.runWithTagsOpt constTags)
          s3
        d4 = if runMaybe0 && hasFlag d3 8 then updateDirty d3 8 c4 else d3

        runIife5 = modRunMaybe && hasFlag d4 4
        Tuple c5 s5 = applyDeclOpt runIife5 IifeSimplify.runOpt s4
        d5 = if runIife5 then updateDirty d4 4 c5 else d4

        runMaybe6 = runMaybe0 && hasFlag d5 8
        Tuple c6 s6 = applyDeclOpt runMaybe6 (MaybeDeforest.runWithTagsOpt constTags) s5
        d6 = if runMaybe6 then updateDirty d5 8 c6 else d5

        Tuple c7 s7 = applyDeclOpt hasDataOrd OrdDeforest.runOpt s6
        d7 = if c7 then d6 .|. allDirty .|. 32 else d6

        runProd0 = modRunProd &&
          (hasObjSpread || (canLocalConst && (hasObject || hasCtorCall)) || hasFlag d7 32)
        runProd8 = runProd0 && hasFlag d7 16
        Tuple c8 s8 = applyDeclOpt runProd8 ProductDeforest.runOpt s7
        d8 = if runProd8 then updateDirty d7 16 c8 else d7

        runIife9 = modMid1 && hasFlag d8 4
        Tuple c9 s9 = applyDeclOpt runIife9 IifeSimplify.runOpt s8
        d9 = if runIife9 then updateDirty d8 4 c9 else d8

        runDead10 = modMid2 && hasFlag d9 1
        Tuple c10 s10 = applyDeclOpt runDead10 DeadLocal.runOpt s9
        d10 = if runDead10 then updateDirty d9 1 c10 else d9

        Tuple c11 s11 = applyDeclOpt hasWhile TcoRecordOpt.runOpt s10
        d11 = if c11 then d10 .|. allDirty .|. 32 else d10

        Tuple c12 s12 = applyDeclOpt hasWhile ScalarInduction.runOpt s11
        d12 = if c12 then d11 .|. allDirty .|. 32 else d11

        runLoop13 = modMid3 && hasFlag d12 2
        Tuple c13 s13 = applyDeclOpt runLoop13 LoopClean.runOpt s12
        d13 = if runLoop13 then updateDirty d12 2 c13 else d12

        runRewrap0 = hasField1 && (hasBranch || hasDataOrd)
        ranRewrap = modRunRewrap && (runRewrap0 || c7 || c8 || c11 || c12)
        s14 =
          if ranRewrap then
            case CtorRewrap.run [ s13 ] of
              [ x ] -> x
              _ -> s13
          else s13
        d14 =
          (if ranRewrap then d13 .|. allDirty .|. 64 else d13)
            .|. chBit runMaybe0 128
            .|. chBit runProd0 256
      in
        Tuple s14 (Tuple m d14)

    midRes = map midPass preRes
    stmts14 = map (\(Tuple s _) -> s) midRes
  in
    case if modHasEither then EitherUnbox.runOpt stmts14 else Nothing of
      Just stmts15 ->
        let
          s16 = CtorRewrap.run stmts15
          lateTags = collectConstTagFns s16
          Tuple _ s17 = applyOpt true (MaybeDeforest.runWithTagsOpt lateTags) s16
          Tuple c18 s18 = applyOpt true IifeSimplify.runOpt s17
          Tuple c19 s19 = applyOpt true ProductDeforest.runOpt s18
          Tuple _ s20 = applyOpt (c18 || c19) IifeSimplify.runOpt s19
          Tuple _ s21 = applyOpt true DeadLocal.runOpt s20
          Tuple _ s22 = applyOpt true LoopClean.runOpt s21
        in
          s22
      Nothing ->
        if not modLate then stmts14
        else
          let
            anyChanged = Array.any (\(Tuple _ (Tuple _ d)) -> hasFlag d (32 .|. 64)) midRes
            lateTags =
              if anyChanged then collectConstTagFns stmts14
              else constTags
            tagsChanged = anyChanged
            latePass (Tuple s14 (Tuple _ d14)) =
              let
                d16 = if tagsChanged then d14 .|. 8 else d14
                runMaybe17 = hasFlag d16 8
                Tuple c17 s17 = applyDeclOpt runMaybe17 (MaybeDeforest.runWithTagsOpt lateTags) s14
                d17 = if runMaybe17 then updateDirty d16 8 c17 else d16

                runIife18 = hasFlag d17 4
                Tuple c18 s18 = applyDeclOpt runIife18 IifeSimplify.runOpt s17
                d18 = if runIife18 then updateDirty d17 4 c18 else d17

                runProd19 = hasFlag d18 16
                Tuple c19 s19 = applyDeclOpt runProd19 ProductDeforest.runOpt s18
                d19 = if runProd19 then updateDirty d18 16 c19 else d18

                runIife20 = hasFlag d19 4
                Tuple c20 s20 = applyDeclOpt runIife20 IifeSimplify.runOpt s19
                d20 = if runIife20 then updateDirty d19 4 c20 else d19

                runDead21 = hasFlag d20 1
                Tuple c21 s21 = applyDeclOpt runDead21 DeadLocal.runOpt s20
                d21 = if runDead21 then updateDirty d20 1 c21 else d20

                runLoop22 = hasFlag d21 2
                Tuple _ s22 = applyDeclOpt runLoop22 LoopClean.runOpt s21
              in
                s22
          in
            map latePass midRes
