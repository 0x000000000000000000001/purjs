import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(fileURLToPath(new URL('../../..', import.meta.url)));
const PURJS_JS = path.join(ROOT, 'bin/purjs.js');

function withProject(files, deps, fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-opt-'));
  try {
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(dir, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: opttest',
        '  dependencies:',
        ...deps.map((d) => `    - ${d}`),
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    for (const [rel, content] of Object.entries(files)) {
      const full = path.join(dir, rel);
      fs.mkdirSync(path.dirname(full), { recursive: true });
      fs.writeFileSync(full, content);
    }
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

function runPurjs(args, cwd) {
  execFileSync(process.execPath, [PURJS_JS, ...args], {
    cwd,
    encoding: 'utf8',
    stdio: ['ignore', 'pipe', 'pipe'],
  });
}

function runNode(filePath) {
  return execFileSync(process.execPath, [filePath], { encoding: 'utf8' });
}

test('IntArrayOpt lowers intra-module and cross-module Int STArrays safely and invalidates cache', () => {
  const bufHelperSafe = `module BufHelper where

import Prelude
import Control.Monad.ST (ST)
import Control.Monad.ST as ST
import Data.Array.ST (STArray)
import Data.Array.ST.Partial as STPartial
import Partial.Unsafe (unsafePartial)

fillSlice :: forall h. Int -> Int -> Int -> STArray h Int -> ST h Unit
fillSlice start count base arr =
  ST.for 0 count \\i ->
    unsafePartial $ STPartial.poke (start + i) (base + i * 3) arr
`;

  const bufHelperMutating = `module BufHelper where

import Prelude
import Control.Monad.ST (ST)
import Control.Monad.ST as ST
import Data.Array.ST (STArray)
import Data.Array.ST as STArray
import Data.Array.ST.Partial as STPartial
import Partial.Unsafe (unsafePartial)

fillSlice :: forall h. Int -> Int -> Int -> STArray h Int -> ST h Unit
fillSlice start count base arr = do
  ST.for 0 count \\i ->
    unsafePartial $ STPartial.poke (start + i) (base + i * 3) arr
  _ <- STArray.push 999 arr
  pure unit
`;

  const mainPurs = `module Main where

import Prelude
import BufHelper (fillSlice)
import Control.Monad.ST (ST)
import Control.Monad.ST as ST
import Data.Array as Array
import Data.Array.ST (STArray)
import Data.Array.ST as STArray
import Data.Array.ST.Partial as STPartial
import Data.Int.Bits ((.|.))
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Number (infinity, isNaN, nan)
import Effect (Effect)
import Effect.Console (log)
import Partial.Unsafe (unsafePartial)

data MixedVal = Empty | Box Int
newtype TagId = TagId Int

localFill :: forall h. Int -> STArray h Int -> ST h Unit
localFill n arr =
  ST.for 0 n \\i ->
    unsafePartial $ STPartial.poke i (i * 2 - 1) arr

-- Safe local + cross-module Int32Array with slice and non-zero fill (-1).
testInt32Safe :: Int -> Int -> Array Int
testInt32Safe cap used = ST.run do
  arr <- STArray.thaw (Array.replicate cap (-1))
  localFill used arr
  fillSlice 1 (used - 2) 10 arr
  frozen <- STArray.unsafeFreeze arr
  pure (Array.slice 0 used frozen)

-- Safe final-use ternary escape: cond ? out : out.slice(0, used).
testTernarySlice :: Boolean -> Int -> Int -> Array Int
testTernarySlice full cap used = ST.run do
  arr <- STArray.thaw (Array.replicate cap 0)
  fillSlice 0 used 5 arr
  frozen <- STArray.unsafeFreeze arr
  pure (if full then frozen else Array.slice 0 used frozen)

-- Direct escape guard: returning frozen array directly (no slice) must NOT become Int32Array.
testDirectEscape :: Int -> Array Int
testDirectEscape n = ST.run do
  arr <- STArray.thaw (Array.replicate 4 0)
  unsafePartial $ STPartial.poke 0 n arr
  STArray.unsafeFreeze arr

-- Post-ternary reference guard: reading arr after ternary must prevent unsafe copy split.
testPostTernaryUse :: Boolean -> { picked :: Array Int, after :: Int }
testPostTernaryUse full = ST.run do
  arr <- STArray.thaw (Array.replicate 4 0)
  unsafePartial $ STPartial.poke 0 7 arr
  unsafePartial $ STPartial.poke 1 9 arr
  frozen <- STArray.unsafeFreeze arr
  let picked = if full then frozen else Array.slice 0 2 frozen
  let after = fromMaybe (-1) (Array.index frozen 0)
  pure { picked, after }

-- Negative tests: Number (NaN, -0.0, +/-Inf), String, Boolean, Record, mixed ADT.
testMultiTypeNegative :: String
testMultiTypeNegative = ST.run do
  nums <- STArray.thaw (Array.replicate 5 0.0)
  unsafePartial $ STPartial.poke 0 1.5 nums
  unsafePartial $ STPartial.poke 1 (-0.0) nums
  unsafePartial $ STPartial.poke 2 nan nums
  unsafePartial $ STPartial.poke 3 infinity nums
  unsafePartial $ STPartial.poke 4 (-infinity) nums
  fNums <- STArray.unsafeFreeze nums
  strs <- STArray.thaw (Array.replicate 2 "a")
  unsafePartial $ STPartial.poke 1 "ok" strs
  fStrs <- STArray.unsafeFreeze strs
  bools <- STArray.thaw (Array.replicate 2 false)
  unsafePartial $ STPartial.poke 1 true bools
  fBools <- STArray.unsafeFreeze bools
  adts <- STArray.thaw (Array.replicate 2 Empty)
  unsafePartial $ STPartial.poke 1 (Box 77) adts
  fAdts <- STArray.unsafeFreeze adts
  tags <- STArray.thaw (Array.replicate 3 (TagId 0))
  unsafePartial $ STPartial.poke 2 (TagId 9) tags
  fTags <- STArray.unsafeFreeze tags
  let n0 = fromMaybe 0.0 (Array.index fNums 0)
  let negZeroInv = 1.0 / fromMaybe 1.0 (Array.index fNums 1)
  let n2IsNaN = isNaN (fromMaybe 0.0 (Array.index fNums 2))
  let n3 = fromMaybe 0.0 (Array.index fNums 3)
  let n4 = fromMaybe 0.0 (Array.index fNums 4)
  let adtStr = case Array.index fAdts 1 of
        Just (Box k) -> show k
        _ -> "bad"
  let tagStr = case Array.index fTags 2 of
        Just (TagId k) -> show k
        _ -> "bad"
  pure
    ( show n0 <> "|" <> show negZeroInv <> "|" <> show n2IsNaN <> "|"
        <> show n3 <> "|" <> show n4 <> "|"
        <> show fStrs <> "|" <> show fBools <> "|" <> adtStr <> "|" <> tagStr
    )

-- Negative & zero length replicate + signed Int32 extremes.
testEdgeLengths :: String
testEdgeLengths =
  let
    empty0 = ST.run do
      a <- STArray.thaw (Array.replicate 0 7)
      f <- STArray.unsafeFreeze a
      pure (Array.slice 0 0 f)
    emptyNeg = ST.run do
      a <- STArray.thaw (Array.replicate (-5) 7)
      f <- STArray.unsafeFreeze a
      pure (Array.slice (-2) 5 f)
    extremes = ST.run do
      a <- STArray.thaw (Array.replicate 3 0)
      unsafePartial $ STPartial.poke 0 2147483647 a
      unsafePartial $ STPartial.poke 1 (-2147483648) a
      unsafePartial $ STPartial.poke 2 ((-1) .|. 0) a
      f <- STArray.unsafeFreeze a
      pure (Array.slice 0 3 f)
  in
    show empty0 <> "|" <> show emptyNeg <> "|" <> show extremes

main :: Effect Unit
main = do
  let r1 = testInt32Safe 8 5
  let r2 = testTernarySlice true 5 3
  let r3 = testTernarySlice false 5 3
  let r4 = testDirectEscape 42
  let r5 = testPostTernaryUse true
  let r6 = testPostTernaryUse false
  log (show r1)
  log (show r2 <> "|" <> show r3)
  log (show r4 <> "|" <> show r5.picked <> ":" <> show r5.after <> "|" <> show r6.picked <> ":" <> show r6.after)
  log testMultiTypeNegative
  log testEdgeLengths
`;

  const deps = [
    'arrays',
    'console',
    'effect',
    'integers',
    'maybe',
    'numbers',
    'partial',
    'prelude',
    'st',
  ];

  withProject({ 'src/BufHelper.purs': bufHelperSafe, 'src/Main.purs': mainPurs }, deps, (dir) => {
    runPurjs(['--main', 'Main', '--bundle', '-q'], dir);
    runPurjs(['--main', 'Main', '--dev', '--output', 'output-dev', '-q'], dir);

    const relOut = runNode(path.join(dir, 'output/Main/main.mjs'));
    const bundleOut = runNode(path.join(dir, 'output/Main/main.bundle.mjs'));
    const devOut = runNode(path.join(dir, 'output-dev/Main/main.mjs'));
    assert.equal(relOut, devOut);
    assert.equal(bundleOut, devOut);
    assert.match(relOut, /1\.5\|-Infinity\|true\|Infinity\|-Infinity/);
    assert.match(relOut, /\[42,0,0,0\]\|\[7,9,0,0\]:7\|\[7,9\]:7/);

    const emitted = fs.readFileSync(path.join(dir, 'output/Main/index.js'), 'utf8');
    // Both local+cross-module safe buffers lowered to Int32Array + monomorphic $i32 clone!
    assert.match(emitted, /new Int32Array/);
    assert.match(emitted, /\$i32_/);
    assert.match(emitted, /\$runtime\.i32SliceToArray/);
    // Returned slices must be genuine JS Arrays (Array.isArray === true).
    const checkArr = execFileSync(
      process.execPath,
      [
        '--input-type=module',
        '-e',
        `import * as M from ${JSON.stringify(path.join(dir, 'output/Main/index.js'))};
         const a = M.testInt32Safe(8)(5);
         const b = M.testTernarySlice(true)(5)(3);
         const c = M.testTernarySlice(false)(5)(3);
         const d = M.testDirectEscape(42);
         if (!Array.isArray(a) || !Array.isArray(b) || !Array.isArray(c) || !Array.isArray(d)) process.exit(2);
         console.log(a.length + "," + b.length + "," + c.length + "," + d.length);`,
      ],
      { encoding: 'utf8' },
    );
    assert.equal(checkArr, '5,5,3,4\n');

    // Cache invalidation test: edit BufHelper so fillSlice now calls .push (unsafe for Int32Array).
    fs.writeFileSync(path.join(dir, 'src/BufHelper.purs'), bufHelperMutating);
    runPurjs(['--main', 'Main', '-q'], dir);
    runPurjs(['--main', 'Main', '--dev', '--output', 'output-dev', '-q'], dir);
    const relOut2 = runNode(path.join(dir, 'output/Main/main.mjs'));
    const devOut2 = runNode(path.join(dir, 'output-dev/Main/main.mjs'));
    assert.equal(relOut2, devOut2);
    // testTernarySlice(true, 5, 3) now has pushed 999 at index 5!
    assert.match(relOut2, /\[5,8,11,0,0,999\]/);
  });
});

test('StringBuilderOpt lowers local and helper-passed string ropes and skips non-push-only arrays', () => {
  const mainPurs = `module Main where

import Prelude
import Control.Monad.ST (ST)
import Control.Monad.ST as ST
import Data.Array.ST (STArray)
import Data.Array.ST as STArray
import Data.Number (infinity, nan)
import Data.String as String
import Effect (Effect)
import Effect.Console (log)

data Node = Leaf String | Num Number | Pair Node Node

-- Mode A: purely local push-only string builder.
buildLocal :: Int -> String
buildLocal n = ST.run do
  out <- STArray.new
  ST.for 0 n \\i -> do
    _ <- STArray.push ("[" <> show i <> "]") out
    pure unit
  _ <- STArray.push "😀" out
  arr <- STArray.unsafeFreeze out
  pure (String.joinWith "" arr)

-- Mode B: passed to recursive same-module helper.
emitNode :: forall h. STArray h String -> Node -> ST h Unit
emitNode out = case _ of
  Leaf s -> void (STArray.push s out)
  Num x -> void (STArray.push (show x) out)
  Pair l r -> do
    _ <- STArray.push "(" out
    emitNode out l
    _ <- STArray.push ":" out
    emitNode out r
    void (STArray.push ")" out)

renderNode :: Node -> String
renderNode node = ST.run do
  out <- STArray.new
  emitNode out node
  arr <- STArray.unsafeFreeze out
  pure (String.joinWith "" arr)

-- Negative 1: uses pop(), MUST NOT become rope.
buildWithPop :: String
buildWithPop = ST.run do
  out <- STArray.new
  _ <- STArray.push "a" out
  _ <- STArray.push "b" out
  _ <- STArray.pop out
  _ <- STArray.push "c" out
  arr <- STArray.unsafeFreeze out
  pure (String.joinWith "" arr)

-- Negative 2: non-empty separator joinWith ",", MUST NOT become rope.
buildCsv :: String
buildCsv = ST.run do
  out <- STArray.new
  _ <- STArray.push "x" out
  _ <- STArray.push "y" out
  _ <- STArray.push "z" out
  arr <- STArray.unsafeFreeze out
  pure (String.joinWith "," arr)

main :: Effect Unit
main = do
  log (buildLocal 4)
  log (renderNode (Pair (Pair (Leaf "hi😀") (Num (-0.0))) (Pair (Num nan) (Num infinity))))
  log (buildWithPop <> "|" <> buildCsv)
`;

  const deps = ['arrays', 'console', 'effect', 'numbers', 'prelude', 'st', 'strings'];
  withProject({ 'src/Main.purs': mainPurs }, deps, (dir) => {
    runPurjs(['--main', 'Main', '--bundle', '-q'], dir);
    runPurjs(['--main', 'Main', '--dev', '--output', 'output-dev', '-q'], dir);

    const relOut = runNode(path.join(dir, 'output/Main/main.mjs'));
    const bundleOut = runNode(path.join(dir, 'output/Main/main.bundle.mjs'));
    const devOut = runNode(path.join(dir, 'output-dev/Main/main.mjs'));
    assert.equal(relOut, devOut);
    assert.equal(bundleOut, devOut);

    const emitted = fs.readFileSync(path.join(dir, 'output/Main/index.js'), 'utf8');
    // Mode B emitted a $sb_ clone and { v: "" } box; Mode A eliminated .join("").
    assert.match(emitted, /\$sb_/);
    assert.match(emitted, /\{ v: "" \}/);
    // Negative cases keep join(",") and pop().
    assert.match(emitted, /\.join\(","\)/);
    assert.match(emitted, /\.pop\(\)/);
  });
});

test('TcoClean, Peephole, ShortCircuit, LoopClean, ArrayLoops.Chars, Runtime, and BundleShake preserve exact semantics', () => {
  const deadMod = `module DeadMod where

import Prelude

unusedBigConstant :: String
unusedBigConstant = "DEAD_MODULE_SENTINEL_MUST_BE_SHAKEN"
`;

  const liveMod = `module LiveMod where

import Prelude
import Effect (Effect)
import Effect.Console (log)

deadPureHelper :: String
deadPureHelper = "DEAD_PURE_BINDING_SENTINEL"

liveHelper :: Int -> Int
liveHelper x = x * 2 + 1

effectfulMarker :: Effect Unit
effectfulMarker = log "LIVE_EFFECT_OK"
`;

  const mainPurs = `module Main where

import Prelude
import Control.Monad.ST as ST
import Control.Monad.ST.Ref as STRef
import Data.Array as Array
import Data.Array.ST as STArray
import Data.Char (toCharCode)
import Data.Int.Bits (and, shl, zshr, (.|.))
import Data.Maybe (Maybe(..))
import Data.Number (infinity, nan)
import Data.String.CodePoints as CP
import Data.String.CodeUnits as SCU
import DeadMod as DeadMod
import Effect (Effect)
import Effect.Console (log)
import LiveMod (effectfulMarker, liveHelper)

-- Self-TCO with loop-invariant parameters (mul, tag) and varying (i, acc).
tcoInvariant :: Int -> String -> Int -> Int -> { label :: String, total :: Int }
tcoInvariant mul label i acc
  | i <= 0 = { label, total: acc }
  | otherwise = tcoInvariant mul label (i - 1) (acc + i * mul)

-- Exact 32-bit split-multiply pattern (should fuse to Math.imul).
splitMul :: Int -> Int
splitMul x =
  let
    lo = (x \`and\` 65535) * (-1640531535)
    hi = ((x \`zshr\` 16) * ((-1640531535) \`and\` 65535)) \`shl\` 16
  in
    lo + hi

-- IEEE-754 Ord 3-way branch merging (LT/EQ identical) + NaN guard check.
ordMergeNum :: Number -> Number -> String
ordMergeNum a b = case compare a b of
  LT -> "le"
  EQ -> "le"
  GT -> "gt"

ordNaNCheck :: Number -> String
ordNaNCheck x =
  show (x < 1.0) <> "," <> show (x <= 1.0) <> "," <> show (not (x == 1.0))

-- Consecutive push coalescing + aliasing guard (arr.push(arr.length) must NOT coalesce).
pushAndAlias :: Array Int
pushAndAlias = ST.run do
  arr <- STArray.new
  _ <- STArray.push 10 arr
  _ <- STArray.push 20 arr
  _ <- STArray.push 30 arr
  len1 <- STArray.length arr
  _ <- STArray.push len1 arr
  len2 <- STArray.length arr
  _ <- STArray.push len2 arr
  STArray.unsafeFreeze arr

-- Short-circuit IIFE hoisting soundness (skipped branch MUST NOT evaluate).
shortCircuitOrder :: Boolean -> Boolean -> String
shortCircuitOrder a b =
  let
    r1 = a && (let t = liveHelper 5 in let u = t * 3 in u > 0 && b)
    r2 = a || (let t = liveHelper 7 in let u = t + 1 in u == 16)
    r3 = if a then (let t = liveHelper 4 in t + 1) else (let t = liveHelper 9 in t + 2)
  in
    show r1 <> ":" <> show r2 <> ":" <> show r3

-- ST.while with inner ST.for (empty-body cond loop flattening: no $wcond).
whileWithInnerFor :: Int -> Int
whileWithInnerFor limit = ST.run do
  iRef <- STRef.new 0
  accRef <- STRef.new 0
  ST.while (do
    i <- STRef.read iRef
    if i >= limit then pure false
    else do
      ST.for 0 3 \\j -> void (STRef.modify (_ + i + j) accRef)
      _ <- STRef.write (i + 1) iRef
      pure true
  ) (pure unit)
  STRef.read accRef

-- LoopClean while entry-guard folding (if cmds.length > 0 inside while cmds.length > 0).
whileEntryFold :: Array Int -> Int
whileEntryFold xs = ST.run do
  stk <- STArray.thaw xs
  acc <- STRef.new 0
  ST.while ((_ > 0) <$> STArray.length stk) do
    mTop <- STArray.pop stk
    case mTop of
      Nothing -> pure unit
      Just v -> void (STRef.modify (_ + v) acc)
  STRef.read acc

-- ArrayLoops.Chars fusion on SCU.toCharArray + toCharCode.
charCodeSum :: String -> Int
charCodeSum s = Array.foldl (+) 0 (map toCharCode (SCU.toCharArray s))

-- Runtime toCodePointArray / fromCodePointArray across BMP, emoji, lone surrogates, long strings.
codePointRoundtrip :: String
codePointRoundtrip =
  let
    cases =
      [ ""
      , "a"
      , "ab"
      , "abc"
      , "abcd"
      , "hello😀world🚀!"
      , SCU.fromCharArray [ '\\xD83D' ]
      , SCU.fromCharArray [ '\\xDE00' ]
      , SCU.fromCharArray [ 'x', '\\xD83D' ]
      , SCU.fromCharArray [ '\\xD83D', '\\xD83D', '\\xDE00' ]
      , SCU.fromCharArray (Array.replicate 5000 'z')
      ]
    rt s =
      let
        cps = CP.toCodePointArray s
        back = CP.fromCodePointArray cps
      in
        show (Array.length cps) <> ":" <> show (back == s)
  in
    Array.intercalate "," (map rt cases)

main :: Effect Unit
main = do
  effectfulMarker
  let t = tcoInvariant 3 "inv" 10 0
  log (t.label <> ":" <> show t.total)
  let mulInputs = [ 0, 1, -1, 2147483647, -2147483648, 305419896, -1640531535 ]
  log (show (map splitMul mulInputs))
  log
    ( ordMergeNum 1.0 2.0 <> "|" <> ordMergeNum 2.0 2.0 <> "|" <> ordMergeNum 3.0 2.0 <> "|"
        <> ordMergeNum (-0.0) 0.0 <> "|" <> ordMergeNum nan 1.0 <> "|" <> ordMergeNum infinity 1.0
    )
  log (ordNaNCheck nan <> "|" <> ordNaNCheck 1.0)
  log (show pushAndAlias)
  log (shortCircuitOrder false true <> "|" <> shortCircuitOrder true true <> "|" <> shortCircuitOrder true false)
  log (show (whileWithInnerFor 5) <> "|" <> show (whileEntryFold [ 1, 2, 3, 4, 5 ]))
  log (show (charCodeSum "Hello, 世界!😀"))
  log codePointRoundtrip
  let _ = DeadMod.unusedBigConstant
  pure unit
`;

  const deps = [
    'arrays',
    'console',
    'effect',
    'integers',
    'maybe',
    'numbers',
    'prelude',
    'st',
    'strings',
  ];

  withProject(
    {
      'src/DeadMod.purs': deadMod,
      'src/LiveMod.purs': liveMod,
      'src/Main.purs': mainPurs,
    },
    deps,
    (dir) => {
      runPurjs(['--main', 'Main', '--bundle', '-q'], dir);
      runPurjs(['--main', 'Main', '--dev', '--output', 'output-dev', '-q'], dir);

      const relOut = runNode(path.join(dir, 'output/Main/main.mjs'));
      const bundleOut = runNode(path.join(dir, 'output/Main/main.bundle.mjs'));
      const devOut = runNode(path.join(dir, 'output-dev/Main/main.mjs'));
      assert.equal(relOut, devOut);
      assert.equal(bundleOut, devOut);

      // Verify exact aliasing in pushAndAlias: [10, 20, 30, 3, 4]
      assert.match(relOut, /\[10,20,30,3,4\]/);
      // Verify NaN semantics: ordMergeNum nan 1.0 === "gt" (neither < nor ===), nan < 1.0 === false!
      assert.match(relOut, /le\|le\|gt\|le\|gt\|gt/);
      assert.match(relOut, /false,false,true\|false,true,false/);

      const mainJs = fs.readFileSync(path.join(dir, 'output/Main/index.js'), 'utf8');
      // TcoClean promoted invariant params (mul, label) without $copy.
      assert.match(mainJs, /const tcoInvariant\$u = \(mul, label,/);
      // Peephole fused split-multiply to Math.imul and coalesced pushes.
      assert.match(mainJs, /Math\.imul\(x, -1640531535\)/);
      assert.match(mainJs, /\.push\(10, 20, 30\)/);
      // MultiReturn eliminated $wcond even with inner ST.for.
      assert.doesNotMatch(mainJs, /\$wcond/);
      // ArrayLoops.Chars fused toCharArray + toCharCode without .split("").
      assert.doesNotMatch(mainJs, /\.split\(""\)/);

      // BundleShake stripped unreachable DeadMod and deadPureHelper from main.bundle.mjs!
      const bundleJs = fs.readFileSync(path.join(dir, 'output/Main/main.bundle.mjs'), 'utf8');
      assert.doesNotMatch(bundleJs, /DEAD_MODULE_SENTINEL_MUST_BE_SHAKEN/);
      assert.doesNotMatch(bundleJs, /DEAD_PURE_BINDING_SENTINEL/);
      assert.match(bundleJs, /LIVE_EFFECT_OK/);
    },
  );
});
