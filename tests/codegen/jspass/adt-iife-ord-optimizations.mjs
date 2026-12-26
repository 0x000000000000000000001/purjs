import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(fileURLToPath(new URL('../../..', import.meta.url)));
const PURJS_JS = path.join(ROOT, 'bin/purjs.js');

function withTempDir(fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-wave2-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('Wave 2 passes preserve exact semantics across Int, Number (NaN/-0/Inf), String, Boolean, Record, ADT, and newtype', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: wave2test',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - maybe',
        '    - either',
        '    - tuples',
        '    - arrays',
        '    - foldable-traversable',
        '    - ordered-collections',
        '    - nullable',
        '    - newtype',
        '    - numbers',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Data.Array as Array',
        'import Data.Either (Either(..))',
        'import Data.Foldable (foldl)',
        'import Data.Int.Bits ((.&.), xor)',
        'import Data.Map as Map',
        'import Data.Maybe (Maybe(..), fromMaybe)',
        'import Data.Newtype (class Newtype, unwrap)',
        'import Data.Nullable as Nullable',
        'import Data.Number (infinity, isNaN, nan)',
        'import Data.Set as Set',
        'import Data.Traversable (traverse)',
        'import Data.Tuple (Tuple(..))',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        '',
        'newtype Tag = Tag Int',
        'derive instance Newtype Tag _',
        'derive newtype instance Eq Tag',
        'derive newtype instance Ord Tag',
        '',
        'data Tree2 a = Empty | Branch a (Tree2 a) (Tree2 a)',
        'data Multi3 = M0 | M1 Int | M2 String Boolean',
        '',
        '-- 1. ScalarInduction: positive, zero, negative, and Int32-wrapping step.',
        'affineSum :: Int -> Int -> Int -> Int',
        'affineSum c step acc',
        '  | c <= 0 = acc',
        '  | otherwise = affineSum (c - 1) step (acc + step)',
        '',
        '-- 2. Exact Int32 multiply: small const (Math.imul) vs large const (> 2^22, float64 * | 0).',
        'mulBoundary :: Int -> Int',
        'mulBoundary x = ((x * 5) `xor` (x * 4194303) `xor` (x * 16777619)) .&. 2147483647',
        '',
        '-- 3. TcoRecordOpt write-before-read alias soundness:',
        '-- later loop parameter reads OLD record snapshot after record loop var updated.',
        'aliasCompareLoop :: Int -> { a :: Int, b :: String, flag :: Boolean } -> Int -> Int',
        'aliasCompareLoop n st acc',
        '  | n <= 0 = acc',
        '  | otherwise =',
        '      let next = { a: st.a + 1, b: st.b, flag: not st.flag }',
        '      in aliasCompareLoop (n - 1) next (acc + (if st == next then 100 else 1))',
        '',
        '-- 4. IEEE-754 NaN, -0.0, +/-Infinity with LoopClean & OrdDeforest.',
        'checkFloat :: Number -> String',
        'checkFloat x =',
        '  let',
        '    ordTag = case compare x 0.0 of',
        '      LT -> "LT"',
        '      EQ -> "EQ"',
        '      GT -> "GT"',
        '    eqSelf = x == x',
        '    negZeroSign = (1.0 / x) < 0.0',
        '  in ordTag <> ":" <> show eqSelf <> ":" <> show negZeroSign',
        '',
        '-- 5. Zero-tag singleton 2-ctor ADT + Data.Nullable.notNull Nothing soundness.',
        'treeSum :: Tree2 Int -> Int',
        'treeSum Empty = 0',
        'treeSum (Branch v l r) = v + treeSum l + treeSum r',
        '',
        'multiScore :: Multi3 -> Int',
        'multiScore M0 = 1',
        'multiScore (M1 n) = n + 2',
        'multiScore (M2 s b) = (if b then 10 else 0) + (if s == "hi" then 5 else 0)',
        '',
        '-- 6. Partial traverseArrayImpl with Maybe and Either.',
        'travMaybe :: Array Int -> Maybe (Array Int)',
        'travMaybe = traverse (\\x -> if x > 0 then Just (x * 2) else Nothing)',
        '',
        'travEither :: Array String -> Either String (Array String)',
        'travEither = traverse (\\s -> if s == "bad" then Left "err" else Right (s <> "!"))',
        '',
        '-- 7. Return-wrapped binary IIFE hoisting + short-circuit safety.',
        'foldAndMask :: Array Int -> Int',
        'foldAndMask xs = foldl (\\a x -> (a * 31) + x) 7 xs .&. 1048575',
        '',
        '-- 8. Specialized Data.Map & Data.Set across Int, String, Number, Record, and newtype keys.',
        'mapSetCheck :: String',
        'mapSetCheck =',
        '  let',
        '    mi = Map.fromFoldable [ Tuple 3 "c", Tuple 1 "a", Tuple 2 "b" ]',
        '    ms = Map.insert "k2" 20 (Map.insert "k1" 10 Map.empty)',
        '    mn = Map.fromFoldable [ Tuple (-0.0) "z", Tuple 1.5 "p", Tuple (-2.5) "n" ]',
        '    mt = Map.fromFoldable [ Tuple (Tag 2) true, Tuple (Tag 1) false ]',
        '    mr = Map.fromFoldable [ Tuple { k: 1, s: "a" } 10, Tuple { k: 1, s: "b" } 20 ]',
        '    si = Set.delete 2 (Set.fromFoldable [ 1, 2, 3, 2 ])',
        '  in',
        '    fromMaybe "?" (Map.lookup 2 mi)',
        '      <> "," <> show (fromMaybe 0 (Map.lookup "k2" ms))',
        '      <> "," <> fromMaybe "?" (Map.lookup 0.0 mn)',
        '      <> "," <> show (fromMaybe false (Map.lookup (Tag 2) mt))',
        '      <> "," <> show (fromMaybe 0 (Map.lookup { k: 1, s: "b" } mr))',
        '      <> "," <> show (Set.member 2 si) <> "," <> show (Set.member 3 si) <> "," <> show (unwrap (Tag 9))',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let nulNothing = Nullable.toMaybe (Nullable.notNull (Nothing :: Maybe Int))',
        '  let nulIsJust = case nulNothing of',
        '        Just Nothing -> "ok"',
        '        _ -> "BAD"',
        '  let a1 = affineSum 100000 3 7',
        '  let a2 = affineSum 0 3 7',
        '  let a3 = affineSum (-5) 3 7',
        '  let a4 = affineSum 100000 1000000 0',
        '  let mb = mulBoundary (-123456789)',
        '  let ac = aliasCompareLoop 20 { a: 0, b: "x", flag: true } 0',
        '  let ts = treeSum (Branch 10 (Branch 3 Empty Empty) (Branch 7 Empty Empty))',
        '  let ms = multiScore M0 + multiScore (M1 4) + multiScore (M2 "hi" true)',
        '  let tm1 = show (travMaybe [ 1, 2, 3 ])',
        '  let tm2 = show (travMaybe [ 1, 0, 3 ])',
        '  let te1 = show (travEither [ "a", "b" ])',
        '  let te2 = show (travEither [ "a", "bad" ])',
        '  let fm = foldAndMask (Array.range 1 20)',
        '  log (nulIsJust <> "|" <> show a1 <> "," <> show a2 <> "," <> show a3 <> "," <> show a4)',
        '  log (show mb <> "|" <> show ac <> "|" <> show ts <> "," <> show ms)',
        '  log (checkFloat nan <> "|" <> checkFloat (-0.0) <> "|" <> checkFloat infinity <> "|" <> checkFloat (-infinity) <> "|" <> show (isNaN nan))',
        '  log (tm1 <> "|" <> tm2 <> "|" <> te1 <> "|" <> te2 <> "|" <> show fm)',
        '  log mapSetCheck',
        '',
      ].join('\n'),
    );

    const outputs = {};
    for (const [dir, flags] of [
      ['out-rel', ['--main', 'Main', '--bundle', '-q']],
      ['out-dev', ['--main', 'Main', '--dev', '-q']],
    ]) {
      execFileSync(process.execPath, [PURJS_JS, ...flags, '--output', dir], {
        cwd: tmp,
        encoding: 'utf8',
      });
      outputs[dir] = execFileSync(process.execPath, [path.join(tmp, dir, 'Main/main.mjs')], {
        encoding: 'utf8',
      });
    }

    // Release and --dev outputs must be 100% identical across all edge cases.
    assert.equal(outputs['out-rel'], outputs['out-dev']);
    const lines = outputs['out-rel'].trim().split('\n');
    // Line 1: Data.Nullable.notNull Nothing preserved + ScalarInduction (pos, 0, neg, Int32 wrap).
    assert.equal(lines[0], 'ok|300007,7,7,1215752192');
    // Line 2: Exact mulBoundary (JS `(x * 16777619 | 0)` semantics!) + aliasCompareLoop == 20 + ADTs.
    const x = -123456789;
    const expectedMul = (((x * 5) | 0) ^ ((x * 4194303) | 0) ^ ((x * 16777619) | 0)) & 2147483647;
    assert.equal(lines[1], `${expectedMul}|20|20,22`);
    // Line 3: IEEE-754 NaN -> GT/false/false, -0.0 -> EQ/true/true, +Inf -> GT/true/false, -Inf -> LT/true/false.
    assert.equal(lines[2], 'GT:false:false|EQ:true:true|GT:true:false|LT:true:false|true');
    // Line 4: Partial traverseArrayImpl + foldAndMask.
    let fm = 7;
    for (let i = 1; i <= 20; i++) fm = (((fm * 31) | 0) + i) | 0;
    assert.equal(
      lines[3],
      `(Just [2,4,6])|Nothing|(Right ["a!","b!"])|(Left "err")|${fm & 1048575}`,
    );
    // Line 5: Specialized Map & Set across 5 key types.
    assert.equal(lines[4], 'b,20,z,true,20,false,true,9');

    // Structural codegen assertions on Release output:
    const relCode = fs.readFileSync(path.join(tmp, 'out-rel/Main/index.js'), 'utf8');
    // Zero-tag singleton for 2-ctor Tree2 (Empty = {}) without `.tag`.
    assert.match(relCode, /const Empty = \{\};/);
    // Multi-ctor Multi3 retains integer `.tag`.
    assert.match(relCode, /tag: 1 \/\* M1 \*\//);
    // Exact Math.imul emitted for small constants (<= 4194303), `(a * b) | 0` kept for 16777619.
    assert.match(relCode, /Math\.imul\([^)]*4194303\)/);
    assert.match(relCode, /\* 16777619 \| 0/);
    // Return-wrapped foldAndMask IIFE flattened cleanly into enclosing function.
    assert.doesNotMatch(relCode, /\(\(\) => \{[\s\S]*?\}\)\(\) & 1048575/);
  });
});

test('IifeSimplify preserves return undefined after tail-position ST/Effect loops in case branches', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: sttailtest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - arrays',
        '    - maybe',
        '    - refs',
        '    - st',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Control.Monad.ST (ST)',
        'import Control.Monad.ST as ST',
        'import Control.Monad.ST.Ref as STRef',
        'import Data.Array as Array',
        'import Data.Array.ST as STArray',
        'import Data.Maybe (Maybe(..))',
        'import Effect (Effect, forE, foreachE, untilE, whileE)',
        'import Effect.Console (log)',
        'import Effect.Ref as Ref',
        '',
        'data StAction = SFor (Array Int) | SWhile Int | SForeach (Array String) | SNop',
        'data EffAction = EFor Int | EWhile Int | EForeach (Array Int) | EUntil Int | ENop',
        '',
        'runSt :: forall h. STArray.STArray h String -> StAction -> ST h Unit',
        'runSt out = case _ of',
        '  SNop -> pure unit',
        '  SFor xs -> do',
        '    let n = Array.length xs',
        '    ST.for 0 n \\i -> case Array.index xs i of',
        '      Just v -> void (STArray.push ("f:" <> show v) out)',
        '      Nothing -> pure unit',
        '  SWhile k -> do',
        '    r <- STRef.new 0',
        '    ST.while ((_ < k) <$> STRef.read r) do',
        '      i <- STRef.read r',
        '      void (STArray.push ("w:" <> show i) out)',
        '      void (STRef.write (i + 1) r)',
        '  SForeach xs ->',
        '    ST.foreach xs \\s -> void (STArray.push ("e:" <> s) out)',
        '',
        'runEff :: Ref.Ref Int -> EffAction -> Effect Unit',
        'runEff acc = case _ of',
        '  ENop -> pure unit',
        '  EFor n -> forE 0 n \\i -> Ref.modify_ (_ + i) acc',
        '  EWhile n -> do',
        '    r <- Ref.new 0',
        '    whileE ((_ < n) <$> Ref.read r) do',
        '      i <- Ref.read r',
        '      Ref.modify_ (_ + i * 10) acc',
        '      Ref.write (i + 1) r',
        '  EForeach xs -> foreachE xs \\v -> Ref.modify_ (_ + v) acc',
        '  EUntil target -> do',
        '    r <- Ref.new 0',
        '    untilE do',
        '      i <- Ref.read r',
        '      Ref.modify_ (_ + 1) acc',
        '      Ref.write (i + 1) r',
        '      pure (i + 1 >= target)',
        '',
        'nonTailMix :: Array Int -> Int',
        'nonTailMix xs = ST.run do',
        '  acc <- STRef.new 0',
        '  ST.for 0 (Array.length xs) \\i -> case Array.index xs i of',
        '    Just v -> void (STRef.modify (_ + v) acc)',
        '    Nothing -> pure unit',
        '  ST.foreach xs \\v -> void (STRef.modify (_ + v * 2) acc)',
        '  STRef.read acc',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let stRes = ST.run do',
        '        out <- STArray.new',
        '        runSt out (SFor [ 1, 2 ])',
        '        runSt out (SWhile 2)',
        '        runSt out (SForeach [ "a", "b" ])',
        '        runSt out SNop',
        '        STArray.unsafeFreeze out',
        '  acc <- Ref.new 0',
        '  runEff acc (EFor 4)',
        '  runEff acc (EWhile 3)',
        '  runEff acc (EForeach [ 100, 200 ])',
        '  runEff acc (EUntil 5)',
        '  runEff acc ENop',
        '  effTotal <- Ref.read acc',
        '  log (show stRes <> "|" <> show effTotal <> "|" <> show (nonTailMix [ 3, 4, 5 ]))',
        '',
      ].join('\n'),
    );

    const outputs = {};
    for (const [dir, flags] of [
      ['out-rel', ['--main', 'Main', '--bundle', '-q']],
      ['out-dev', ['--main', 'Main', '--dev', '-q']],
    ]) {
      execFileSync(process.execPath, [PURJS_JS, ...flags, '--output', dir], {
        cwd: tmp,
        encoding: 'utf8',
      });
      outputs[dir] = execFileSync(process.execPath, [path.join(tmp, dir, 'Main/main.mjs')], {
        encoding: 'utf8',
      });
    }

    assert.equal(outputs['out-rel'], outputs['out-dev']);
    assert.equal(outputs['out-rel'], '["f:1","f:2","w:0","w:1","e:a","e:b"]|341|36\n');
    const bundleOut = execFileSync(
      process.execPath,
      [path.join(tmp, 'out-rel/Main/main.bundle.mjs')],
      { encoding: 'utf8' },
    );
    assert.equal(bundleOut, outputs['out-rel']);
  });
});

test('Data.Array.ST.Partial direct indexing and OrdDeforest min/max/clamp preserve multi-type, IEEE-754, aliasing, and fallback semantics', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.mkdirSync(path.join(tmp, 'custom-st-partial'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: stordtest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - arrays',
        '    - maybe',
        '    - newtype',
        '    - numbers',
        '    - partial',
        '    - st',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'custom-st-partial/Data.Array.ST.Partial.js'),
      [
        'export const peekImpl = (i, xs) => xs[i];',
        'export const pokeImpl = (i, a, xs) => {',
        '  xs[i] = typeof a === "number" ? a + 1000 : a;',
        '};',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Control.Monad.ST as ST',
        'import Control.Monad.ST.Ref as STRef',
        'import Data.Array as Array',
        'import Data.Array.ST as STArray',
        'import Data.Array.ST.Partial as STPartial',
        'import Data.Newtype (class Newtype)',
        'import Data.Number (infinity, isNaN, nan)',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        'import Partial.Unsafe (unsafePartial)',
        '',
        'data Item = IInt Int | IStr String',
        'derive instance Eq Item',
        'instance Show Item where',
        '  show (IInt n) = "I:" <> show n',
        '  show (IStr s) = "S:" <> s',
        '',
        'newtype Rank = Rank Int',
        'derive instance Newtype Rank _',
        'derive newtype instance Eq Rank',
        'derive newtype instance Ord Rank',
        'derive newtype instance Show Rank',
        '',
        'negZeroTag :: Number -> String',
        'negZeroTag x =',
        '  if isNaN x then "NaN"',
        '  else if x == 0.0 then (if (1.0 / x) < 0.0 then "-0.0" else "+0.0")',
        '  else show x',
        '',
        'stPartialInt :: Array Int -> Int',
        'stPartialInt xs = ST.run do',
        '  arr <- STArray.thaw xs',
        '  let alias = arr',
        '  let read0 = unsafePartial (STPartial.peek 0 alias)',
        '  a <- read0',
        '  u <- unsafePartial (STPartial.poke 0 (a + 10) arr)',
        '  b <- read0',
        '  ST.for 1 (Array.length xs) \\i -> unsafePartial do',
        '    v <- STPartial.peek i arr',
        '    STPartial.poke i (v * 2) arr',
        '  c <- unsafePartial (STPartial.peek 1 alias)',
        '  pure (if u == unit then a + b + c else -999)',
        '',
        'stPartialMulti :: String',
        'stPartialMulti = ST.run do',
        '  ns <- STArray.thaw [ nan, -0.0, infinity ]',
        '  ss <- STArray.thaw [ "a", "b" ]',
        '  bs <- STArray.thaw [ true, false ]',
        '  rs <- STArray.thaw [ { k: 1, v: "x" } ]',
        '  as <- STArray.thaw [ IInt 3, IStr "hi" ]',
        '  ws <- STArray.thaw [ Rank 5 ]',
        '  unsafePartial do',
        '    n0 <- STPartial.peek 0 ns',
        '    n1 <- STPartial.peek 1 ns',
        '    STPartial.poke 2 (-infinity) ns',
        '    n2 <- STPartial.peek 2 ns',
        '    STPartial.poke 1 "z" ss',
        '    s1 <- STPartial.peek 1 ss',
        '    STPartial.poke 0 false bs',
        '    b0 <- STPartial.peek 0 bs',
        '    r0 <- STPartial.peek 0 rs',
        '    STPartial.poke 0 (r0 { k = r0.k + 9 }) rs',
        '    r1 <- STPartial.peek 0 rs',
        '    STPartial.poke 0 (IStr "ok") as',
        '    a0 <- STPartial.peek 0 as',
        '    STPartial.poke 0 (Rank 99) ws',
        '    w0 <- STPartial.peek 0 ws',
        '    pure (negZeroTag n0 <> "," <> negZeroTag n1 <> "," <> show n2 <> "," <> s1 <> "," <> show b0 <> "," <> show r1.k <> r1.v <> "," <> show a0 <> "," <> show w0)',
        '',
        'ordIntCombo :: Int -> Int -> Int',
        'ordIntCombo a b = min 258 (max 0 (a - b)) + clamp (-5) 5 (b - a)',
        '',
        'ordNumSuite :: Number -> Number -> String',
        'ordNumSuite x y = negZeroTag (min x y) <> "/" <> negZeroTag (max x y)',
        '',
        'ordMutatedRef :: Int -> Int',
        'ordMutatedRef n = ST.run do',
        '  r <- STRef.new n',
        '  a <- STRef.read r',
        '  let m1 = min a 10',
        '  void (STRef.write 99 r)',
        '  b <- STRef.read r',
        '  pure (m1 + max b 50)',
        '',
        'ordForBound :: Int -> Int -> Int',
        'ordForBound a b = ST.run do',
        '  acc <- STRef.new 0',
        '  ST.for 0 (min a b) \\i -> void (STRef.modify (_ + i) acc)',
        '  STRef.read acc',
        '',
        'main :: Effect Unit',
        'main = do',
        '  log (show (stPartialInt [ 5, 7 ]))',
        '  log stPartialMulti',
        '  log (show [ ordIntCombo 400 100, ordIntCombo 5 10, ordIntCombo top 0, ordIntCombo bottom 0, ordForBound 10 4 ])',
        '  log (ordNumSuite nan 1.0 <> "|" <> ordNumSuite 1.0 nan <> "|" <> ordNumSuite (-0.0) 0.0 <> "|" <> ordNumSuite 0.0 (-0.0) <> "|" <> ordNumSuite (-infinity) infinity)',
        '  log (min "beta" "alpha" <> "," <> max "beta" "alpha" <> "," <> show (min \'z\' \'a\') <> "," <> show (max false true) <> "," <> show (min (Rank 9) (Rank 2)) <> "," <> show (ordMutatedRef 3))',
        '',
      ].join('\n'),
    );

    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--bundle', '--output', 'out-rel', '-q'],
      {
        cwd: tmp,
        encoding: 'utf8',
      },
    );
    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--dev', '--output', 'out-dev', '-q'],
      {
        cwd: tmp,
        encoding: 'utf8',
      },
    );

    const relOut = execFileSync(process.execPath, [path.join(tmp, 'out-rel/Main/main.mjs')], {
      encoding: 'utf8',
    });
    const bundleOut = execFileSync(
      process.execPath,
      [path.join(tmp, 'out-rel/Main/main.bundle.mjs')],
      { encoding: 'utf8' },
    );
    const devOut = execFileSync(process.execPath, [path.join(tmp, 'out-dev/Main/main.mjs')], {
      encoding: 'utf8',
    });

    assert.equal(relOut, devOut);
    assert.equal(bundleOut, devOut);
    assert.deepEqual(relOut.trim().split('\n'), [
      '34',
      'NaN,-0.0,-Infinity,z,false,10x,S:ok,99',
      '[253,5,253,-5,6]',
      '1.0/NaN|NaN/1.0|-0.0/-0.0|+0.0/+0.0|-Infinity/Infinity',
      "alpha,beta,'a',true,2,102",
    ]);

    // Verify generated Release JS uses direct indexing and deforested Ord comparisons.
    const relJs = fs.readFileSync(path.join(tmp, 'out-rel/Main/index.js'), 'utf8');
    assert.doesNotMatch(relJs, /Data_\$\$Array_ST_Partial/);
    assert.doesNotMatch(relJs, /ordInt\.compare/);
    assert.doesNotMatch(relJs, /ordNumber\.compare/);

    // Verify custom patched Data.Array.ST.Partial.js triggers SHA-256 fallback cleanly.
    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--ffi', 'custom-st-partial', '--output', 'out-patched', '-q'],
      { cwd: tmp, encoding: 'utf8' },
    );
    const patchedLines = execFileSync(
      process.execPath,
      [path.join(tmp, 'out-patched/Main/main.mjs')],
      { encoding: 'utf8' },
    )
      .trim()
      .split('\n');
    // Custom pokeImpl adds +1000 on numeric pokes: a=5, b=1015, c=1014 -> 2034.
    assert.equal(patchedLines[0], '2034');
  });
});

test('charAt+toCharCode fusion, Maybe if/else deforestation, and single-use local loop inlining inside ST.while', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: charlooptest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - arrays',
        '    - integers',
        '    - maybe',
        '    - numbers',
        '    - partial',
        '    - st',
        '    - strings',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Control.Monad.ST as ST',
        'import Control.Monad.ST.Ref as STRef',
        'import Data.Array as Array',
        'import Data.Array.ST as STArray',
        'import Data.Char (toCharCode)',
        'import Data.Int.Bits ((.&.))',
        'import Data.Maybe (Maybe(..), fromMaybe)',
        'import Data.Number (isNaN, nan)',
        'import Data.String.CodeUnits as SCU',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        'import Partial.Unsafe (unsafePartial)',
        '',
        'hashCase :: String -> Int',
        'hashCase s = go 0 5381',
        '  where',
        '  len = SCU.length s',
        '  go i h',
        '    | i >= len = h',
        '    | otherwise = case toCharCode <$> SCU.charAt i s of',
        '        Just c -> go (i + 1) (((h * 31) + c) .&. 536870911)',
        '        Nothing -> h',
        '',
        'hashFromMaybe :: String -> Int',
        'hashFromMaybe s = go 0 5381',
        '  where',
        '  len = SCU.length s',
        '  go i h',
        '    | i >= len = h',
        '    | otherwise =',
        '        let c = fromMaybe 0 (toCharCode <$> SCU.charAt i s)',
        '        in go (i + 1) (((h * 31) + c) .&. 536870911)',
        '',
        'scanRun :: Array Int -> Int -> Int -> Int',
        'scanRun input endPos start = go start',
        '  where',
        '  go i',
        '    | i >= endPos = i',
        '    | otherwise =',
        '        let b = unsafePartial (Array.unsafeIndex input i)',
        '        in if b == 44 || b == 10 then i else go (i + 1)',
        '',
        'whileWithScanner :: Array Int -> Int',
        'whileWithScanner input = ST.run do',
        '  posRef <- STRef.new 0',
        '  accRef <- STRef.new 0',
        '  let endPos = Array.length input',
        '  ST.while ((_ < endPos) <$> STRef.read posRef) do',
        '    p <- STRef.read posRef',
        '    let i = p * 2',
        '    let b = unsafePartial (Array.unsafeIndex input p)',
        '    if b == 44 then void (STRef.write (p + 1) posRef)',
        '    else do',
        '      let runEnd = scanRun input endPos (p + 1)',
        '      void (STRef.modify (_ + (runEnd - p) + (i - i)) accRef)',
        '      void (STRef.write runEnd posRef)',
        '  STRef.read accRef',
        '',
        'whileWithEscapingClosures :: Int -> Array Int',
        'whileWithEscapingClosures n = ST.run do',
        '  fns <- STArray.new',
        '  r <- STRef.new 0',
        '  ST.while ((_ < n) <$> STRef.read r) do',
        '    k <- STRef.read r',
        '    let addK x = x + k',
        '    void (STArray.push addK fns)',
        '    void (STRef.write (k + 1) r)',
        '  frozen <- STArray.unsafeFreeze fns',
        '  pure (map (\\f -> f 10) frozen)',
        '',
        'codePointEarly :: String -> Int -> Int',
        'codePointEarly s idx = case SCU.charAt idx s of',
        '  Nothing -> -1',
        '  Just c ->',
        '    let u0 = toCharCode c',
        '    in if u0 >= 55296 && u0 <= 56319 then u0 + 1 else u0',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let astral = "A\\x01F600Z"',
        '  let codes = map (\\idx -> fromMaybe (-1) (toCharCode <$> SCU.charAt idx astral)) [ -1, 0, 1, 2, 3, 4 ]',
        '  let early = map (codePointEarly astral) [ -1, 0, 1, 2, 3, 4 ]',
        '  log (show (hashCase "hello/world") <> "|" <> show (hashFromMaybe "hello/world") <> "|" <> show (hashCase "") <> "|" <> show (hashFromMaybe astral) <> "|" <> show (hashCase astral == hashFromMaybe astral))',
        '  log (show codes <> "|" <> show early)',
        '  log (show (whileWithScanner [ 65, 66, 44, 67, 68, 69, 10 ]) <> "|" <> show (whileWithEscapingClosures 4) <> "|" <> show (isNaN nan))',
        '',
      ].join('\n'),
    );

    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--bundle', '--output', 'out-rel', '-q'],
      {
        cwd: tmp,
        encoding: 'utf8',
      },
    );
    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--dev', '--output', 'out-dev', '-q'],
      {
        cwd: tmp,
        encoding: 'utf8',
      },
    );

    const relOut = execFileSync(process.execPath, [path.join(tmp, 'out-rel/Main/main.mjs')], {
      encoding: 'utf8',
    });
    const bundleOut = execFileSync(
      process.execPath,
      [path.join(tmp, 'out-rel/Main/main.bundle.mjs')],
      { encoding: 'utf8' },
    );
    const devOut = execFileSync(process.execPath, [path.join(tmp, 'out-dev/Main/main.mjs')], {
      encoding: 'utf8',
    });

    assert.equal(relOut, devOut);
    assert.equal(bundleOut, devOut);
    const lines = relOut.trim().split('\n');
    assert.equal(lines[1], '[-1,65,55357,56832,90,-1]|[-1,65,55358,56832,90,-1]');
    assert.equal(lines[2], '6|[10,11,12,13]|true');

    const relJs = fs.readFileSync(path.join(tmp, 'out-rel/Main/index.js'), 'utf8');
    // charAt + toCharCode fused directly to charCodeAt with zero 1-char substring allocation.
    assert.match(relJs, /\.charCodeAt\(/);
    assert.doesNotMatch(relJs, /\.charAt\(/);
    // Inner scanner in whileWithScanner is inlined directly with zero arrow closure allocation.
    const whileFnMatch = relJs.match(/const whileWithScanner = [\s\S]*?return accRef;\n\};/);
    assert.ok(whileFnMatch, 'whileWithScanner should be emitted');
    assert.doesNotMatch(whileFnMatch[0], /const go = \(/);
  });
});
