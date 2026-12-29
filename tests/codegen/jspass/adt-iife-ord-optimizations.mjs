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

test('verified-only charAt+toCharCode fusion preserves opaque records and patched FFI fallback', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.mkdirSync(path.join(tmp, 'custom-scu'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: charfusionguardtest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - maybe',
        '    - newtype',
        '    - refs',
        '    - strings',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'custom-scu/Data.String.CodeUnits.js'),
      [
        'export const _charAt = (just) => (nothing) => (i) => (s) =>',
        '  i >= 0 && i < s.length ? just("Z") : nothing;',
        'export const _indexOf = () => () => () => () => null;',
        'export const _indexOfStartingAt = () => () => () => () => () => null;',
        'export const _lastIndexOf = () => () => () => () => null;',
        'export const _lastIndexOfStartingAt = () => () => () => () => () => null;',
        'export const _toChar = () => () => () => null;',
        'export const countPrefix = () => () => 0;',
        'export const drop = (n) => (s) => s.substring(n);',
        'export const fromCharArray = (a) => a.join("");',
        'export const length = (s) => s.length;',
        'export const singleton = (c) => c;',
        'export const slice = (b) => (e) => (s) => s.slice(b, e);',
        'export const splitAt = (i) => (s) => ({ before: s.substring(0, i), after: s.substring(i) });',
        'export const take = (n) => (s) => s.substr(0, n);',
        'export const toCharArray = (s) => s.split("");',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Data.Char (toCharCode)',
        'import Data.Maybe (Maybe(..))',
        'import Data.Newtype (class Newtype, unwrap)',
        'import Data.String.CodeUnits as SCU',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        'import Effect.Ref as Ref',
        '',
        'newtype BoxWrap = BoxWrap { charAt :: Int -> Char }',
        'derive instance Newtype BoxWrap _',
        '',
        'data BoxAdt = BoxAdt { charAt :: Int -> Char, charCodeAt :: Int -> Int }',
        '',
        'readCharDirect :: { charAt :: Int -> Char } -> Int -> Int',
        'readCharDirect box i = toCharCode (box.charAt i)',
        '',
        'readCharTemp :: { charAt :: Int -> Char } -> Int -> Int',
        'readCharTemp box i =',
        '  let c = box.charAt i',
        '  in toCharCode c',
        '',
        'readCharDual :: { charAt :: Int -> Char, charCodeAt :: Int -> Int } -> Int -> Int',
        'readCharDual box i = toCharCode (box.charAt i)',
        '',
        'readCharNewtype :: BoxWrap -> Int -> Int',
        'readCharNewtype w i = toCharCode ((unwrap w).charAt i)',
        '',
        'readCharAdt :: BoxAdt -> Int -> Int',
        'readCharAdt (BoxAdt box) i =',
        '  let c = box.charAt i',
        '  in toCharCode c',
        '',
        'verifiedCode :: String -> Int -> Int',
        'verifiedCode s i = case SCU.charAt i s of',
        '  Nothing -> -1',
        '  Just c -> toCharCode c',
        '',
        'main :: Effect Unit',
        'main = do',
        "  b1Ref <- Ref.new { charAt: \\i -> if i == 0 then 'A' else 'B' }",
        "  b2Ref <- Ref.new { charAt: \\i -> if i == 0 then 'A' else 'B', charCodeAt: \\_ -> 9999 }",
        '  iRef <- Ref.new 0',
        '  b1 <- Ref.read b1Ref',
        '  b2 <- Ref.read b2Ref',
        '  idx <- Ref.read iRef',
        '  let r1 = readCharDirect b1 idx',
        '  let r2 = readCharTemp b1 (idx + 1)',
        '  let r3 = readCharDual b2 idx',
        '  let r4 = readCharNewtype (BoxWrap b1) idx',
        '  let r5 = readCharAdt (BoxAdt b2) (idx + 1)',
        '  let r6 = verifiedCode "AB" idx',
        '  let r7 = verifiedCode "AB" 99',
        '  log (show [ r1, r2, r3, r4, r5, r6, r7 ])',
        '',
      ].join('\n'),
    );

    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--bundle', '--output', 'out-rel', '-q'],
      { cwd: tmp, encoding: 'utf8' },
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

    assert.equal(relOut, '[65,66,65,65,66,65,-1]\n');
    assert.equal(relOut, devOut);
    assert.equal(bundleOut, devOut);

    const relJs = fs.readFileSync(path.join(tmp, 'out-rel/Main/index.js'), 'utf8');
    // Opaque record callers must retain `.charAt(...).charCodeAt(0)` and never fuse to `.charCodeAt`.
    assert.match(relJs, /b1\.charAt\(idx\)\.charCodeAt\(0\)/);
    assert.match(relJs, /b1\.charAt\(idx \+ 1 \| 0\)\.charCodeAt\(0\)/);
    assert.match(relJs, /b2\.charAt\(idx\)\.charCodeAt\(0\)/);
    assert.match(relJs, /b2\.charAt\(idx \+ 1 \| 0\)\.charCodeAt\(0\)/);
    assert.doesNotMatch(relJs, /\b(?:box|b1|b2)\.charCodeAt\(/);
    // Verified Data.String.CodeUnits.charAt + Data.Enum.toCharCode still fuses directly.
    const verifiedMatch = relJs.match(/const verifiedCode\$u = [\s\S]*?\n\};/);
    assert.ok(verifiedMatch, 'verifiedCode$u should be emitted');
    assert.match(verifiedMatch[0], /s\.charCodeAt\(i\)/);
    assert.doesNotMatch(verifiedMatch[0], /\.charAt\(/);

    // Patched Data.String.CodeUnits.js must fall back to custom FFI (`"Z"` -> 90).
    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--ffi', 'custom-scu', '--output', 'out-patched', '-q'],
      { cwd: tmp, encoding: 'utf8' },
    );
    const patchedOut = execFileSync(
      process.execPath,
      [path.join(tmp, 'out-patched/Main/main.mjs')],
      { encoding: 'utf8' },
    );
    assert.equal(patchedOut, '[65,66,65,65,66,90,-1]\n');
  });
});

test('MaybeDeforest, ProductDeforest, IifeSimplify, and pure-module InlineLocal preserve mutation and effect soundness', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: deforestsoundtest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - arrays',
        '    - maybe',
        '    - newtype',
        '    - numbers',
        '    - refs',
        '    - st',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/PureLocal.purs'),
      [
        'module PureLocal where',
        '',
        'import Prelude',
        '',
        '-- Pure module with zero Effect/ST/IIFEs: local non-recursive TCO loop',
        '-- bound to a `const` should still be inlined by `InlineLocal.inlineConstLocalCalls`.',
        'pureLocalLoop :: Int -> Int',
        'pureLocalLoop n =',
        '  let',
        '    go i acc',
        '      | i >= n = acc',
        '      | otherwise = go (i + 1) (acc + i)',
        '    res = go 0 0',
        '  in',
        '    res + res',
        '',
        '-- Escaping local arrow must remain a closure.',
        'pureEscaping :: Int -> Array (Int -> Int)',
        'pureEscaping k =',
        '  let f x = x + k',
        '  in [ f, f ]',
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
        'import Data.Array.ST as STArray',
        'import Data.Maybe (Maybe(..), isJust, isNothing)',
        'import Data.Newtype (class Newtype)',
        'import Data.Number (infinity, isNaN, nan)',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        'import Effect.Ref as Ref',
        'import PureLocal (pureEscaping, pureLocalLoop)',
        '',
        'data Tag = TA Int | TB String',
        'instance Show Tag where',
        '  show (TA n) = "A:" <> show n',
        '  show (TB s) = "B:" <> s',
        '',
        'newtype Wrap = Wrap Int',
        'derive instance Newtype Wrap _',
        'derive newtype instance Show Wrap',
        '',
        'negZeroTag :: Number -> String',
        'negZeroTag x =',
        '  if isNaN x then "NaN"',
        '  else if x == 0.0 then (if (1.0 / x) < 0.0 then "-0.0" else "+0.0")',
        '  else show x',
        '',
        '-- 1. STArray.pop / shift with ignored wildcard payload (both arm orders, ternary, compound &&).',
        'safePopWildcard :: Array Int -> Array Int',
        'safePopWildcard xs = ST.run do',
        '  arr <- STArray.thaw xs',
        '  m <- STArray.pop arr',
        '  case m of',
        '    Just _ -> void (STArray.push 999 arr)',
        '    _ -> void (STArray.push (-1) arr)',
        '  STArray.unsafeFreeze arr',
        '',
        'safePopWildcardRev :: Array Int -> Array Int',
        'safePopWildcardRev xs = ST.run do',
        '  arr <- STArray.thaw xs',
        '  m <- STArray.pop arr',
        '  case m of',
        '    Nothing -> void (STArray.push (-1) arr)',
        '    _ -> void (STArray.push 999 arr)',
        '  STArray.unsafeFreeze arr',
        '',
        'safeShiftAndTernary :: Boolean -> Array Int -> Array Int',
        'safeShiftAndTernary flag xs = ST.run do',
        '  arr <- STArray.thaw xs',
        '  m1 <- STArray.shift arr',
        '  let hadFirst = isJust m1',
        '  m2 <- STArray.pop arr',
        '  when (isNothing m2 && flag) (void (STArray.push 77 arr))',
        '  when hadFirst (void (STArray.push 88 arr))',
        '  STArray.unsafeFreeze arr',
        '',
        '-- 2. STArray.peek followed by STArray.poke before reading extracted value (multi-type + closure).',
        'safePeekThenPoke :: Array Int -> Int',
        'safePeekThenPoke xs = ST.run do',
        '  arr <- STArray.thaw xs',
        '  out <- STRef.new (-1)',
        '  m0 <- STArray.peek 0 arr',
        '  case m0 of',
        '    Just old0 -> do',
        '      void (STArray.poke 0 999 arr)',
        '      void (STRef.write old0 out)',
        '    _ -> void (STRef.write (-2) out)',
        '  STRef.read out',
        '',
        'safePeekClosure :: Array Int -> Int',
        'safePeekClosure xs = ST.run do',
        '  arr <- STArray.thaw xs',
        '  m0 <- STArray.peek 0 arr',
        '  let thunk = case m0 of',
        '        Just old0 -> \\_ -> old0',
        '        Nothing -> \\_ -> -9',
        '  void (STArray.poke 0 999 arr)',
        '  pure (thunk unit)',
        '',
        'safePeekMultiType :: String',
        'safePeekMultiType = ST.run do',
        '  ns <- STArray.thaw [ -0.0, nan, infinity ]',
        '  ss <- STArray.thaw [ "old" ]',
        '  bs <- STArray.thaw [ true ]',
        '  rs <- STArray.thaw [ { k: 1, s: "a" } ]',
        '  as <- STArray.thaw [ TA 7 ]',
        '  ws <- STArray.thaw [ Wrap 42 ]',
        '  mn <- STArray.peek 0 ns',
        '  ms <- STArray.peek 0 ss',
        '  mb <- STArray.peek 0 bs',
        '  mr <- STArray.peek 0 rs',
        '  ma <- STArray.peek 0 as',
        '  mw <- STArray.peek 0 ws',
        '  nOut <- case mn of',
        '    Just v -> void (STArray.poke 0 5.0 ns) *> pure (negZeroTag v)',
        '    _ -> pure "?"',
        '  sOut <- case ms of',
        '    Just v -> void (STArray.poke 0 "new" ss) *> pure v',
        '    _ -> pure "?"',
        '  bOut <- case mb of',
        '    Just v -> void (STArray.poke 0 false bs) *> pure (show v)',
        '    _ -> pure "?"',
        '  rOut <- case mr of',
        '    Just v -> void (STArray.poke 0 { k: 9, s: "z" } rs) *> pure (show v.k <> v.s)',
        '    _ -> pure "?"',
        '  aOut <- case ma of',
        '    Just v -> void (STArray.poke 0 (TB "x") as) *> pure (show v)',
        '    _ -> pure "?"',
        '  wOut <- case mw of',
        '    Just v -> void (STArray.poke 0 (Wrap 0) ws) *> pure (show v)',
        '    _ -> pure "?"',
        '  pure (nOut <> "," <> sOut <> "," <> bOut <> "," <> rOut <> "," <> aOut <> "," <> wOut)',
        '',
        '-- 3. Effect.Ref & STRef mutation before field read (dynamic, constant-Just, loop closure, self-return).',
        'effRefDynamic :: Boolean -> Effect (Array Int)',
        'effRefDynamic flag = do',
        '  r <- Ref.new 10',
        '  m <- if flag then Just <$> Ref.read r else pure Nothing',
        '  x <- case m of',
        '    Just old -> do',
        '      Ref.write 99 r',
        '      pure old',
        '    _ -> pure (-1)',
        '  v <- Ref.read r',
        '  pure [ x, v ]',
        '',
        'effRefConstJust :: Effect (Array Int)',
        'effRefConstJust = do',
        '  r <- Ref.new 10',
        '  m <- Just <$> Ref.read r',
        '  x <- case m of',
        '    Just old -> do',
        '      Ref.write 99 r',
        '      pure old',
        '    _ -> pure (-1)',
        '  v <- Ref.read r',
        '  pure [ x, v ]',
        '',
        'stRefLoopClosures :: Int -> Array Int',
        'stRefLoopClosures n = ST.run do',
        '  r <- STRef.new 0',
        '  fns <- STArray.new',
        '  ST.while ((_ < n) <$> STRef.read r) do',
        '    cur <- STRef.read r',
        '    let m = if cur >= 0 then Just cur else Nothing',
        '    case m of',
        '      Just v -> void (STArray.push (\\x -> x + v) fns)',
        '      Nothing -> pure unit',
        '    void (STRef.write (cur + 1) r)',
        '  frozen <- STArray.unsafeFreeze fns',
        '  pure (map (\\f -> f 100) frozen)',
        '',
        'stRefSelfReturn :: Boolean -> Maybe Int',
        'stRefSelfReturn flag = ST.run do',
        '  r <- STRef.new 10',
        '  m <- if flag then Just <$> STRef.read r else pure Nothing',
        '  case m of',
        '    Just _ -> do',
        '      void (STRef.write 99 r)',
        '      pure m',
        '    Nothing -> pure Nothing',
        '',
        '-- 4. E2E OrdDeforest: STRef.write between compare and consumer + guarded fall-through arms.',
        'ordWriteBetween :: Boolean -> Int -> Int',
        'ordWriteBetween flag initVal = ST.run do',
        '  r <- STRef.new initVal',
        '  if flag then do',
        '    a <- STRef.read r',
        '    let c = compare a 10',
        '    w <- STRef.write 99 r',
        '    pure (w + case c of',
        '      LT -> 1000',
        '      EQ -> 2000',
        '      GT -> 3000)',
        '  else pure 0',
        '',
        'ordGuardedInt :: Int -> Int -> Int -> Int',
        'ordGuardedInt x y z = 100 + case compare x y of',
        '  LT | z > 0 -> 1',
        '  EQ -> 2',
        '  _ ->',
        '    let fb = z + 4',
        '    in fb',
        '',
        'ordGuardedNum :: Number -> Number -> Int -> Int',
        'ordGuardedNum x y z = 100 + case compare x y of',
        '  LT | z > 0 -> 1',
        '  EQ -> 2',
        '  _ ->',
        '    let fb = z + 4',
        '    in fb',
        '',
        'main :: Effect Unit',
        'main = do',
        '  dT <- effRefDynamic true',
        '  dF <- effRefDynamic false',
        '  cJ <- effRefConstJust',
        '  let esc = map (\\f -> f 5) (pureEscaping 7)',
        '  log (show (safePopWildcard [ 10, 20 ]) <> "|" <> show (safePopWildcard []) <> "|" <> show (safePopWildcardRev [ 10, 20 ]) <> "|" <> show (safeShiftAndTernary true [ 1, 2, 3 ]))',
        '  log (show (safePeekThenPoke [ 10, 20 ]) <> "|" <> show (safePeekClosure [ 10, 20 ]) <> "|" <> safePeekMultiType)',
        '  log (show dT <> "|" <> show dF <> "|" <> show cJ <> "|" <> show (stRefLoopClosures 4) <> "|" <> show (stRefSelfReturn true))',
        '  log (show [ ordWriteBetween true 5, ordWriteBetween true 10, ordWriteBetween true 20, ordGuardedInt 1 2 5, ordGuardedInt 1 2 (-1), ordGuardedNum nan 1.0 5, ordGuardedNum (-0.0) 0.0 (-1), ordGuardedNum (-infinity) infinity (-1) ])',
        '  log (show (pureLocalLoop 10) <> "|" <> show esc)',
        '',
      ].join('\n'),
    );

    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--bundle', '--output', 'out-rel', '-q'],
      { cwd: tmp, encoding: 'utf8' },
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
      '[10,999]|[-1]|[10,999]|[2,88]',
      '10|10|-0.0,old,true,1a,A:7,42',
      '[10,99]|[-1,10]|[10,99]|[100,101,102,103]|(Just 10)',
      '[1099,2099,3099,101,103,109,102,103]',
      '90|[12,12]',
    ]);

    // Verify PureLocal.purs (pure module with zero IIFEs) inlined `go` via `hasLocalArrow`.
    const pureLocalJs = fs.readFileSync(path.join(tmp, 'out-rel/PureLocal/index.js'), 'utf8');
    const loopMatch = pureLocalJs.match(/const pureLocalLoop = [\s\S]*?\n\};/);
    assert.ok(loopMatch, 'pureLocalLoop should be emitted');
    assert.doesNotMatch(loopMatch[0], /const go = \(/);
    assert.match(loopMatch[0], /while \(true\)/);
  });
});

test('OrdDeforest AST unit: expression-level JsAssign mutations, guarded fall-through arms, and pickFresh collisions', async () => {
  const [JsAst, CoreFn, OrdDeforest, Emit, DataMaybe, DataTuple, NEA] = await Promise.all([
    import(path.join(ROOT, 'output/Purjs.JsAst/index.js')),
    import(path.join(ROOT, 'output/PureScript.Backend.Optimizer.CoreFn/index.js')),
    import(path.join(ROOT, 'output/Purjs.JsPass.OrdDeforest/index.js')),
    import(path.join(ROOT, 'output/Purjs.Printer.Emit/index.js')),
    import(path.join(ROOT, 'output/Data.Maybe/index.js')),
    import(path.join(ROOT, 'output/Data.Tuple/index.js')),
    import(path.join(ROOT, 'output/Data.Array.NonEmpty/index.js')),
  ]);

  const modMap = Emit.buildModVarMap(['Data.Ord']);
  const emit = (stmts) => stmts.map((s) => Emit.printStmtWith(modMap)(0)(s)).join('\n');
  const localVar = (s) =>
    JsAst.JsVar.create(
      CoreFn.Qualified.create(DataMaybe.Nothing.value)(JsAst.JsGenIdent.create(s)),
    );
  const ordIntCmp = (a, b) =>
    JsAst.JsCall.create(
      JsAst.JsCall.create(
        JsAst.JsProp.create(
          JsAst.JsVar.create(
            CoreFn.Qualified.create(DataMaybe.Just.create('Data.Ord'))(
              JsAst.JsUserIdent.create('ordInt'),
            ),
          ),
        )('compare'),
      )([JsAst.JsArrayVal.create(a)]),
    )([JsAst.JsArrayVal.create(b)]);
  const mkConst = (name, e) =>
    JsAst.JsConst.create(NEA.singleton(DataTuple.Tuple.create(JsAst.JsGenIdent.create(name))(e)));
  const mkLet = (name, e) =>
    JsAst.JsLet.create(
      NEA.singleton(
        DataTuple.Tuple.create(JsAst.JsGenIdent.create(name))(DataMaybe.Just.create(e)),
      ),
    );
  const mkRet = (e) => JsAst.JsReturn.create(DataMaybe.Just.create(e));
  const eqTag = (c, n) =>
    JsAst.JsBinary.create(JsAst.JsEq.value)(localVar(c))(JsAst.JsInt.create(n));
  const ordStub =
    'const $m$Data_Ord = { ordInt: { compare: (a) => (b) => a < b ? 0 : a === b ? 2 : 1 } };\n' +
    'const $runtime = { fail: () => { throw new Error("fail"); } };\n';
  const evalFn = (stmts, call) => new Function(`${ordStub}${emit(stmts)}\nreturn ${call};`)();

  // (a1) Expression-level JsAssign inside JsConst (`const w = r = 99;`) with 3 tag ifs.
  const fn3a = [
    mkConst(
      'f3a',
      JsAst.JsArrow.create([JsAst.JsGenIdent.create('flag')])([
        mkLet('r', JsAst.JsInt.create(5)),
        JsAst.JsIf.create(localVar('flag'))([
          mkConst('$c', ordIntCmp(localVar('r'), JsAst.JsInt.create(10))),
          mkConst('w', JsAst.JsAssign.create(localVar('r'))(JsAst.JsInt.create(99))),
          mkRet(
            JsAst.JsBinary.create(JsAst.JsAdd.value)(localVar('w'))(
              JsAst.JsCall.create(
                JsAst.JsArrow.create([])([
                  JsAst.JsIf.create(eqTag('$c', 0))([mkRet(JsAst.JsInt.create(1000))])([]),
                  JsAst.JsIf.create(eqTag('$c', 2))([mkRet(JsAst.JsInt.create(2000))])([]),
                  JsAst.JsIf.create(eqTag('$c', 1))([mkRet(JsAst.JsInt.create(3000))])([]),
                ]),
              )([]),
            ),
          ),
        ])([]),
        mkRet(JsAst.JsInt.create(0)),
      ]),
    ),
  ];
  const fn3aAfter = OrdDeforest.run(fn3a);
  assert.equal(evalFn(fn3a, 'f3a(true)'), 1099);
  assert.equal(evalFn(fn3aAfter, 'f3a(true)'), 1099);

  // (a2) Closure defined in outer block mutating `r` when called between compare and IIFE.
  const fn3aClosure = [
    mkConst(
      'f3ac',
      JsAst.JsArrow.create([JsAst.JsGenIdent.create('flag')])([
        mkLet('r', JsAst.JsInt.create(5)),
        mkConst(
          'bump',
          JsAst.JsArrow.create([])([
            JsAst.JsExprStmt.create(JsAst.JsAssign.create(localVar('r'))(JsAst.JsInt.create(99))),
          ]),
        ),
        JsAst.JsIf.create(localVar('flag'))([
          mkConst('$c', ordIntCmp(localVar('r'), JsAst.JsInt.create(10))),
          JsAst.JsExprStmt.create(JsAst.JsCall.create(localVar('bump'))([])),
          mkRet(
            JsAst.JsCall.create(
              JsAst.JsArrow.create([])([
                JsAst.JsIf.create(eqTag('$c', 0))([mkRet(JsAst.JsInt.create(1000))])([]),
                JsAst.JsIf.create(eqTag('$c', 2))([mkRet(JsAst.JsInt.create(2000))])([]),
                mkRet(JsAst.JsInt.create(3000)),
              ]),
            )([]),
          ),
        ])([]),
        mkRet(JsAst.JsInt.create(0)),
      ]),
    ),
  ];
  const fn3aClosureAfter = OrdDeforest.run(fn3aClosure);
  assert.equal(evalFn(fn3aClosure, 'f3ac(true)'), 1000);
  assert.equal(evalFn(fn3aClosureAfter, 'f3ac(true)'), 1000);

  // (b1) Guarded fall-through arm in matchOrdIifeBody (2 ifs + 2-stmt fallback).
  const fn3b = [
    mkConst(
      'f3b',
      JsAst.JsArrow.create([
        JsAst.JsGenIdent.create('x'),
        JsAst.JsGenIdent.create('y'),
        JsAst.JsGenIdent.create('z'),
      ])([
        mkConst('$c', ordIntCmp(localVar('x'), localVar('y'))),
        mkRet(
          JsAst.JsBinary.create(JsAst.JsAdd.value)(JsAst.JsInt.create(100))(
            JsAst.JsCall.create(
              JsAst.JsArrow.create([])([
                JsAst.JsIf.create(eqTag('$c', 0))([
                  JsAst.JsIf.create(
                    JsAst.JsBinary.create(JsAst.JsGt.value)(localVar('z'))(JsAst.JsInt.create(0)),
                  )([mkRet(JsAst.JsInt.create(1))])([]),
                ])([]),
                JsAst.JsIf.create(eqTag('$c', 2))([mkRet(JsAst.JsInt.create(2))])([]),
                mkConst('fb', JsAst.JsInt.create(3)),
                mkRet(localVar('fb')),
              ]),
            )([]),
          ),
        ),
      ]),
    ),
  ];
  const fn3bAfter = OrdDeforest.run(fn3b);
  assert.equal(evalFn(fn3b, 'f3b(1, 2, -1)'), 103);
  assert.equal(evalFn(fn3bAfter, 'f3b(1, 2, -1)'), 103);
  assert.equal(evalFn(fn3bAfter, 'f3b(1, 2, 5)'), 101);

  // (b2) Guarded fall-through arm in statement-position tryDeforestAt (2 ifs + fallback).
  const fn3bStmt = [
    mkConst(
      'f3bs',
      JsAst.JsArrow.create([
        JsAst.JsGenIdent.create('x'),
        JsAst.JsGenIdent.create('y'),
        JsAst.JsGenIdent.create('z'),
      ])([
        mkConst('$c', ordIntCmp(localVar('x'), localVar('y'))),
        JsAst.JsIf.create(eqTag('$c', 0))([
          JsAst.JsIf.create(
            JsAst.JsBinary.create(JsAst.JsGt.value)(localVar('z'))(JsAst.JsInt.create(0)),
          )([mkRet(JsAst.JsInt.create(1))])([]),
        ])([]),
        JsAst.JsIf.create(eqTag('$c', 2))([mkRet(JsAst.JsInt.create(2))])([]),
        mkRet(JsAst.JsInt.create(3)),
      ]),
    ),
  ];
  const fn3bStmtAfter = OrdDeforest.run(fn3bStmt);
  assert.equal(evalFn(fn3bStmt, 'f3bs(1, 2, -1)'), 3);
  assert.equal(evalFn(fn3bStmtAfter, 'f3bs(1, 2, -1)'), 3);

  // (c) pickFresh collision when `$c$l` already exists in scope.
  const fn3c = [
    mkConst(
      'f3c',
      JsAst.JsArrow.create([JsAst.JsGenIdent.create('x'), JsAst.JsGenIdent.create('y')])([
        mkConst('$c$l', JsAst.JsInt.create(42)),
        mkConst(
          '$c',
          ordIntCmp(
            JsAst.JsBinary.create(JsAst.JsAdd.value)(localVar('x'))(JsAst.JsInt.create(1)),
            localVar('y'),
          ),
        ),
        JsAst.JsIf.create(eqTag('$c', 0))([mkRet(localVar('$c$l'))])([]),
        JsAst.JsIf.create(eqTag('$c', 2))([mkRet(JsAst.JsInt.create(2))])([]),
        mkRet(JsAst.JsInt.create(3)),
      ]),
    ),
  ];
  const fn3cAfter = OrdDeforest.run(fn3c);
  assert.equal(evalFn(fn3c, 'f3c(1, 5)'), 42);
  assert.equal(evalFn(fn3cAfter, 'f3c(1, 5)'), 42);
  assert.match(emit(fn3cAfter), /const \$c\$l\$1 = /);
});

test('Scope.pickFresh and renameColliding* check rendered JS names across JsIdent constructors, and MaybeDeforest avoids m_f1 shadowing/SyntaxError', async () => {
  const Scope = await import(path.join(ROOT, 'output/Purjs.JsPass.Scope/index.js'));
  const JsAst = await import(path.join(ROOT, 'output/Purjs.JsAst/index.js'));
  const DataSet = await import(path.join(ROOT, 'output/Data.Set/index.js'));
  const DataMaybe = await import(path.join(ROOT, 'output/Data.Maybe/index.js'));
  const DataTuple = await import(path.join(ROOT, 'output/Data.Tuple/index.js'));
  const NonEmptyArray = await import(path.join(ROOT, 'output/Data.Array.NonEmpty/index.js'));
  const CoreFn = await import(
    path.join(ROOT, 'output/PureScript.Backend.Optimizer.CoreFn/index.js')
  );

  const ordIdent = JsAst.ordJsIdent;
  const setFrom = (ids) => ids.reduce((s, id) => DataSet.insert(ordIdent)(id)(s), DataSet.empty);
  const localVarId = (id) =>
    JsAst.JsVar.create(CoreFn.Qualified.create(DataMaybe.Nothing.value)(id));

  // 1. pickFresh collides across JsUserIdent and JsSuffixedIdent by rendered JS name.
  const userMf1 = JsAst.JsUserIdent.create('m_f1');
  const suffCl = JsAst.JsSuffixedIdent.create('c')('l');
  const usedMixed = setFrom([userMf1, suffCl]);
  assert.equal(JsAst.identToString(Scope.pickFresh(usedMixed)('m_f1')), 'm_f1$1');
  assert.equal(JsAst.identToString(Scope.pickFresh(usedMixed)('c$l')), 'c$l$1');

  // 2. renameCollidingDecls and renameCollidingInitAndExpr detect rendered-name collisions
  //    between JsUserIdent("x") in forbidden and JsGenIdent("x") in body/init.
  const userX = JsAst.JsUserIdent.create('x');
  const genX = JsAst.JsGenIdent.create('x');
  const declGenX = JsAst.JsConst.create(
    NonEmptyArray.singleton(DataTuple.Tuple.create(genX)(JsAst.JsInt.create(7))),
  );
  const renamedBody = Scope.renameCollidingDecls(setFrom([userX]))(setFrom([userX]))([
    declGenX,
    JsAst.JsReturn.create(DataMaybe.Just.create(localVarId(genX))),
  ]);
  assert.notEqual(JsAst.identToString(NonEmptyArray.head(renamedBody[0].value0).value0), 'x');
  const renamedInit = Scope.renameCollidingInitAndExpr(setFrom([userX]))(setFrom([userX]))([
    declGenX,
  ])(localVarId(genX));
  const renamedInitId = JsAst.identToString(NonEmptyArray.head(renamedInit.init[0].value0).value0);
  assert.notEqual(renamedInitId, 'x');
  assert.equal(JsAst.identToString(renamedInit.expr.value0.value1), renamedInitId);

  // 3. E2E PureScript regressions for all 3 m_f1 MaybeDeforest probes vs official purs 0.15.15.
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: mf1collision',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - maybe',
        '    - arrays',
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
        'import Control.Monad.ST as ST',
        'import Data.Array.ST as STArray',
        'import Data.Maybe (Maybe(..))',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        '',
        '-- Case 1: outer m_f1 must not be shadowed by hoisted field temp from m <- STArray.peek',
        'probeSilentShadow :: Array Int -> Int',
        'probeSilentShadow xs = ST.run do',
        '  arr <- STArray.thaw xs',
        '  m_f1 <- STArray.length arr',
        '  m <- STArray.peek 0 arr',
        '  case m of',
        '    Just v -> do',
        '      void (STArray.poke 0 99 arr)',
        '      pure (v + m_f1)',
        '    Nothing -> pure m_f1',
        '',
        '-- Case 2: m_f1 declared inside the Just branch must not collide with hoisted temp',
        'probeSameBranch :: Array Int -> Int',
        'probeSameBranch xs = ST.run do',
        '  arr <- STArray.thaw xs',
        '  m <- STArray.peek 0 arr',
        '  case m of',
        '    Just v -> do',
        '      void (STArray.poke 0 99 arr)',
        '      m_f1 <- STArray.length arr',
        '      pure (v + m_f1)',
        '    Nothing -> pure (-1)',
        '',
        '-- Case 3: earlier m_f1 dead after m must not cause SyntaxError in tryRewriteSingleIf',
        'probeMf1Collision :: Array Int -> Int',
        'probeMf1Collision xs = ST.run do',
        '  arr <- STArray.thaw xs',
        '  m_f1 <- STArray.length arr',
        '  void (STArray.push m_f1 arr)',
        '  m <- STArray.peek 0 arr',
        '  case m of',
        '    Nothing -> pure (-1)',
        '    Just v -> do',
        '      void (STArray.poke 0 99 arr)',
        '      pure (v * 3)',
        '',
        'main :: Effect Unit',
        'main = log $ show (probeSilentShadow [ 10, 20 ])',
        '  <> "|" <> show (probeSameBranch [ 10, 20 ])',
        '  <> "|" <> show (probeMf1Collision [ 10, 20 ])',
        '  <> "|" <> show (probeSilentShadow [])',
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
    const bundleOut = execFileSync(
      process.execPath,
      [path.join(tmp, 'out-rel/Main/main.bundle.mjs')],
      { encoding: 'utf8' },
    );

    assert.equal(outputs['out-rel'], '12|12|30|0\n');
    assert.equal(outputs['out-dev'], '12|12|30|0\n');
    assert.equal(bundleOut, '12|12|30|0\n');
  });
});

test('IifeSimplify.runFinal flattens multi-return const IIFEs and ST.while cond IIFEs across types', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: multiretflattentest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - arrays',
        '    - maybe',
        '    - newtype',
        '    - numbers',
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
        'import Control.Monad.ST as ST',
        'import Control.Monad.ST.Ref as STRef',
        'import Data.Array as Array',
        'import Data.Maybe (Maybe(..))',
        'import Data.Newtype (class Newtype, unwrap)',
        'import Data.Number (infinity, isNaN, nan)',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        '',
        'data Mode = MZero | MSub | MUp | MPaeth',
        'newtype BoxNum = BoxNum Number',
        'derive instance Newtype BoxNum _',
        '',
        'classify :: Mode -> Int -> Array Int -> Int',
        'classify mode n xs = ST.run do',
        '  accRef <- STRef.new 0',
        '  iRef <- STRef.new 0',
        '  ST.while',
        '    ( do',
        '        i <- STRef.read iRef',
        '        if i < n then do',
        '          case Array.index xs i of',
        '            Just v -> pure (v >= 0)',
        '            Nothing -> pure false',
        '        else pure false',
        '    )',
        '    ( do',
        '        i <- STRef.read iRef',
        '        acc <- STRef.read accRef',
        '        let',
        '          delta = case mode of',
        '            MZero -> i + 1',
        '            MSub ->',
        '              let base = i * 2',
        '              in if base > 4 then base - 3 else base + 1',
        '            MUp ->',
        '              let base = i * 3',
        '              in if base == 0 then 7 else base',
        '            MPaeth ->',
        '              let',
        '                a = i + 1',
        '                b = i * 2',
        '                p = a + b',
        '              in if p > 5 then p - a else p + b',
        '        void (STRef.write (acc + delta) accRef)',
        '        void (STRef.write (i + 1) iRef)',
        '    )',
        '  STRef.read accRef',
        '',
        'numBranch :: Int -> Number -> String',
        'numBranch k x =',
        '  let',
        '    r :: BoxNum',
        '    r = case k of',
        '      0 -> BoxNum (if x == 0.0 then -0.0 else x)',
        '      1 -> BoxNum (x + nan)',
        '      2 -> BoxNum (x + infinity)',
        '      _ -> BoxNum (x * 2.5)',
        '    v = unwrap r',
        '  in',
        '    if isNaN v then "NaN"',
        '    else if v == 0.0 then (if (1.0 / v) < 0.0 then "-0.0" else "+0.0")',
        '    else show v',
        '',
        'recBranch :: Int -> String -> { tag :: String, ok :: Boolean }',
        'recBranch k s =',
        '  let',
        '    chosen = case k of',
        '      0 -> let t = s <> ":0" in { tag: t, ok: true }',
        '      1 -> let t = s <> ":1" in { tag: t, ok: false }',
        '      _ -> let t = s <> ":x" in { tag: t, ok: true }',
        '  in chosen',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let xs = [ 1, 2, 3, -1, 5 ]',
        '  let r1 = show [ classify MZero 5 xs, classify MSub 5 xs, classify MUp 5 xs, classify MPaeth 5 xs ]',
        '  let r2 = numBranch 0 0.0 <> "," <> numBranch 1 1.0 <> "," <> numBranch 2 1.0 <> "," <> numBranch 3 2.0',
        '  let r3 = (recBranch 0 "a").tag <> "," <> (recBranch 1 "b").tag <> "," <> show (recBranch 1 "b").ok',
        '  log (r1 <> "|" <> r2 <> "|" <> r3)',
        '',
      ].join('\n'),
    );

    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--bundle', '--output', 'out-rel', '-q'],
      { cwd: tmp, encoding: 'utf8' },
    );
    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--dev', '--output', 'out-dev', '-q'],
      { cwd: tmp, encoding: 'utf8' },
    );

    const relOut = execFileSync(process.execPath, [path.join(tmp, 'out-rel/Main/main.mjs')], {
      encoding: 'utf8',
    });
    const devOut = execFileSync(process.execPath, [path.join(tmp, 'out-dev/Main/main.mjs')], {
      encoding: 'utf8',
    });
    assert.equal(relOut, devOut);

    const relJs = fs.readFileSync(path.join(tmp, 'out-rel/Main/index.js'), 'utf8');
    const classifyMatch = relJs.match(/const classify\$u = [\s\S]*?\n\};/);
    assert.ok(classifyMatch, 'classify$u should be emitted');
    assert.doesNotMatch(
      classifyMatch[0],
      /\(\(\) => \{/,
      'classify$u should flatten both while-cond and multi-return const IIFEs',
    );
  });
});

test('Wave 4 passes (EffectDesugar, TernaryUnbox/ScalarSplit, CodePoints, Hoist, CharFuse, OrdDeforest) preserve multi-type & mutation semantics', () => {
  withTempDir((tmp) => {
    const srcDir = path.join(tmp, 'src');
    fs.mkdirSync(srcDir, { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: wave4test',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - arrays',
        '    - enums',
        '    - integers',
        '    - maybe',
        '    - newtype',
        '    - numbers',
        '    - st',
        '    - strings',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(srcDir, 'Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Control.Monad.ST as ST',
        'import Control.Monad.ST.Ref as STRef',
        'import Data.Array as Array',
        'import Data.Array.ST as STArray',
        'import Data.Char (toCharCode)',
        'import Data.Enum (toEnum)',
        'import Data.Int.Bits ((.&.))',
        'import Data.Maybe (Maybe(..), fromMaybe)',
        'import Data.Newtype (class Newtype, unwrap)',
        'import Data.Number (infinity, isNaN, nan)',
        'import Data.String.CodePoints as CP',
        'import Data.String.CodeUnits as SCU',
        'import Data.String.Pattern (Pattern(..))',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        '',
        'newtype TagNum = TagNum Number',
        'derive instance Newtype TagNum _',
        '',
        'data Tok = TInt Int | TStr String | TBool Boolean | TRec { k :: Int, v :: String }',
        '',
        'showTok :: Tok -> String',
        'showTok = case _ of',
        '  TInt n -> "I:" <> show n',
        '  TStr s -> "S:" <> s',
        '  TBool b -> "B:" <> show b',
        '  TRec r -> "R:" <> show r.k <> ":" <> r.v',
        '',
        'numTag :: Number -> String',
        'numTag x =',
        '  if isNaN x then "NaN"',
        '  else if x == 0.0 then (if (1.0 / x) < 0.0 then "-0.0" else "+0.0")',
        '  else show x',
        '',
        '-- 1. Non-adjacent and embedded STArray.peek (TernaryUnbox) + mutation before consumer (ScalarSplit)',
        'peekMultiUnbox :: Array Int -> Array Int',
        'peekMultiUnbox xs = ST.run do',
        '  out <- STArray.new',
        '  let n = Array.length xs',
        '  ST.for 0 n \\i -> do',
        '    ma <- STArray.peek (i - 1) out',
        '    mb <- STArray.peek (i - 2) out',
        '    mc <- STArray.peek (i - 3) out',
        '    let a = fromMaybe 0 ma',
        '    let b = fromMaybe 0 mb',
        '    let c = fromMaybe 0 mc',
        '    let x = fromMaybe 0 (Array.index xs i)',
        '    void (STArray.push (((x + a + b + c) .&. 255)) out)',
        '  STArray.unsafeFreeze out',
        '',
        'peekMutateMultiType :: String',
        'peekMutateMultiType = ST.run do',
        '  ns <- STArray.thaw [ -0.0, nan, -infinity, infinity ]',
        '  ss <- STArray.thaw [ "ok", "hi\\x1F600" ]',
        '  bs <- STArray.thaw [ true, false ]',
        '  rs <- STArray.thaw [ { k: 7, v: "a" } ]',
        '  ts <- STArray.thaw [ TInt 3, TStr "z", TBool false, TRec { k: 2, v: "q" } ]',
        '  ws <- STArray.thaw [ TagNum (-0.0) ]',
        '  mn <- STArray.peek 0 ns',
        '  mnNan <- STArray.peek 1 ns',
        '  ms <- STArray.peek 1 ss',
        '  mb <- STArray.peek 0 bs',
        '  mr <- STArray.peek 0 rs',
        '  mt <- STArray.peek 3 ts',
        '  mw <- STArray.peek 0 ws',
        '  void (STArray.poke 0 99.0 ns)',
        '  void (STArray.poke 1 99.0 ns)',
        '  void (STArray.poke 1 "MUT" ss)',
        '  void (STArray.poke 0 false bs)',
        '  void (STArray.poke 0 { k: 99, v: "MUT" } rs)',
        '  void (STArray.poke 3 (TInt 99) ts)',
        '  void (STArray.poke 0 (TagNum 99.0) ws)',
        '  pure',
        '    ( numTag (fromMaybe 1.0 mn)',
        '        <> "," <> numTag (fromMaybe 1.0 mnNan)',
        '        <> "," <> fromMaybe "?" ms',
        '        <> "," <> show (fromMaybe false mb)',
        '        <> "," <> show (fromMaybe { k: 0, v: "" } mr).k',
        '        <> "," <> showTok (fromMaybe (TInt 0) mt)',
        '        <> "," <> numTag (unwrap (fromMaybe (TagNum 1.0) mw))',
        '    )',
        '',
        '-- 2. CharFuse in if-condition and push argument + CodeUnits contains/indexOf/lastIndexOf',
        'countIdentAndPush :: String -> { cnt :: Int, codes :: Array Int, find :: String }',
        'countIdentAndPush s = ST.run do',
        '  out <- STArray.new',
        '  cntRef <- STRef.new 0',
        '  let n = SCU.length s',
        '  ST.for 0 n \\i -> do',
        '    case SCU.charAt i s of',
        '      Just ch -> do',
        '        when (toCharCode ch >= 97 && toCharCode ch <= 122) do',
        '          void (STRef.modify (_ + 1) cntRef)',
        '        void (STArray.push (toCharCode ch) out)',
        '      Nothing -> pure unit',
        '  cnt <- STRef.read cntRef',
        '  codes <- STArray.unsafeFreeze out',
        '  let',
        '    pat = Pattern "b"',
        '    find =',
        '      show (SCU.contains pat s)',
        '        <> ":" <> show (SCU.indexOf pat s)',
        '        <> ":" <> show (SCU.lastIndexOf pat s)',
        '  pure { cnt, codes, find }',
        '',
        '-- 3. CodePoints BMP fast path, astral pairs, >4096 chunks, literal []/[c1]/[c1,c2]',
        'codePointsRoundTrip :: String',
        'codePointsRoundTrip =',
        '  let',
        '    sMix = "A\\x00E9\\x1F600z"',
        '    cpsMix = CP.toCodePointArray sMix',
        '    rtMix = CP.fromCodePointArray cpsMix == sMix',
        "    cp65 = fromMaybe (CP.codePointFromChar '?') (toEnum 65)",
        "    cpEmoji = fromMaybe (CP.codePointFromChar '?') (toEnum 0x1F600)",
        '    lit0 = CP.fromCodePointArray []',
        '    lit1 = CP.fromCodePointArray [ cp65 ]',
        '    lit2 = CP.fromCodePointArray [ cp65, cpEmoji ]',
        '    bigBmp = CP.fromCodePointArray (Array.replicate 5000 cp65)',
        '    bigAstral = CP.fromCodePointArray (Array.replicate 4500 cp65 <> [ cpEmoji ] <> Array.replicate 100 cp65)',
        '  in',
        '    show rtMix',
        '      <> "|" <> show (Array.length cpsMix)',
        '      <> "|" <> show (SCU.length lit0)',
        '      <> "|" <> lit1',
        '      <> "|" <> show (CP.length lit2)',
        '      <> "|" <> show (SCU.length bigBmp)',
        '      <> "|" <> show (CP.length bigAstral)',
        '',
        '-- 4. Empty-body ST.while, multi-branch ST.run, OrdDeforest 3-way & IEEE-754, Hoist mutation guard',
        'scanWhileEmpty :: Array Int -> Int',
        'scanWhileEmpty xs = ST.run do',
        '  let n = Array.length xs',
        '  if n == 0 then pure 0',
        '  else do',
        '    kRef <- STRef.new 0',
        '    sumRef <- STRef.new 0',
        '    ST.while',
        '      ( do',
        '          k <- STRef.read kRef',
        '          if k >= n then pure false',
        '          else do',
        '            let v = fromMaybe 0 (Array.index xs k)',
        '            if v >= 0 then do',
        '              void (STRef.modify (_ + v) sumRef)',
        '              void (STRef.write (k + 1) kRef)',
        '              pure true',
        '            else pure false',
        '      )',
        '      (pure unit)',
        '    STRef.read sumRef',
        '',
        'cmp3Num :: Number -> Number -> Int',
        'cmp3Num a b = case compare a b of',
        '  LT -> -1',
        '  EQ -> 0',
        '  GT -> 1',
        '',
        'cmp3Int :: Int -> Int -> Int',
        'cmp3Int a b = case compare a b of',
        '  LT -> 10',
        '  EQ -> 20',
        '  GT -> 30',
        '',
        'ordEdgeCases :: String',
        'ordEdgeCases =',
        '  let',
        '    mn1 = min nan 1.0',
        '    mx1 = max 1.0 nan',
        '    mn2 = min (-0.0) 0.0',
        '    mx2 = max (-infinity) infinity',
        '    mnI = min 10 (-5)',
        '    mxS = max "alpha" "beta"',
        '    mnB = min true false',
        '    c3 = [ cmp3Num nan 1.0, cmp3Num 1.0 nan, cmp3Num (-0.0) 0.0, cmp3Int 1 2, cmp3Int 2 2, cmp3Int 3 2 ]',
        '  in',
        '    numTag mn1 <> "," <> numTag mx1 <> "," <> numTag mn2 <> "," <> numTag mx2',
        '      <> "," <> show mnI <> "," <> mxS <> "," <> show mnB <> "," <> show c3',
        '',
        'hoistOrderGuard :: Array Int -> Int',
        'hoistOrderGuard initArr = ST.run do',
        '  arr <- STArray.thaw initArr',
        '  x0 <- fromMaybe 0 <$> STArray.peek 0 arr',
        '  delta <- do',
        '    void (STArray.poke 0 999 arr)',
        '    pure 1',
        '  pure (x0 + delta)',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let p1 = peekMultiUnbox [ 1, 2, 3, 4, 5 ]',
        '  let c1 = countIdentAndPush "ab1b"',
        '  log (show p1 <> "|" <> peekMutateMultiType)',
        '  log (show c1.cnt <> "|" <> show c1.codes <> "|" <> c1.find)',
        '  log (codePointsRoundTrip <> "|" <> show (scanWhileEmpty [ 3, 4, 5, -1, 9 ]) <> "|" <> show (scanWhileEmpty []))',
        '  log (ordEdgeCases <> "|" <> show (hoistOrderGuard [ 10, 20 ]))',
        '',
      ].join('\n'),
    );

    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--bundle', '--output', 'out-rel', '-q'],
      { cwd: tmp, encoding: 'utf8' },
    );
    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--dev', '--output', 'out-dev', '-q'],
      { cwd: tmp, encoding: 'utf8' },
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
    assert.equal(
      relOut,
      [
        '[1,3,7,15,30]|-0.0,NaN,hi\u{1F600},true,7,R:2:q,-0.0',
        '3|[97,98,49,98]|true:(Just 1):(Just 3)',
        'true|4|0|A|2|5000|4601|12|0',
        '1.0,1.0,-0.0,Infinity,-5,beta,false,[1,1,0,10,20,30]|11',
        '',
      ].join('\n'),
    );

    const relJs = fs.readFileSync(path.join(tmp, 'out-rel/Main/index.js'), 'utf8');
    const peekFn = relJs.match(/const peekMultiUnbox = [\s\S]*?\n\};/);
    assert.ok(peekFn, 'peekMultiUnbox should be emitted');
    assert.doesNotMatch(peekFn[0], /\{ _1:/, 'peekMultiUnbox should deforest all Just boxes');

    const charFn = relJs.match(/const countIdentAndPush = [\s\S]*?\n\};/);
    assert.ok(charFn, 'countIdentAndPush should be emitted');
    assert.doesNotMatch(charFn[0], /\.charAt\(/, 'countIdentAndPush should fuse charAt+toCharCode');

    const scanFn = relJs.match(/const scanWhileEmpty = [\s\S]*?\n\};/);
    assert.ok(scanFn, 'scanWhileEmpty should be emitted');
    assert.doesNotMatch(
      scanFn[0],
      /\$wcond/,
      'empty-body ST.while should use direct break/continue without $wcond',
    );
    assert.doesNotMatch(
      scanFn[0],
      /return \(\) =>/,
      'multi-branch ST.run should flatten without allocating inner thunks',
    );

    assert.doesNotMatch(
      relJs,
      /Data_Ordering/,
      'cmp3Num and cmp3Int should deforest all Data.Ordering values',
    );
  });
});
