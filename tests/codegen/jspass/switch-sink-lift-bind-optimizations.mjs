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
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-hswave-'));
  try {
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(dir, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: hswavetest',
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

test('SwitchLower, branchless Euclidean mod, fromCodePointArraySlice, fromCharArray/joinWith, and arrayBind/foldr fusion preserve multi-type semantics', () => {
  const mainPurs = `module Main where

import Prelude
import Control.Monad.ST (ST)
import Control.Monad.ST as ST
import Control.Monad.ST.Ref as STRef
import Data.Array as Array
import Data.Array.ST (STArray)
import Data.Array.ST as STArray
import Data.Foldable (foldMap, foldr)
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Number (infinity, isNaN, nan)
import Data.String as Str
import Data.String.CodePoints as CP
import Data.String.CodeUnits as SCU
import Effect (Effect)
import Effect.Console (log)

-- 6-constructor ADT to trigger SwitchLower jump table across mixed payloads.
data Ast
  = LitI Int
  | LitN Number
  | LitS String
  | LitB Boolean
  | PairNode { left :: Ast, right :: Ast }
  | TagWrap WrappedVal

newtype WrappedVal = WrappedVal Int

evalAst :: Ast -> String
evalAst = case _ of
  LitI n -> "I:" <> show n
  LitN x -> "N:" <> (if isNaN x then "NaN" else if x == 0.0 && (1.0 / x < 0.0) then "-0.0" else show x)
  LitS s -> "S:" <> s
  LitB b -> "B:" <> show b
  PairNode r -> "P(" <> evalAst r.left <> "," <> evalAst r.right <> ")"
  TagWrap (WrappedVal k) -> "W:" <> show k

-- String literal switch dispatch.
classifyToken :: String -> Int
classifyToken = case _ of
  "let" -> 1
  "in" -> 2
  "if" -> 3
  "then" -> 4
  "else" -> 5
  "case" -> 6
  _ -> 0

-- Switch-eligible chain inside a loop with early exit (ensures unlabeled break safety).
scanLoop :: Array Int -> Int
scanLoop xs = ST.run do
  acc <- STRef.new 0
  idx <- STRef.new 0
  let n = Array.length xs
  ST.while (map (_ < n) (STRef.read idx)) do
    i <- STRef.read idx
    let v = fromMaybe (-1) (Array.index xs i)
    case v of
      10 -> void (STRef.modify (_ + 1) acc)
      20 -> void (STRef.modify (_ + 2) acc)
      30 -> void (STRef.modify (_ + 3) acc)
      40 -> void (STRef.modify (_ + 4) acc)
      50 -> void (STRef.write n idx)
      _ -> void (STRef.modify (_ + 100) acc)
    void (STRef.modify (_ + 1) idx)
  STRef.read acc

-- Branchless Euclidean mod on positive non-power-of-two and boundary Int32 inputs.
modTests :: Int -> String
modTests x =
  show (mod x 3)
    <> "," <> show (mod x 10000007)
    <> "," <> show (mod x 2147483647)
    <> "," <> show (mod x 8)
    <> "," <> show (mod x 1)
    <> "," <> show (mod x 0)

-- Dynamic runtime intMod including negative divisors and MIN_INT.
dynMod :: Int -> Int -> Int
dynMod a b = mod a b

-- Code point slice fusion: empty, 1..8 BMP, >8 BMP, astral emoji, negative/OOB bounds.
sliceTest :: String -> Int -> Int -> String
sliceTest s lo hi =
  let cps = CP.toCodePointArray s
  in CP.fromCodePointArray (Array.slice lo hi cps)

-- Literal char array and string join flattening.
literalJoins :: Char -> Char -> Char -> String
literalJoins a b c =
  SCU.fromCharArray []
    <> "|" <> SCU.fromCharArray [ a ]
    <> "|" <> SCU.fromCharArray [ a, b, c ]
    <> "|" <> Str.joinWith "" [ "x", "y", "z" ]
    <> "|" <> Str.joinWith "-" [ "a", "b", "c" ]

-- arrayBind (concatMap / mapMaybe), Array.length (Array.filter), backward foldr over map+filter.
arrayFusionTest :: Array Int -> String
arrayFusionTest xs =
  let
    mapped = xs >>= \\x -> if mod x 2 == 0 then [ x * 10 ] else []
    doubled = xs >>= \\x -> if x > 0 then [ x, x + 1 ] else []
    cnt = Array.length (Array.filter (\\x -> x > 2) xs)
    folded = foldr (\\s acc -> s <> "," <> acc) "" (map show (Array.filter (\\x -> x >= 2) xs))
    numFold = foldr (\\x acc -> x + acc) 0.0 (map (\\n -> if n == 0 then (-0.0) else 0.5) xs)
  in
    show mapped <> "|" <> show doubled <> "|" <> show cnt <> "|" <> folded <> "|" <> show numFold

-- Mutual recursion with Monoid superclass projection (DictCse + sinkDictLetsAcrossAbs).
data Tree a = Leaf a | Branch (Array (Tree a))

queryTree :: forall m a. Monoid m => (a -> m) -> Tree a -> m
queryTree f = case _ of
  Leaf x -> f x
  Branch ts -> queryForest f ts

queryForest :: forall m a. Monoid m => (a -> m) -> Array (Tree a) -> m
queryForest f = foldMap (queryTree f)

-- Closed record TCO with cold-path bare record escape and LetSplit Maybe scalarization.
type ScanState = { input :: String, len :: Int, pos :: Int }

skipColdHelper :: ScanState -> ScanState
skipColdHelper st = st { pos = st.pos + 2 }

skipWs :: ScanState -> ScanState
skipWs st0 = go st0
  where
  go st =
    case (if st.pos < st.len then SCU.charAt st.pos st.input else Nothing) of
      Nothing -> st
      Just ' ' -> go (st { pos = st.pos + 1 })
      Just '\\t' -> go (st { pos = st.pos + 1 })
      Just '\\n' -> go (st { pos = st.pos + 1 })
      Just '#' -> go (skipColdHelper st)
      Just _ -> st

main :: Effect Unit
main = do
  let asts = [ LitI (-42), LitN nan, LitN (-0.0), LitN infinity, LitN (-infinity), LitS "hi", LitB true, PairNode { left: LitI 1, right: TagWrap (WrappedVal 7) } ]
  log (Str.joinWith ";" (map evalAst asts))
  log (show (map classifyToken [ "let", "in", "if", "then", "else", "case", "other" ]))
  log (show (scanLoop [ 10, 20, 30, 40, 50, 10 ]))
  log (modTests 0 <> "|" <> modTests (-1) <> "|" <> modTests (-2147483648) <> "|" <> modTests 2147483647)
  log (show [ dynMod (-7) 3, dynMod (-7) (-3), dynMod (-2147483648) 3, dynMod (-1) (-2147483648), dynMod 5 0 ])
  let ascii = "abcdefghijklmno"
  let astral = "a😀b🎉cdefghij"
  log (Str.joinWith "|"
    [ sliceTest ascii 0 0
    , sliceTest ascii 2 3
    , sliceTest ascii 1 5
    , sliceTest ascii 1 9
    , sliceTest ascii 0 15
    , sliceTest ascii (-4) 99
    , sliceTest ascii 8 3
    , sliceTest astral 0 5
    , sliceTest astral 1 4
    , sliceTest astral 1 12
    ])
  log (literalJoins 'p' 'q' 'r')
  log (arrayFusionTest [ -1, 0, 1, 2, 3, 4 ])
  let tree = Branch [ Leaf "a", Branch [ Leaf "b", Leaf "c" ], Leaf "d" ]
  log (Str.joinWith "" (queryTree (\\s -> [ s ]) tree))
  let st1 = skipWs { input: "  \\t#X abc", len: 10, pos: 0 }
  log (show st1.pos <> ":" <> SCU.drop st1.pos st1.input)
`;

  withProject(
    { 'src/Main.purs': mainPurs },
    [
      'arrays',
      'console',
      'effect',
      'foldable-traversable',
      'maybe',
      'numbers',
      'prelude',
      'st',
      'strings',
    ],
    (dir) => {
      runPurjs(
        ['--spago', '--release', '--no-cache', '--main', 'Main', '--output', 'out-rel'],
        dir,
      );
      runPurjs(['--spago', '--dev', '--no-cache', '--main', 'Main', '--output', 'out-dev'], dir);
      const outRel = runNode(path.join(dir, 'out-rel/Main/main.mjs'));
      const outDev = runNode(path.join(dir, 'out-dev/Main/main.mjs'));
      assert.equal(outRel, outDev, 'release and dev outputs must match identically');

      const mainJs = fs.readFileSync(path.join(dir, 'out-rel/Main/index.js'), 'utf8');
      assert.match(mainJs, /switch\s*\(/, 'SwitchLower should emit switch jump tables');
      assert.match(
        mainJs,
        />>\s*31/,
        'codegenIntMod should emit branchless shift-mask Euclidean mod',
      );
      assert.match(
        mainJs,
        /fromCodePointArraySlice/,
        'Peephole should fuse fromCodePointArray(slice)',
      );
      assert.doesNotMatch(
        mainJs,
        /arrayBind/,
        'ArrayLoops.Bind should fuse Control.Bind.arrayBind',
      );
      assert.match(
        mainJs,
        /queryTree\$u/,
        'sinkDictLetsAcrossAbs should uncurry Monoid-staged queryTree',
      );
    },
  );
});

test('ThunkSink, InlineSmallTop, LambdaLift, Simplify.Sink, and StaticSpec AlphaKey preserve aliasing, shadowing, and side-effect order', () => {
  const mainPurs = `module Main where

import Prelude
import Control.Monad.ST (ST)
import Control.Monad.ST as ST
import Control.Monad.ST.Ref as STRef
import Data.Array as Array
import Data.Array.ST (STArray)
import Data.Array.ST as STArray
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Console (log)

-- Top-level binding intentionally named to test LambdaLift shadowing safety.
shadowMe :: Int
shadowMe = 999

-- Small top-level STArray peek helper (inlined by InlineSmallTop -> unlocks Int32Array).
peekOr0 :: forall h. Int -> STArray h Int -> ST h Int
peekOr0 i xs = map (fromMaybe 0) (STArray.peek i xs)

-- Local HOF + thunk sinking + Int32Array unboxing on replicate buffer.
runHofSt :: Int -> Int
runHofSt n = ST.run do
  buf <- STArray.thaw (Array.replicate (n + 1) 0)
  let
    eachPair :: (Int -> Int -> ST _ Unit) -> ST _ Unit
    eachPair use =
      ST.for 0 n \\i -> use i (i * 2 + 1)

    pack :: ((Int -> Int -> ST _ Unit) -> ST _ Unit) -> ST _ Int
    pack iter = do
      iter \\k v -> do
        prev <- peekOr0 k buf
        void (STArray.poke k (prev + v) buf)
      acc <- STRef.new 0
      ST.for 0 n \\i -> do
        x <- peekOr0 i buf
        void (STRef.modify (_ + x) acc)
      STRef.read acc

  a <- pack eachPair
  b <- pack (\\use -> eachPair (\\k v -> use k (v + 1)))
  pure (a + b)

-- Loop-local closure capturing a local variable that shadows top-level \`shadowMe\`.
shadowLiftTest :: Int -> Array Int -> Int
shadowLiftTest shadowMe xs =
  ST.run do
    acc <- STRef.new 0
    ST.for 0 (Array.length xs) \\i -> do
      let x = fromMaybe 0 (Array.index xs i)
      let
        go 0 s = s
        go k s = go (k - 1) (s + shadowMe + x)
      void (STRef.modify (_ + go 3 0) acc)
    STRef.read acc

-- Dead-branch pure Let sinking + side-effect/aliasing preservation.
sinkBranchTest :: Boolean -> Int -> Int
sinkBranchTest flag n =
  let
    expensivePure = n * 3 + 7
  in
    if flag then expensivePure + 1 else n

-- Identical closed lambda arguments to a recursive function should deduplicate via AlphaKey.
recFold :: (Int -> Int -> Int) -> Int -> Int -> Int
recFold f acc n
  | n <= 0 = acc
  | otherwise = recFold f (f acc n) (n - 1)

dedupCallers :: Int -> Tuple Int Int
dedupCallers n =
  Tuple (recFold (\\a b -> a + b * 2) 10 n) (recFold (\\x y -> x + y * 2) 20 n)

-- Map insertion inside loop to exercise LambdaLift on Data.Map.Internal.insert.
buildMapSum :: Array (Tuple String Int) -> Int
buildMapSum pairs =
  let
    mp = Array.foldl (\\m (Tuple k v) -> Map.insert k v m) Map.empty pairs
  in
    fromMaybe 0 (Map.lookup "b" mp) + fromMaybe 0 (Map.lookup "d" mp) + shadowMe

main :: Effect Unit
main = do
  log (show (runHofSt 10))
  log (show (shadowLiftTest 5 [ 1, 2, 3 ]))
  log (show [ sinkBranchTest true 4, sinkBranchTest false 4 ])
  let Tuple r1 r2 = dedupCallers 5
  log (show r1 <> "," <> show r2)
  log (show (buildMapSum [ Tuple "a" 1, Tuple "b" 20, Tuple "c" 3, Tuple "d" 40 ]))
`;

  withProject(
    { 'src/Main.purs': mainPurs },
    ['arrays', 'console', 'effect', 'maybe', 'ordered-collections', 'prelude', 'st', 'tuples'],
    (dir) => {
      runPurjs(
        ['--spago', '--release', '--no-cache', '--main', 'Main', '--output', 'out-rel'],
        dir,
      );
      runPurjs(['--spago', '--dev', '--no-cache', '--main', 'Main', '--output', 'out-dev'], dir);
      const outRel = runNode(path.join(dir, 'out-rel/Main/main.mjs'));
      const outDev = runNode(path.join(dir, 'out-dev/Main/main.mjs'));
      assert.equal(outRel, outDev, 'release and dev outputs must match identically');
      assert.equal(outRel.trim(), ['310', '63', '[20,4]', '40,50', '1059'].join('\n'));

      const mainJs = fs.readFileSync(path.join(dir, 'out-rel/Main/index.js'), 'utf8');
      assert.match(mainJs, /new Int32Array/, 'InlineSmallTop + HofInline should unlock Int32Array');
      const specWorkers = mainJs.match(/const __purjs_spec_\d+_recFold_\d+\$u\s*=/g) ?? [];
      assert.equal(
        specWorkers.length,
        1,
        'AlphaKey should deduplicate alpha-equivalent recFold specializations',
      );
    },
  );
});

test('Patched FFI fallback disables Control.Bind.arrayBind and Data.String.CodeUnits.fromCharArray contracts cleanly', () => {
  const mainPurs = `module Main where

import Prelude
import Data.String.CodeUnits as SCU
import Effect (Effect)
import Effect.Console (log)

main :: Effect Unit
main = do
  let xs = [ 1, 2 ] >>= \\x -> [ x + 10 ]
  log (show xs <> "|" <> SCU.fromCharArray [ 'a', 'b', 'c' ])
`;

  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-hswave-ffi-'));
  try {
    // Copy .spago locally (not symlink) so patching foreign.js stays strictly inside tempdir.
    const spagoDst = path.join(dir, '.spago', 'p');
    fs.mkdirSync(spagoDst, { recursive: true });
    const spagoSrc = path.join(ROOT, '.spago', 'p');
    for (const entry of fs.readdirSync(spagoSrc)) {
      const srcPath = path.join(spagoSrc, entry);
      const dstPath = path.join(spagoDst, entry);
      if (entry.startsWith('prelude-') || entry.startsWith('strings-')) {
        fs.cpSync(srcPath, dstPath, { recursive: true });
      } else {
        fs.symlinkSync(srcPath, dstPath);
      }
    }
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: ffifallback',
        '  dependencies:',
        '    - console',
        '    - effect',
        '    - prelude',
        '    - strings',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    fs.mkdirSync(path.join(dir, 'src'), { recursive: true });
    fs.writeFileSync(path.join(dir, 'src/Main.purs'), mainPurs);

    // Patch Control.Bind/foreign.js and Data.String.CodeUnits/foreign.js with observable markers.
    const preludeDir = fs.readdirSync(spagoDst).find((d) => d.startsWith('prelude-'));
    const stringsDir = fs.readdirSync(spagoDst).find((d) => d.startsWith('strings-'));
    const bindFfi = path.join(spagoDst, preludeDir, 'src/Control/Bind.js');
    const scuFfi = path.join(spagoDst, stringsDir, 'src/Data/String/CodeUnits.js');
    fs.writeFileSync(
      bindFfi,
      fs
        .readFileSync(bindFfi, 'utf8')
        .replace('return arr.flatMap(f);', 'return arr.flatMap(f).concat([999]);'),
    );
    fs.writeFileSync(
      scuFfi,
      fs
        .readFileSync(scuFfi, 'utf8')
        .replace('return a.join("");', 'return "PATCHED:" + a.join("");'),
    );

    runPurjs(['--spago', '--release', '--no-cache', '--main', 'Main', '--output', 'out-rel'], dir);
    const out = runNode(path.join(dir, 'out-rel/Main/main.mjs')).trim();
    assert.equal(out, '[11,12,999]|PATCHED:abc');
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
