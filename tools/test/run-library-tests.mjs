#!/usr/bin/env node
// Verify drop-in compatibility with official PureScript Registry packages
// (zero purjs-* library forks): compiles and executes an end-to-end test suite
// spanning 30+ official Registry libraries across Release (modular + bundle) and
// --dev, on Node.js (V8) and optionally Bun (JSC).
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { runSpagoFetch } from './spago-helper.mjs';

const ROOT = path.resolve(fileURLToPath(new URL('../..', import.meta.url)));

function parseArgs(argv) {
  const opts = {
    bin: fs.existsSync(path.join(ROOT, 'bin/purjs-native'))
      ? path.join(ROOT, 'bin/purjs-native')
      : path.join(ROOT, 'bin/purjs.js'),
    runtime: 'node',
  };
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (a === '--bin') opts.bin = path.resolve(ROOT, argv[++i]);
    else if (a === '--runtime') opts.runtime = argv[++i];
    else if (a === '-h' || a === '--help') {
      console.log('Usage: run-library-tests.mjs [--bin <path>] [--runtime node|bun|both]');
      process.exit(0);
    } else {
      throw new Error(`Unknown option: ${a}`);
    }
  }
  return opts;
}

function hasBun() {
  return spawnSync('bun', ['--version'], { stdio: 'ignore' }).status === 0;
}

const REGISTRY_PACKAGES = [
  'aff',
  'argonaut-codecs',
  'argonaut-core',
  'arrays',
  'catenable-lists',
  'console',
  'datetime',
  'either',
  'enums',
  'exceptions',
  'foldable-traversable',
  'foreign-object',
  'functions',
  'integers',
  'lazy',
  'lists',
  'maybe',
  'newtype',
  'node-buffer',
  'node-path',
  'nullable',
  'numbers',
  'ordered-collections',
  'parallel',
  'partial',
  'prelude',
  'profunctor-lenses',
  'record',
  'refs',
  'st',
  'strings',
  'tailrec',
  'transformers',
  'tuples',
  'unfoldable',
  'unsafe-coerce',
];

const TEST_SUITE_SOURCE = `module Test.Main where

import Prelude

import Control.Monad.Rec.Class (Step(..), tailRec)
import Control.Monad.ST as ST
import Control.Monad.ST.Ref as STRef
import Control.Parallel (parTraverse)
import Data.Argonaut.Core as Json
import Data.Argonaut.Decode (decodeJson)
import Data.Argonaut.Encode (encodeJson)
import Data.Argonaut.Parser (jsonParser)
import Data.Array as Array
import Data.Array.ST as STArray
import Data.CatList as CatList
import Data.Date (canonicalDate)
import Data.Either (Either(..))
import Data.Enum (enumFromTo, fromEnum, toEnum)
import Data.Foldable (foldl, foldr, sum)
import Data.Int as Int
import Data.Lazy as Lazy
import Data.Lens (over, view)
import Data.Lens.Record (prop)
import Data.List as List
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Newtype (class Newtype, over2)
import Data.Nullable (toMaybe, toNullable)
import Data.Number as Number
import Data.Set as Set
import Data.String as String
import Data.String.CodePoints as CP
import Data.String.CodeUnits as CU
import Data.String.Pattern (Pattern(..), Replacement(..))
import Data.Tuple (Tuple(..))
import Data.Unfoldable (unfoldr)
import Effect (Effect)
import Effect.Aff (Aff, delay, launchAff_)
import Effect.Class (liftEffect)
import Effect.Console (log)
import Effect.Exception (error, message, throwException, try)
import Effect.Ref as Ref
import Foreign.Object as FO
import Node.Buffer as Buf
import Node.Encoding (Encoding(..))
import Node.Path as Path
import Type.Proxy (Proxy(..))
import Unsafe.Coerce (unsafeCoerce)

newtype Score = Score Int
derive instance Newtype Score _

assertEq :: forall a. Eq a => Show a => String -> a -> a -> Effect Unit
assertEq label actual expected =
  when (actual /= expected) do
    throwException (error ("FAIL [" <> label <> "]: got " <> show actual <> ", expected " <> show expected))

testArraysAndST :: Effect Unit
testArraysAndST = do
  let xs = Array.range 1 200
  assertEq "array.length" (Array.length xs) 200
  assertEq "array.filter+map+sum" (sum (map (_ * 3) (Array.filter (\\x -> mod x 2 == 0) xs))) 30300
  assertEq "array.nub" (Array.nub [ 3, 1, 2, 1, 3, 4 ]) [ 3, 1, 2, 4 ]
  assertEq "array.sort" (Array.sort [ 5, 2, 9, 1, 5, 6 ]) [ 1, 2, 5, 5, 6, 9 ]
  assertEq "array.zipWith" (Array.zipWith (+) [ 1, 2, 3 ] [ 10, 20, 30 ]) [ 11, 22, 33 ]
  assertEq "array.mapMaybe"
    (Array.mapMaybe (\\x -> if mod x 2 == 0 then Just (x / 2) else Nothing) [ 1, 2, 3, 4, 5, 6 ])
    [ 1, 2, 3 ]
  let
    stVal = ST.run do
      arr <- STArray.new
      r <- STRef.new 0
      ST.for 0 50 \\i -> do
        _ <- STArray.push (i * 2) arr
        void (STRef.modify (_ + i) r)
      frozen <- STArray.unsafeFreeze arr
      acc <- STRef.read r
      pure (acc + Array.length frozen + fromMaybe 0 (Array.index frozen 25))
  assertEq "st.array+ref" stVal (1225 + 50 + 50)

testStringsAndNumbers :: Effect Unit
testStringsAndNumbers = do
  let s = "héllo 🚀 purjs"
  assertEq "string.cp.length" (CP.length s) 13
  assertEq "string.cu.length" (CU.length s) 14
  assertEq "string.replaceAll"
    (String.replaceAll (Pattern "-") (Replacement "_") "a-b-c-d")
    "a_b_c_d"
  assertEq "string.split+join"
    (String.joinWith ":" (String.split (Pattern ",") "x,y,z"))
    "x:y:z"
  assertEq "int.fromString" (Int.fromString "-42") (Just (-42))
  assertEq "int.div/mod.neg" [ div (-7) 2, mod (-7) 2, div 9 0, mod 9 0 ] [ -4, 1, 0, 0 ]
  assertEq "number.nan" (Number.isNaN (0.0 / 0.0)) true
  assertEq "number.finite" (Number.isFinite (1.0 / 0.0)) false
  assertEq "number.fromString" (Number.fromString "3.25") (Just 3.25)

testCollectionsAndObjects :: Effect Unit
testCollectionsAndObjects = do
  let
    m = foldl (\\acc i -> Map.insert i (i * i) acc) Map.empty (Array.range 1 100)
    s = Set.fromFoldable [ 10, 20, 30, 20, 10 ]
    l = List.fromFoldable [ 1, 2, 3, 4, 5 ]
    cl = foldl CatList.snoc CatList.empty [ 1, 2, 3, 4 ]
    o1 = FO.fromFoldable [ Tuple "a" 1, Tuple "b" 2, Tuple "c" 3 ]
    o2 = FO.fromFoldable [ Tuple "b" 20, Tuple "d" 4 ]
    ou = FO.union o1 o2
  assertEq "map.size" (Map.size m) 100
  assertEq "map.lookup" (Map.lookup 50 m) (Just 2500)
  assertEq "set.size" (Set.size s) 3
  assertEq "list.reverse" (Array.fromFoldable (List.reverse l)) [ 5, 4, 3, 2, 1 ]
  assertEq "catlist.sum" (sum cl) 10
  assertEq "fo.size" (FO.size ou) 4
  assertEq "fo.union.leftBias" (FO.lookup "b" ou) (Just 2)
  assertEq "fo.filter" (FO.size (FO.filter (_ > 1) o1)) 2
  assertEq "fo.mapWithKey" (FO.lookup "a" (FO.mapWithKey (\\k v -> k <> ":" <> show v) o1)) (Just "a:1")

testControlLazyEnumsLenses :: Effect Unit
testControlLazyEnumsLenses = do
  let
    tcoRes = tailRec (\\s -> if s.n <= 0 then Done s.acc else Loop { n: s.n - 1, acc: s.acc + s.n })
      { n: 5000, acc: 0 }
    lazyChain = foldl (\\l i -> Lazy.defer \\_ -> Lazy.force l + i) (Lazy.defer \\_ -> 0) (Array.range 1 100)
    unfolded :: Array Int
    unfolded = unfoldr (\\n -> if n <= 0 then Nothing else Just (Tuple n (n - 1))) 5
    rec = { user: { name: "Ada", score: 10 } }
    rec2 = over (prop (Proxy :: Proxy "user") <<< prop (Proxy :: Proxy "score")) (_ + 32) rec
    viewedScore = view (prop (Proxy :: Proxy "user") <<< prop (Proxy :: Proxy "score")) rec2
    dt = canonicalDate <$> toEnum 2026 <*> toEnum 12 <*> toEnum 24
    Score combined = over2 Score (+) (Score 19) (Score 23)
  assertEq "tailRec" tcoRes 12502500
  assertEq "lazy.chain" (Lazy.force lazyChain) 5050
  assertEq "unfoldr" unfolded [ 5, 4, 3, 2, 1 ]
  assertEq "enum.enumFromTo" (enumFromTo 1 5) [ 1, 2, 3, 4, 5 ]
  assertEq "enum.char" (fromEnum 'A') 65
  assertEq "lens.view+over" viewedScore 42
  assertEq "datetime.valid"
    ( case dt of
        Just _ -> true
        Nothing -> false
    )
    true
  assertEq "newtype.over2" combined 42
  assertEq "nullable.roundtrip" (toMaybe (toNullable (Just 7))) (Just 7)
  assertEq "nullable.nothing" (toMaybe (toNullable (Nothing :: Maybe Int))) Nothing
  assertEq "unsafeCoerce" (unsafeCoerce 99 :: Int) 99

testArgonautAndNode :: Effect Unit
testArgonautAndNode = do
  let
    payload = { title: "purjs", version: 1, tags: [ "fast", "esm" ] }
    encoded = Json.stringify (encodeJson payload)
    decoded :: Either String { title :: String, version :: Int, tags :: Array String }
    decoded = case jsonParser encoded of
      Left err -> Left err
      Right j -> case decodeJson j of
        Left derr -> Left (show derr)
        Right v -> Right v
  assertEq "argonaut.roundtrip"
    ( case decoded of
        Right r -> r.title <> ":" <> show r.version <> ":" <> show (Array.length r.tags)
        Left e -> e
    )
    "purjs:1:2"
  buf <- Buf.fromString "hello-purjs" UTF8
  str <- Buf.toString UTF8 buf
  assertEq "node.buffer" str "hello-purjs"
  assertEq "node.path.basename" (Path.basename "/a/b/index.js") "index.js"
  r <- Ref.new 10
  _ <- Ref.modify (_ * 3) r
  v <- Ref.read r
  assertEq "effect.ref" v 30
  ex <- try (throwException (error "expected-err"))
  assertEq "effect.exception"
    ( case ex of
        Left e -> message e
        Right (_ :: Unit) -> "none"
    )
    "expected-err"

testAffAndParallel :: Aff Unit
testAffAndParallel = do
  xs <- parTraverse (\\i -> delay (wrapMs 5.0) *> pure (i * i)) [ 1, 2, 3, 4, 5 ]
  liftEffect $ assertEq "aff.parTraverse" xs [ 1, 4, 9, 16, 25 ]
  where
  wrapMs :: Number -> _
  wrapMs = unsafeCoerce

main :: Effect Unit
main = do
  testArraysAndST
  testStringsAndNumbers
  testCollectionsAndObjects
  testControlLazyEnumsLenses
  testArgonautAndNode
  launchAff_ do
    testAffAndParallel
    liftEffect $ log "REGISTRY_SUITE_PASS"
`;

function main() {
  const opts = parseArgs(process.argv.slice(2));
  assert.ok(fs.existsSync(opts.bin), `purjs binary not found: ${opts.bin}`);
  const isJsBin = opts.bin.endsWith('.js');
  const runPurjs = (args, cwd) =>
    execFileSync(isJsBin ? process.execPath : opts.bin, isJsBin ? [opts.bin, ...args] : args, {
      cwd,
      encoding: 'utf8',
      stdio: ['ignore', 'pipe', 'pipe'],
    });

  const runtimes =
    opts.runtime === 'both' ? ['node', ...(hasBun() ? ['bun'] : [])] : [opts.runtime];

  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-reg-libs-'));
  try {
    fs.mkdirSync(path.join(tmp, 'test'), { recursive: true });
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    if (fs.existsSync(path.join(ROOT, '.spago'))) {
      fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    }
    if (fs.existsSync(path.join(ROOT, 'spago.lock'))) {
      fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    }
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: registry-suite',
        '  dependencies:',
        ...REGISTRY_PACKAGES.map((p) => `    - ${p}`),
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Main.purs'),
      TEST_SUITE_SOURCE.replace('module Test.Main', 'module Main'),
    );

    if (!fs.existsSync(path.join(tmp, '.spago'))) {
      const f = runSpagoFetch({ cwd: tmp, rootDir: ROOT });
      if (f.status !== 0) throw new Error(`spago fetch failed:\n${f.stderr}`);
    }

    const modes = [
      {
        label: 'release-modular+bundle',
        args: ['--main', 'Main', '--bundle', '--output', 'out-rel', '-q'],
        entries: ['out-rel/Main/main.mjs', 'out-rel/Main/main.bundle.mjs'],
      },
      {
        label: 'dev-modular',
        args: ['--main', 'Main', '--dev', '--output', 'out-dev', '-q'],
        entries: ['out-dev/Main/main.mjs'],
      },
    ];

    for (const m of modes) {
      runPurjs(m.args, tmp);
      for (const rt of runtimes) {
        const cmd = rt === 'node' ? process.execPath : 'bun';
        for (const entry of m.entries) {
          const out = execFileSync(cmd, [path.join(tmp, entry)], { encoding: 'utf8' }).trim();
          assert.equal(out, 'REGISTRY_SUITE_PASS', `${m.label} (${rt}, ${entry}) failed: ${out}`);
          console.log(`  [PASS] ${m.label} | ${rt} | ${entry}`);
        }
      }
    }
    console.log(
      `Registry library suite passed (${REGISTRY_PACKAGES.length} official Registry packages, zero purjs-* forks).`,
    );
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
