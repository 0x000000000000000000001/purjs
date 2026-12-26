import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(fileURLToPath(new URL('../../..', import.meta.url)));
const PURJS_JS = path.join(ROOT, 'bin/purjs.js');

function withRegistryProject(files, fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-multi-'));
  try {
    fs.mkdirSync(path.join(dir, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(dir, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: multitype',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - arrays',
        '    - foldable-traversable',
        '    - ordered-collections',
        '    - refs',
        '    - st',
        '    - strings',
        '    - tuples',
        '    - maybe',
        '    - either',
        '    - integers',
        '    - numbers',
        '    - enums',
        '    - foreign-object',
        '    - tailrec',
        '    - identity',
        '    - const',
        '    - newtype',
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
  return execFileSync(process.execPath, [PURJS_JS, ...args], {
    cwd,
    encoding: 'utf8',
    stdio: ['ignore', 'pipe', 'pipe'],
  });
}

test('multi-type optimizations: IEEE-754, Int32, Records/Tuples TCO, Refs/ST/tailRecM, ArrayLoops, Foreign.Object, Strings', () => {
  const mainPurs = `module Main where

import Prelude

import Control.Monad.Rec.Class (Step(..), tailRecM)
import Control.Monad.ST as ST
import Control.Monad.ST.Ref as STRef
import Data.Array as Array
import Data.Array.ST as STArray
import Data.Const (Const(..))
import Data.Either (Either(..))
import Data.Enum (fromEnum, toEnum)
import Data.Foldable (foldl, foldr)
import Data.FunctorWithIndex (mapWithIndex)
import Data.Identity (Identity(..))
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Monoid.Additive (Additive(..))
import Data.Monoid.Conj (Conj(..))
import Data.Newtype (unwrap)
import Data.Number as Number
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Console (log)
import Effect.Ref as Ref
import Foreign.Object as FO

data Tag = Alpha Int | Beta String | Gamma

derive instance Eq Tag
derive instance Ord Tag

newtype Score = Score Number
derive newtype instance Eq Score
derive newtype instance Ord Score

-- Simultaneous field swap + aliasing preservation in TCO record loop
swapRec :: Int -> { a :: Int, b :: String, c :: Number } -> { a :: Int, b :: String, c :: Number }
swapRec 0 r = r
swapRec n r = swapRec (n - 1) (r { a = r.a + 1, b = if mod n 2 == 0 then r.b <> "x" else r.b, c = r.c + 0.5 })

swapTwo :: Int -> { x :: Int, y :: Int } -> { x :: Int, y :: Int }
swapTwo 0 r = r
swapTwo n r = swapTwo (n - 1) { x: r.y, y: r.x + 1 }

-- Nested Tuple + Record TCO loop with conditional identity branch
tupleRecLoop :: Int -> Tuple (Tuple Int String) { flag :: Boolean, total :: Number } -> Tuple (Tuple Int String) { flag :: Boolean, total :: Number }
tupleRecLoop 0 acc = acc
tupleRecLoop n acc@(Tuple (Tuple k s) rec)
  | mod n 3 == 0 = tupleRecLoop (n - 1) acc
  | otherwise =
      tupleRecLoop (n - 1)
        (Tuple (Tuple (k + n) (if n < 3 then s <> "!" else s))
          (if rec.flag then { flag: false, total: rec.total + 1.25 } else { flag: true, total: rec.total + 0.25 }))

-- Open-row polymorphic record update fallback
bumpOpen :: forall r. { v :: Int | r } -> { v :: Int | r }
bumpOpen r = r { v = r.v + 10 }

-- Escaping Effect.Ref (must keep boxed { value } semantics across closures)
makeCounter :: Effect { inc :: Effect Int, get :: Effect Int }
makeCounter = do
  r <- Ref.new 5
  pure
    { inc: Ref.modify (_ + 1) r
    , get: Ref.read r
    }

-- Effect-TCO with swapped arguments and real Effect bind
effSwapLoop :: Ref.Ref Int -> Int -> Int -> Int -> Effect Int
effSwapLoop accRef 0 a b = do
  extra <- Ref.read accRef
  pure (a * 100 + b + extra)
effSwapLoop accRef n a b = do
  _ <- Ref.modify (_ + a) accRef
  effSwapLoop accRef (n - 1) b (a + 1)

-- tailRecM in Effect and ST
sumTailRecEffect :: Int -> Effect Int
sumTailRecEffect limit = do
  r <- Ref.new 0
  tailRecM
    (\\i ->
      if i > limit then Done <$> Ref.read r
      else do
        _ <- Ref.modify (_ + i) r
        pure (Loop (i + 1))
    )
    1

sumTailRecST :: Int -> Int
sumTailRecST limit = ST.run do
  arr <- STArray.new
  _ <- STArray.push 10 arr
  _ <- STArray.push 20 arr
  _ <- STArray.push 30 arr
  _ <- STArray.poke 1 25 arr
  len <- STArray.length arr
  frozen <- STArray.unsafeFreeze arr
  tailRecM
    (\\st ->
      if st.i >= len then pure (Done st.acc)
      else
        let v = fromMaybe 0 (Array.index frozen st.i)
        in pure (Loop { i: st.i + 1, acc: st.acc + v })
    )
    { i: 0, acc: 0 }

main :: Effect Unit
main = do
  -- 1. IEEE-754 OrdDeforest & eqArray & sortBy
  let nan = 0.0 / 0.0
  let negZero = -0.0
  let posZero = 0.0
  let inf = 1.0 / 0.0
  let ninf = -1.0 / 0.0
  let ordChecks =
        [ show (compare nan 1.0) == "GT"
        , show (compare 1.0 nan) == "GT"
        , not (nan < 1.0) && not (nan > 1.0) && not (nan == nan)
        , compare negZero posZero == EQ
        , compare ninf inf == LT
        , compare (Score (-0.5)) (Score 0.25) == LT
        , compare (Alpha 2) (Beta "a") == LT
        , [ 1.0, negZero ] == [ 1.0, posZero ]
        , not ([ nan ] == [ nan ])
        , [ "a", "b" ] == [ "a", "b" ]
        , [ Alpha 1, Gamma ] == [ Alpha 1, Gamma ]
        ]

  -- 2. Int32 sortBy (including top/bottom), Number/String/Record stability sortBy
  let sortedInts = Array.sort [ top, bottom, 0, -1, 1 ]
  let sortedNums = Array.sort [ inf, 2.5, ninf, -0.5, 0.0 ]
  let sortedStrs = Array.sort [ "z", "a", "m", "a" ]
  let recs = [ { k: 2, id: "a" }, { k: 1, id: "b" }, { k: 2, id: "c" }, { k: 1, id: "d" } ]
  let stableIds = map _.id (Array.sortBy (comparing _.k) recs)

  -- 3. Int32 Euclidean div/mod & exact non-Math.imul overflow multiplication
  let euclid =
        [ div (-7) 2
        , mod (-7) 2
        , div (-7) 3
        , mod (-7) 3
        , div 10 0
        , mod 10 0
        , div bottom 2
        , mod bottom 2
        , div bottom (-1)
        , mod bottom (-1)
        , (1000000000 * 1000000000) -- tests float64*float64 | 0 parity with Data.Semiring
        ]

  -- 4. Record & Tuple TCO scalarization + aliasing + open row
  let origRec = { a: 1, b: "s", c: 1.0 }
  let afterSwap = swapRec 4 origRec
  let swapped2 = swapTwo 5 { x: 10, y: 20 }
  let trOut = tupleRecLoop 6 (Tuple (Tuple 0 "p") { flag: true, total: 0.0 })
  let openOut = bumpOpen { v: 7, extra: "ok" }

  -- 5. Escaping ref, Effect-TCO, tailRecM (Effect & ST)
  ctr <- makeCounter
  c1 <- ctr.inc
  c2 <- ctr.inc
  c3 <- ctr.get
  effAcc <- Ref.new 0
  etco <- effSwapLoop effAcc 5 1 2
  trEff <- sumTailRecEffect 10
  let trSt = sumTailRecST 3

  -- 6. Array pipeline fusion across types (range asc/desc/single, replicate 0/neg, filter+mapWithIndex, zipWith, any/all, traverse)
  let ascSum = foldl (+) 0 (map (_ * 2) (Array.range 1 5))
  let descList = map (_ + 0) (Array.range 5 2)
  let singleRange = Array.range 7 7
  let repZero = Array.replicate 0 "x"
  let repNeg = Array.replicate (-3) 1
  let filtMwi = mapWithIndex (\\i s -> show i <> ":" <> s) (Array.filter (\\s -> SCU.length s > 1) [ "a", "bb", "c", "ddd" ])
  let zipped = Array.zipWith (\\a b -> show a <> b) [ 1, 2, 3 ] [ "x", "y" ]
  let anyAll = [ Array.any (_ > 3) [ 1, 2, 4 ], Array.all (_ > 0) [ 1, 2, 3 ], Array.all (_ > 0) [ 1, 0, 3 ] ]
  let foldrStr = foldr (<>) "" [ "a", "b", "c" ]

  let travMaybeOk = traverse (\\x -> if x > 0 then Just (x * 2) else Nothing) [ 1, 2, 3 ]
  let travMaybeFail = traverse (\\x -> if x > 0 then Just (x * 2) else Nothing) [ 1, -2, 3 ]
  let travEitherOk = traverse (\\x -> if x > 0 then Right (show x) else Left "bad") [ 1, 2 ]
  let travEitherFail = traverse (\\x -> if x > 0 then Right (show x) else Left ("neg:" <> show x)) [ 1, -5, 3 ]
  let travId = unwrap (traverse (\\x -> Identity (x + 1)) [ 10, 20 ])
  let travConstAdd = unwrap (unwrap (traverse (\\x -> Const (Additive x)) [ 1, 2, 3, 4 ]))
  let travConstConj = unwrap (unwrap (traverse (\\x -> Const (Conj (x > 0))) [ 1, 2, -1 ]))
  effOrderRef <- Ref.new ""
  travEffOut <- traverse (\\s -> Ref.modify_ (_ <> s) effOrderRef $> (s <> "!")) [ "A", "B", "C" ]
  effOrder <- Ref.read effOrderRef

  -- 7. Foreign.Object contracts (left-biased union, size, fold, map, mapWithKey, filterWithKey, filter, all, toArrayWithKey)
  let foL = FO.fromFoldable [ Tuple "a" 1, Tuple "b" 2 ]
  let foR = FO.fromFoldable [ Tuple "b" 99, Tuple "c" 3 ]
  let foU = FO.union foL foR
  let foMapped = map (_ * 10) foU
  let foFiltered = FO.filterWithKey (\\k v -> k /= "a" && v >= 20) foMapped
  let foSum = FO.fold (\\acc _ v -> acc + v) 0 foFiltered
  let foAll = FO.all (\\_ v -> v >= 20) foFiltered
  let foSz = FO.size foU

  -- 8. String & Enum contracts (including RegExp metacharacters in replaceAll!)
  let chAt = [ SCU.charAt 1 "abc", SCU.charAt (-1) "abc", SCU.charAt 3 "abc" ]
  let idxOf = [ SCU.indexOf (String.Pattern "bc") "abcd", SCU.indexOf (String.Pattern "zz") "abcd" ]
  let repAll = String.replaceAll (String.Pattern "a.b") (String.Replacement "X") "a.b-axb-a.b"
  let enumCode = [ fromEnum 'A', fromEnum (fromMaybe 'z' (toEnum 66)) ]

  log (show ordChecks)
  log (show sortedInts <> "|" <> show (Array.length sortedNums) <> "|" <> show (Number.isFinite (fromMaybe 0.0 (Array.index sortedNums 2))) <> "|" <> show sortedStrs <> "|" <> show stableIds)
  log (show euclid)
  log (show origRec.a <> "," <> origRec.b <> "|" <> show afterSwap.a <> "," <> afterSwap.b <> "," <> show afterSwap.c <> "|" <> show swapped2.x <> "," <> show swapped2.y <> "|" <> show trOut <> "|" <> show openOut.v <> "," <> openOut.extra)
  log (show [ c1, c2, c3, etco, trEff, trSt ])
  log (show ascSum <> "|" <> show descList <> "|" <> show singleRange <> "|" <> show (Array.length repZero) <> "," <> show (Array.length repNeg) <> "|" <> show filtMwi <> "|" <> show zipped <> "|" <> show anyAll <> "|" <> foldrStr)
  log (show travMaybeOk <> "|" <> show travMaybeFail <> "|" <> show travEitherOk <> "|" <> show travEitherFail <> "|" <> show travId <> "|" <> show travConstAdd <> "|" <> show travConstConj <> "|" <> show travEffOut <> "|" <> effOrder)
  log (show [ fromMaybe 0 (FO.lookup "b" foU), foSum, foSz ] <> "|" <> show foAll)
  log (show chAt <> "|" <> show idxOf <> "|" <> repAll <> "|" <> show enumCode)
`;

  withRegistryProject({ 'src/Main.purs': mainPurs }, (dir) => {
    runPurjs(['--main', 'Main', '--bundle', '-q'], dir);
    runPurjs(['--main', 'Main', '--dev', '--output', 'output-dev', '-q'], dir);

    const modOut = execFileSync(process.execPath, [path.join(dir, 'output/Main/main.mjs')], {
      encoding: 'utf8',
    });
    const bundleOut = execFileSync(
      process.execPath,
      [path.join(dir, 'output/Main/main.bundle.mjs')],
      { encoding: 'utf8' },
    );
    const devOut = execFileSync(process.execPath, [path.join(dir, 'output-dev/Main/main.mjs')], {
      encoding: 'utf8',
    });

    // Release modular, Release bundle, and Dev must match bit-for-bit!
    assert.equal(modOut, devOut, 'Release modular output must match --dev output');
    assert.equal(bundleOut, devOut, 'Release bundle output must match --dev output');

    const lines = modOut.trim().split('\n');
    assert.equal(lines[0], '[true,true,true,true,true,true,true,true,true,true,true]');
    assert.equal(
      lines[1],
      '[-2147483648,-1,0,1,2147483647]|5|true|["a","a","m","z"]|["b","d","a","c"]',
    );
    assert.equal(lines[2], '[-4,1,-3,2,0,0,-1073741824,0,2147483648,0,-1486618624]');
    assert.equal(
      lines[3],
      '1,s|5,sxx,3.0|22,13|(Tuple (Tuple 12 "p!!") { flag: true, total: 3.0 })|17,ok',
    );
    assert.equal(lines[4], '[6,7,7,415,55,65]');
    assert.equal(
      lines[5],
      '30|[5,4,3,2]|[7]|0,0|["0:bb","1:ddd"]|["1x","2y"]|[true,true,false]|abc',
    );
    assert.equal(
      lines[6],
      '(Just [2,4,6])|Nothing|(Right ["1","2"])|(Left "neg:-5")|[11,21]|10|false|["A!","B!","C!"]|ABC',
    );
    assert.equal(lines[7], '[2,50,3]|true');
    assert.equal(lines[8], "[(Just 'b'),Nothing,Nothing]|[(Just 1),Nothing]|X-axb-X|[65,66]");

    // Inspect generated Release JS to verify general passes actually fired:
    const emitted = fs.readFileSync(path.join(dir, 'output/Main/index.js'), 'utf8');
    // TCO record/tuple scalarization eliminated object allocation in swapTwo
    assert.match(emitted, /swapTwo\$u/);
    // Effect-TCO lowered effSwapLoop$e to a while loop
    assert.match(emitted, /effSwapLoop\$e/);
    // tailRecM lowered without Data.Loop/Done object allocation
    assert.doesNotMatch(emitted, /Control_Monad_Rec_Class\.tailRecM/);
    // Monomorphic Object.hasOwn for Foreign.Object contract
    assert.match(emitted, /Object\.hasOwn/);
    // Escaping makeCounter ref remained boxed with `.value`
    assert.match(emitted, /\.value/);
  });
});
