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
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-wave2c-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('EitherUnbox and GenericDeforest preserve exact multi-type semantics and eliminate wrapper allocations', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: wave2ctest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - maybe',
        '    - either',
        '    - arrays',
        '    - foldable-traversable',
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
        'import Data.Either (Either(..))',
        'import Data.Eq.Generic (genericEq)',
        'import Data.Generic.Rep (class Generic)',
        'import Data.Maybe (Maybe(..))',
        'import Data.Newtype (class Newtype)',
        'import Data.Nullable (Nullable, null, notNull, toMaybe)',
        'import Data.Number (infinity, isNaN, nan)',
        'import Data.Ord.Generic (genericCompare)',
        'import Data.Show.Generic (genericShow)',
        'import Data.Traversable (traverse)',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        '',
        '-- 1. GenericDeforest across multi-ctor ADT, single-ctor product, and newtype',
        'newtype Wrap = Wrap Int',
        'derive instance Newtype Wrap _',
        'derive instance Generic Wrap _',
        'instance Eq Wrap where eq = genericEq',
        'instance Ord Wrap where compare = genericCompare',
        'instance Show Wrap where show = genericShow',
        '',
        'data SingleProd = SingleProd Int String Boolean Char Number Unit',
        'derive instance Generic SingleProd _',
        'instance Eq SingleProd where eq = genericEq',
        'instance Ord SingleProd where compare = genericCompare',
        'instance Show SingleProd where show = genericShow',
        '',
        'data MultiAdt',
        '  = Empty',
        '  | OneInt Int',
        '  | PairRec { k :: String, v :: Number } Boolean',
        '  | Nested SingleProd Wrap',
        'derive instance Generic MultiAdt _',
        'instance Eq MultiAdt where eq = genericEq',
        'instance Ord MultiAdt where compare = genericCompare',
        'instance Show MultiAdt where show = genericShow',
        '',
        '-- 2. EitherUnbox across primitives, NaN/-0/Inf, Nullable(null), Unit, nested Either, HOF, mutual rec',
        'checkPositive :: Int -> Either String Int',
        'checkPositive n = if n < 0 then Left ("neg:" <> show n) else Right (n * 2)',
        '',
        'nestedEither :: Int -> Either String (Either Int String)',
        'nestedEither n =',
        '  if n == 0 then Left "outer"',
        '  else if n == 1 then Right (Left 42)',
        '  else Right (Right ("ok:" <> show n))',
        '',
        'nullablePayload :: Int -> Either String (Nullable Int)',
        'nullablePayload n =',
        '  if n < 0 then Left "bad"',
        '  else if n == 0 then Right null',
        '  else Right (notNull n)',
        '',
        'unitPayload :: Boolean -> Either String Unit',
        'unitPayload ok = if ok then Right unit else Left "unit-fail"',
        '',
        'numberEdge :: Int -> Either String Number',
        'numberEdge k =',
        '  if k == 0 then Left "num-err"',
        '  else if k == 1 then Right nan',
        '  else if k == 2 then Right (-0.0)',
        '  else if k == 3 then Right infinity',
        '  else Right (-infinity)',
        '',
        'evenE :: Int -> Either String Int',
        'evenE n =',
        '  if n < 0 then Left "even-neg"',
        '  else if n == 0 then Right 0',
        '  else map (_ + 1) (oddE (n - 1))',
        '',
        'oddE :: Int -> Either String Int',
        'oddE n =',
        '  if n < 0 then Left "odd-neg"',
        '  else if n == 0 then Left "odd-zero"',
        '  else map (_ + 1) (evenE (n - 1))',
        '',
        'applyBoth :: forall a b. (a -> Either String b) -> a -> a -> Either String { a :: b, b :: b }',
        'applyBoth f x y = do',
        '  rx <- f x',
        '  ry <- f y',
        '  pure { a: rx, b: ry }',
        '',
        'combineAll :: Int -> Either String String',
        'combineAll n = do',
        '  p <- applyBoth checkPositive n (n + 1)',
        '  ne <- nestedEither n',
        '  np <- nullablePayload n',
        '  _ <- unitPayload (n >= 0)',
        '  num <- numberEdge (n + 1)',
        '  ev <- evenE (n * 2)',
        '  xs <- traverse checkPositive [ n, n + 2 ]',
        '  let neStr = case ne of',
        '        Left i -> "innerL:" <> show i',
        '        Right s -> "innerR:" <> s',
        '  let npStr = case toMaybe np of',
        '        Nothing -> "null"',
        '        Just v -> show v',
        '  let numStr = if isNaN num then "NaN" else if num == 0.0 && (1.0 / num) < 0.0 then "-0" else show num',
        '  pure (show p.a <> "," <> show p.b <> "|" <> neStr <> "|" <> npStr <> "|" <> numStr <> "|" <> show ev <> "|" <> show xs)',
        '',
        'main :: Effect Unit',
        'main = do',
        '  -- GenericDeforest multi-type checks (incl. NaN and -0.0)',
        '  let s1 = SingleProd 1 "hi" true \'a\' (-0.0) unit',
        '  let s2 = SingleProd 1 "hi" true \'a\' 0.0 unit',
        '  let sNan = SingleProd 1 "hi" true \'a\' nan unit',
        '  log ("G1:" <> show (s1 == s2) <> ":" <> show (compare s1 s2) <> ":" <> show (sNan == sNan) <> ":" <> show (compare sNan s1))',
        '  log ("G2:" <> show (Wrap 3 == Wrap 3) <> ":" <> show (compare (Wrap 2) (Wrap 5)) <> ":" <> show (Wrap 7))',
        '  let m1 = Empty',
        '  let m2 = OneInt 10',
        '  let m3 = PairRec { k: "x", v: 1.5 } false',
        '  let m4 = Nested s1 (Wrap 9)',
        '  log ("G3:" <> show (compare m1 m2) <> ":" <> show (compare m2 m3) <> ":" <> show (compare m4 m3) <> ":" <> show (m4 == Nested s2 (Wrap 9)))',
        '  log ("G4:" <> show m1 <> "|" <> show m2 <> "|" <> show m3 <> "|" <> show m4)',
        '  -- EitherUnbox checks',
        '  log ("E0:" <> show (combineAll 0))',
        '  log ("E1:" <> show (combineAll 1))',
        '  log ("E2:" <> show (combineAll 2))',
        '  log ("E3:" <> show (combineAll 3))',
        '  log ("EN:" <> show (combineAll (-1)))',
        '  log ("EM:" <> show (oddE 2) <> ":" <> show (oddE 3))',
        '',
      ].join('\n'),
    );

    execFileSync('node', [PURJS_JS, '--spago', '--no-cache', '--output', 'out', '--main', 'Main'], {
      cwd: tmp,
      stdio: 'pipe',
    });

    const mainJs = fs.readFileSync(path.join(tmp, 'out/Main/index.js'), 'utf8');
    // GenericDeforest must eliminate all Data.{Eq,Ord,Show}.Generic dispatch.
    assert.ok(
      !mainJs.includes('Data_Eq_Generic'),
      'expected GenericDeforest to eliminate Data.Eq.Generic',
    );
    assert.ok(
      !mainJs.includes('Data_Ord_Generic'),
      'expected GenericDeforest to eliminate Data.Ord.Generic',
    );
    assert.ok(
      !mainJs.includes('Data_Show_Generic'),
      'expected GenericDeforest to eliminate Data.Show.Generic',
    );
    // EitherUnbox must emit unboxed `$r` companions and use `$runtime.$Left`.
    assert.ok(mainJs.includes('$r'), 'expected EitherUnbox to emit unboxed $r companions');
    assert.ok(mainJs.includes('$runtime.$Left'), 'expected EitherUnbox to use $runtime.$Left');

    // Verify public exported boxed ABI on checkPositive / nestedEither / nullablePayload.
    const abiOut = execFileSync(
      'node',
      [
        '--input-type=module',
        '-e',
        [
          'import * as M from "./out/Main/index.js";',
          'const r1 = M.checkPositive(5);',
          'const r2 = M.checkPositive(-2);',
          'const r3 = M.nestedEither(1);',
          'const r4 = M.nullablePayload(0);',
          'console.log(JSON.stringify([r1, r2, r3, r4]));',
        ].join(' '),
      ],
      { cwd: tmp, encoding: 'utf8' },
    ).trim();
    assert.equal(
      abiOut,
      JSON.stringify([
        { tag: 1, _1: 10 },
        { tag: 0, _1: 'neg:-2' },
        { tag: 1, _1: { tag: 0, _1: 42 } },
        { tag: 1, _1: null },
      ]),
    );

    const out = execFileSync('node', [path.join(tmp, 'out/Main/main.mjs')], {
      cwd: tmp,
      encoding: 'utf8',
    }).trim();
    const expected = [
      'G1:true:EQ:false:GT',
      'G2:true:LT:(Wrap 7)',
      'G3:LT:LT:GT:true',
      'G4:Empty|(OneInt 10)|(PairRec { k: "x", v: 1.5 } false)|(Nested (SingleProd 1 "hi" true \'a\' 0.0 unit) (Wrap 9))',
      'E0:(Left "outer")',
      'E1:(Right "2,4|innerL:42|1|-0|2|[2,6]")',
      'E2:(Right "4,6|innerR:ok:2|2|Infinity|4|[4,8]")',
      'E3:(Right "6,8|innerR:ok:3|3|-Infinity|6|[6,10]")',
      'EN:(Left "neg:-1")',
      'EM:(Left "odd-zero"):(Right 3)',
    ].join('\n');
    assert.equal(out, expected);
  });
});
