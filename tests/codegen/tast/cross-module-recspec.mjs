import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(fileURLToPath(new URL('../../..', import.meta.url)));
const PURJS_JS = path.join(ROOT, 'bin/purjs.js');

function runPurjs(args, cwd) {
  return execFileSync(process.execPath, [PURJS_JS, ...args], {
    cwd,
    encoding: 'utf8',
    stdio: ['ignore', 'pipe', 'pipe'],
  });
}

function withTempDir(fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-xrecspec-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('Cross-module & uncurried RecSpec specializes Data.Map/Set tree ops and user Fn3 recursive HOFs across types', () => {
  withTempDir((dir) => {
    fs.mkdirSync(path.join(dir, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(dir, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: xrecspectest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - functions',
        '    - maybe',
        '    - numbers',
        '    - ordered-collections',
        '    - tuples',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );

    fs.writeFileSync(path.join(dir, 'src/Opaque.js'), 'export const opaque = (x) => () => x;\n');
    fs.writeFileSync(
      path.join(dir, 'src/Opaque.purs'),
      [
        'module Opaque where',
        'import Effect (Effect)',
        'foreign import opaque :: forall a. a -> Effect a',
        '',
      ].join('\n'),
    );

    // User-defined cross-module uncurried recursive HOF (Fn3)
    fs.writeFileSync(
      path.join(dir, 'src/TreeLib.purs'),
      [
        'module TreeLib where',
        'import Prelude',
        'import Data.Function.Uncurried (Fn3, mkFn3, runFn3)',
        '',
        'data Bin a = Empty | Branch a (Bin a) (Bin a)',
        '',
        'foldBinFn :: forall a b. Fn3 (b -> a -> b) b (Bin a) b',
        'foldBinFn = mkFn3 \\f acc t -> case t of',
        '  Empty -> acc',
        '  Branch x l r -> runFn3 foldBinFn f (f (runFn3 foldBinFn f acc l) x) r',
        '',
      ].join('\n'),
    );

    fs.writeFileSync(
      path.join(dir, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Data.Function.Uncurried (runFn3)',
        'import Data.Map as Map',
        'import Data.Maybe (Maybe(..))',
        'import Data.Set as Set',
        'import Data.Tuple (Tuple(..))',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        'import Opaque (opaque)',
        'import TreeLib (Bin(..), foldBinFn)',
        '',
        'data KeyADT = KInt Int | KStr String',
        'derive instance eqKeyADT :: Eq KeyADT',
        'derive instance ordKeyADT :: Ord KeyADT',
        '',
        'unionStrMaps :: Map.Map String Int -> Map.Map String Int -> Map.Map String Int',
        'unionStrMaps a b = Map.unionWith (+) a b',
        '',
        'alterComposite :: Tuple Int String -> Map.Map (Tuple Int String) Int -> Map.Map (Tuple Int String) Int',
        'alterComposite k m = Map.alter f k m',
        '  where',
        '  f Nothing = Just 1',
        '  f (Just n) = Just (n + 1)',
        '',
        'setOpsInt :: Set.Set Int -> Set.Set Int -> Tuple Int (Tuple Int Int)',
        'setOpsInt a b = Tuple (Set.size (Set.union a b)) (Tuple (Set.size (Set.intersection a b)) (Set.size (Set.difference a b)))',
        '',
        'unionNumMaps :: Map.Map Number String -> Map.Map Number String -> Map.Map Number String',
        'unionNumMaps a b = Map.unionWith (<>) a b',
        '',
        'unionAdtMaps :: Map.Map KeyADT Int -> Map.Map KeyADT Int -> Map.Map KeyADT Int',
        'unionAdtMaps a b = Map.unionWith (+) a b',
        '',
        'sumBin :: Bin Int -> Int',
        'sumBin t = runFn3 foldBinFn (+) 0 t',
        '',
        'main :: Effect Unit',
        'main = do',
        '  m1 <- opaque (Map.fromFoldable [ Tuple "a" 1, Tuple "b" 2 ])',
        '  m2 <- opaque (Map.fromFoldable [ Tuple "b" 20, Tuple "c" 3 ])',
        '  let mu = unionStrMaps m1 m2',
        '  log ("str:" <> show (Map.lookup "a" mu) <> "|" <> show (Map.lookup "b" mu) <> "|" <> show (Map.lookup "c" mu))',
        '  cm0 <- opaque (Map.singleton (Tuple 1 "x") 5)',
        '  k1 <- opaque (Tuple 1 "x")',
        '  k2 <- opaque (Tuple 2 "y")',
        '  let cm = alterComposite k2 (alterComposite k1 cm0)',
        '  log ("cmp:" <> show (Map.lookup k1 cm) <> "|" <> show (Map.lookup k2 cm))',
        '  s1 <- opaque (Set.fromFoldable [ 1, 2, 3, 4 ])',
        '  s2 <- opaque (Set.fromFoldable [ 3, 4, 5 ])',
        '  log ("set:" <> show (setOpsInt s1 s2))',
        '  nm1 <- opaque (Map.fromFoldable [ Tuple (-0.0) "z", Tuple 1.5 "a" ])',
        '  nm2 <- opaque (Map.fromFoldable [ Tuple 0.0 "!", Tuple 2.5 "b" ])',
        '  let nmu = unionNumMaps nm1 nm2',
        '  log ("num:" <> show (Map.lookup 0.0 nmu) <> "|" <> show (Map.lookup 1.5 nmu) <> "|" <> show (Map.lookup 2.5 nmu))',
        '  am1 <- opaque (Map.fromFoldable [ Tuple (KInt 1) 10, Tuple (KStr "x") 20 ])',
        '  am2 <- opaque (Map.fromFoldable [ Tuple (KInt 1) 5, Tuple (KStr "y") 30 ])',
        '  let amu = unionAdtMaps am1 am2',
        '  log ("adt:" <> show (Map.lookup (KInt 1) amu) <> "|" <> show (Map.lookup (KStr "x") amu) <> "|" <> show (Map.lookup (KStr "y") amu))',
        '  tr <- opaque (Branch 10 (Branch 3 Empty Empty) (Branch 7 Empty Empty))',
        '  log ("bin:" <> show (sumBin tr))',
        '',
      ].join('\n'),
    );

    const expected = [
      'str:(Just 1)|(Just 22)|(Just 3)',
      'cmp:(Just 6)|(Just 1)',
      'set:(Tuple 5 (Tuple 2 2))',
      'num:(Just "z!")|(Just "a")|(Just "b")',
      'adt:(Just 15)|(Just 20)|(Just 30)',
      'bin:20',
      '',
    ].join('\n');

    runPurjs(['--main', 'Main', '--output', 'out-rel', '-q'], dir);
    const relOut = execFileSync(process.execPath, [path.join(dir, 'out-rel/Main/main.mjs')], {
      encoding: 'utf8',
    });
    assert.equal(relOut, expected);

    const relMainJs = fs.readFileSync(path.join(dir, 'out-rel/Main/index.js'), 'utf8');
    // All cross-module recursive tree ops should be specialized into local workers (zero generic unsafeUnionWith/unsafeSplit/foldBinFn calls)!
    assert.doesNotMatch(relMainJs, /Data_\$\$Map_Internal\.unsafeUnionWith/);
    assert.doesNotMatch(relMainJs, /Data_\$\$Map_Internal\.unsafeSplit/);
    assert.doesNotMatch(relMainJs, /Data_\$\$Map_Internal\.unsafeIntersectionWith/);
    assert.doesNotMatch(relMainJs, /Data_\$\$Map_Internal\.unsafeDifference/);
    assert.doesNotMatch(relMainJs, /TreeLib\.foldBinFn/);

    // --dev mode must produce exact same output!
    runPurjs(['--main', 'Main', '--dev', '--output', 'out-dev', '-q'], dir);
    const devOut = execFileSync(process.execPath, [path.join(dir, 'out-dev/Main/main.mjs')], {
      encoding: 'utf8',
    });
    assert.equal(devOut, expected);
  });
});
