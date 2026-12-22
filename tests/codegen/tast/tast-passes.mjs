import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(fileURLToPath(new URL('../../..', import.meta.url)));
const PURJS_JS = path.join(ROOT, 'bin/purjs.js');

function withProject(files, fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-tast-'));
  try {
    fs.mkdirSync(path.join(dir, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(dir, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: tasttest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - either',
        '    - tuples',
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

test('Purjs.TastPass: ThunkFusion, CountedEndoFusion, and cross-module StaticSpec + Simplify (with guards & private export hygiene)', () => {
  const dictMod = `module MyDict where

import Prelude
import Data.Either (Either(..))
import Data.Tuple (Tuple(..))

type Ops =
  { step :: Int -> Int -> Int
  , wrap :: Int -> Either String (Tuple Int Int)
  }

defaultOps :: Ops
defaultOps =
  { step: \\a b -> a + b * 2
  , wrap: \\x -> Right (Tuple x (x + 1))
  }
`;

  const mainPurs = `module Main where

import Prelude

import Data.Either (Either(..))
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Console (log)
import MyDict (Ops, defaultOps)

-- 1. ThunkFusion target
newtype Lazy a = Lazy (Unit -> a)

force :: forall a. Lazy a -> a
force (Lazy f) = f unit

buildThunks :: Int -> Lazy Int -> Lazy Int
buildThunks 0 acc = acc
buildThunks n acc = buildThunks (n - 1) (Lazy \\_ -> force acc + 3)

runThunkDyn :: Int -> Int -> Int
runThunkDyn n seed = force (buildThunks n (Lazy \\_ -> seed))

-- 2. CountedEndoFusion target
type Church a = (a -> a) -> a -> a

zeroC :: forall a. Church a
zeroC _ x = x

fromInt :: Int -> Church Int
fromInt 0 = zeroC
fromInt n = let prev = fromInt (n - 1) in \\f x -> f (prev f x)

sqC :: Int -> Church Int
sqC n = let c = fromInt n in \\f x -> c (c f) x

runChurch :: Int -> Int -> Int
runChurch n seed = sqC n (_ + 2) seed

-- 3. Cross-module StaticSpec + Simplify (recursive dict specialization + Branch Abs floating + Either/Tuple elimination)
runOps :: Ops -> Int -> Int -> Int -> Either String (Tuple Int Int)
runOps ops i n acc =
  if i >= n then ops.wrap acc
  else runOps ops (i + 1) n (ops.step acc i)

main :: Effect Unit
main = do
  let tStatic = force (buildThunks 100 (Lazy \\_ -> 5))
  let tDyn0 = runThunkDyn 0 7
  let tDyn50 = runThunkDyn 50 1
  let c0 = runChurch 0 10
  let c10 = runChurch 10 3
  let r = case runOps defaultOps 0 10 0 of
        Left _ -> -1
        Right (Tuple a b) -> a * 1000 + b
  log (show [ tStatic, tDyn0, tDyn50, c0, c10, r ])
`;

  withProject({ 'src/MyDict.purs': dictMod, 'src/Main.purs': mainPurs }, (dir) => {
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

    // tStatic = 5 + 100*3 = 305
    // tDyn0 = 7
    // tDyn50 = 1 + 50*3 = 151
    // c0 = 10
    // c10 = 3 + (10*10)*2 = 203
    // runOps 0..9: sum(2*i) = 90 -> Right (Tuple 90 91) -> 90091
    const expected = '[305,7,151,10,203,90091]\n';
    assert.equal(modOut, expected);
    assert.equal(bundleOut, expected);
    assert.equal(devOut, expected);

    const emitted = fs.readFileSync(path.join(dir, 'output/Main/index.js'), 'utf8');
    // ThunkFusion emitted a private fused worker
    assert.match(emitted, /__purjs_fuse_/);
    // CountedEndoFusion emitted a private worker + guard
    assert.match(emitted, /__purjs_endo_w_/);
    assert.match(emitted, /__purjs_endo_g_/);
    // StaticSpec specialized runOps on cross-module defaultOps
    assert.match(emitted, /__purjs_spec_/);
    // Private helper names must NEVER leak into `export { ... }`!
    const exportLine = emitted
      .split('\n')
      .filter((l) => l.startsWith('export {'))
      .join('\n');
    assert.doesNotMatch(exportLine, /__purjs_/);
  });
});
