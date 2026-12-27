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
    // CountedEndoFusion emitted a private worker + inlined guard (dead guard decl pruned)
    assert.match(emitted, /__purjs_endo_w_/);
    assert.match(emitted, /46340/);
    assert.doesNotMatch(emitted, /const __purjs_endo_g_/);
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

test('Simplify.floatCommonBranchAbs preserves distinct binder idents across single-module, 3-module MTL, and multi-type arms', () => {
  const mtlDefs = `module MtlDefs where

import Prelude
import Control.Monad.Error.Class (catchError, throwError)
import Control.Monad.Except.Trans (ExceptT, runExceptT)
import Control.Monad.Reader.Class (ask, local)
import Control.Monad.Reader.Trans (ReaderT, runReaderT)
import Control.Monad.State.Class (get, put)
import Control.Monad.State.Trans (StateT, runStateT)
import Data.Either (Either)
import Data.Identity (Identity)
import Data.Newtype (unwrap)
import Data.Tuple (Tuple)

type Env = { mul :: Int, bias :: Int }

newtype Stack a = Stack (ReaderT Env (StateT Int (ExceptT String Identity)) a)
derive newtype instance Functor Stack
derive newtype instance Apply Stack
derive newtype instance Applicative Stack
derive newtype instance Bind Stack
derive newtype instance Monad Stack

withMul :: forall a. Int -> Stack a -> Stack a
withMul factor (Stack m) = Stack (local (\\e -> e { mul = e.mul * factor }) m)

stepVal :: Int -> Stack Int
stepVal x = Stack do
  e <- ask
  s <- get
  let next = s + x * e.mul + e.bias
  put next
  if next > 50 then throwError ("hi:" <> show next) else pure next

recover :: forall a. Stack a -> (String -> Stack a) -> Stack a
recover (Stack m) h = Stack (catchError m (\\err -> case h err of
  Stack m2 -> m2))

runStack :: forall a. Env -> Int -> Stack a -> Either String (Tuple a Int)
runStack env st (Stack m) = unwrap (runExceptT (runStateT (runReaderT m env) st))
`;

  const mtlRun = `module MtlRun where

import Prelude
import Data.Either (Either(..))
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import MtlDefs (recover, runStack, stepVal, withMul)

execAll :: Int -> Array Int -> String
execAll mul xs =
  let prog = traverse (\\x -> recover (if mod x 2 == 0 then withMul 2 (stepVal x) else stepVal x) (\\_ -> pure (-1))) xs
  in case runStack { mul, bias: 1 } 0 prog of
    Left e -> "L:" <> e
    Right (Tuple ys s) -> "R:" <> show ys <> ":" <> show s
`;

  const mainPurs = `module Main where

import Prelude
import Data.Number as Num
import Effect (Effect)
import Effect.Console (log)
import MtlRun as MtlRun

data Box = BoxI Int | BoxS String
newtype Label = Label String

chooseInt :: Int -> Int -> Int
chooseInt x = if mod x 2 == 0 then (\\alpha -> alpha * 3 + x) else (\\beta -> beta * 2 + x)

chooseMulti :: Boolean -> String -> Int -> String
chooseMulti flag =
  if flag then (\\lbl count -> lbl <> ":" <> show (count + 1))
  else (\\tag n -> tag <> "#" <> show (n * 2))

chooseNum :: Boolean -> Number -> Number
chooseNum flag =
  if flag then (\\lhs -> lhs + 0.5)
  else (\\rhs -> rhs - 0.5)

chooseRec :: Boolean -> { a :: Int, b :: Boolean } -> Int
chooseRec flag =
  if flag then (\\recA -> if recA.b then recA.a + 1 else recA.a)
  else (\\recB -> if recB.b then recB.a * 2 else recB.a - 1)

chooseAdt :: Boolean -> Box -> Label -> String
chooseAdt flag =
  if flag then (\\bx (Label la) -> case bx of
    BoxI n -> la <> "=" <> show n
    BoxS s -> la <> "=" <> s)
  else (\\by (Label lb) -> case by of
    BoxI n -> lb <> ":" <> show (n + 10)
    BoxS s -> lb <> ":" <> s)

main :: Effect Unit
main = do
  let fns = map (\\x -> if mod x 2 == 0 then (\\alpha -> alpha * 3 + x) else (\\beta -> beta * 2 + x)) [ 2, 3 ]
  log (show (map (\\g -> g 10) fns))
  log (MtlRun.execAll 3 [ 2 ])
  log (MtlRun.execAll 3 [ 2, 3, 10 ])
  log (show (chooseInt 4 5) <> "|" <> show (chooseInt 5 5))
  log (chooseMulti true "k" 4 <> "|" <> chooseMulti false "k" 4)
  log (show (Num.isNaN (chooseNum true Num.nan)) <> "|" <> show (chooseNum true (-0.0)) <> "|" <> show (chooseNum false 2.0))
  log (show (chooseRec true { a: 7, b: true }) <> "|" <> show (chooseRec false { a: 7, b: true }))
  log (chooseAdt true (BoxI 5) (Label "x") <> "|" <> chooseAdt false (BoxS "ok") (Label "y"))
`;

  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-rc-s1-'));
  try {
    fs.mkdirSync(path.join(dir, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(dir, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: rcs1test',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - either',
        '    - tuples',
        '    - identity',
        '    - newtype',
        '    - transformers',
        '    - foldable-traversable',
        '    - numbers',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(path.join(dir, 'src/MtlDefs.purs'), mtlDefs);
    fs.writeFileSync(path.join(dir, 'src/MtlRun.purs'), mtlRun);
    fs.writeFileSync(path.join(dir, 'src/Main.purs'), mainPurs);

    runPurjs(['--main', 'Main', '--bundle', '-q'], dir);
    runPurjs(['--main', 'Main', '--dev', '--output', 'output-dev', '-q'], dir);

    const relOut = execFileSync(process.execPath, [path.join(dir, 'output/Main/main.mjs')], {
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

    assert.equal(relOut, devOut);
    assert.equal(bundleOut, devOut);
    assert.deepEqual(relOut.trim().split('\n'), [
      '[32,23]',
      'R:[13]:13',
      'R:[13,23,-1]:23',
      '19|15',
      'k:5|k#8',
      'true|0.5|1.5',
      '8|14',
      'x=5|y:ok',
    ]);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
