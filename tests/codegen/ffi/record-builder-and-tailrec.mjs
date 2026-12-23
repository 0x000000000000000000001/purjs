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
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-recbuilder-tailrec-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('Record.Builder contract folding & tailRec/tailRecM direct loop fusion preserve multi-type semantics', () => {
  withTempDir((dir) => {
    fs.mkdirSync(path.join(dir, 'src'), { recursive: true });
    fs.mkdirSync(path.join(dir, 'custom-ffi/Record'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(dir, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: recbuildertailrectest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - either',
        '    - identity',
        '    - maybe',
        '    - newtype',
        '    - record',
        '    - tailrec',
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
    fs.writeFileSync(
      path.join(dir, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Control.Monad.Rec.Class (Step(..), tailRec, tailRecM)',
        'import Data.Either (Either(..))',
        'import Data.Identity (Identity)',
        'import Data.Maybe (Maybe(..))',
        'import Data.Newtype (unwrap)',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        'import Opaque (opaque)',
        'import Record.Builder as RB',
        'import Type.Proxy (Proxy(..))',
        '',
        'noinline :: forall a. a -> a',
        'noinline x = x',
        '',
        'transformRec :: Int -> { a :: Int, b :: String, c :: Number, d :: Boolean } -> { a :: Int, b :: String, count :: Number, tag :: String, extra :: Int }',
        'transformRec i base =',
        '  RB.build',
        '    ( RB.insert (Proxy :: Proxy "tag") "v1"',
        '        >>> RB.delete (Proxy :: Proxy "d")',
        '        >>> RB.rename (Proxy :: Proxy "c") (Proxy :: Proxy "count")',
        '        >>> RB.modify (Proxy :: Proxy "a") (_ + i)',
        '        >>> RB.insert (Proxy :: Proxy "extra") (i * 3 + 1)',
        '    )',
        '    base',
        '',
        'mergeRec :: { x :: Int, y :: String } -> { y :: Int, z :: Boolean } -> { x :: Int, y :: String, z :: Boolean }',
        'mergeRec r1 r2 = RB.build (RB.merge r1) r2',
        '',
        'eitherLoop :: Int -> Boolean -> Either String Int',
        'eitherLoop n failEarly = tailRecM go { i: 0, acc: 0 }',
        '  where',
        '  go st',
        '    | failEarly && st.i == 3 = Left "boom"',
        '    | st.i >= n = Right (Done st.acc)',
        '    | otherwise = Right (Loop { i: st.i + 1, acc: st.acc + st.i })',
        '',
        'maybeLoop :: Int -> Boolean -> Maybe String',
        'maybeLoop n abort = tailRecM go { i: 0, s: "" }',
        '  where',
        '  go st',
        '    | abort && st.i == 2 = Nothing',
        '    | st.i >= n = Just (Done st.s)',
        '    | otherwise = Just (Loop { i: st.i + 1, s: st.s <> show st.i })',
        '',
        'idLoop :: Int -> Int',
        'idLoop n = unwrap (tailRecM go { i: 0, acc: 1 } :: Identity Int)',
        '  where',
        '  go st',
        '    | st.i >= n = pure (Done st.acc)',
        '    | otherwise = pure (Loop { i: st.i + 1, acc: st.acc + st.i })',
        '',
        'pureLoop :: Int -> Number',
        'pureLoop n = tailRec go { i: 0, acc: 0.5 }',
        '  where',
        '  go st',
        '    | st.i >= n = Done st.acc',
        '    | otherwise = Loop { i: st.i + 1, acc: st.acc + 1.5 }',
        '',
        'dynStep :: forall a. (a -> Either String (Step a Int)) -> a -> Either String Int',
        'dynStep f init = tailRecM f init',
        '',
        'main :: Effect Unit',
        'main = do',
        '  base <- opaque { a: 10, b: "alpha", c: 2.5, d: true }',
        '  iVal <- opaque 7',
        '  let built = transformRec iVal base',
        '  log ("rb:" <> show built.a <> "|" <> built.b <> "|" <> show built.count <> "|" <> built.tag <> "|" <> show built.extra <> "|orig:" <> show base.a <> ":" <> show base.d)',
        '  r1 <- opaque { x: 1, y: "win" }',
        '  r2 <- opaque { y: 99, z: false }',
        '  let merged = mergeRec r1 r2',
        '  log ("merge:" <> show merged.x <> "|" <> merged.y <> "|" <> show merged.z)',
        '  n10 <- opaque 10',
        '  f0 <- opaque false',
        '  t0 <- opaque true',
        '  log ("either:" <> show (eitherLoop n10 f0) <> "|" <> show (eitherLoop n10 t0))',
        '  n4 <- opaque 4',
        '  log ("maybe:" <> show (maybeLoop n4 f0) <> "|" <> show (maybeLoop n4 t0))',
        '  n5 <- opaque 5',
        '  log ("id:" <> show (idLoop n5) <> "|pure:" <> show (pureLoop n4))',
        '  z0 <- opaque 0',
        '  log ("dyn:" <> show (dynStep (\\k -> if k >= 5 then Right (Done (k * 2)) else Right (Loop (k + 1))) z0))',
        '',
      ].join('\n'),
    );

    const expected = [
      'rb:17|alpha|2.5|v1|22|orig:10:true',
      'merge:1|win|false',
      'either:(Right 45)|(Left "boom")',
      'maybe:(Just "0123")|Nothing',
      'id:11|pure:6.5',
      'dyn:(Right 10)',
      '',
    ].join('\n');

    // 1. Release build: contracts + direct tailRecM fusion active
    runPurjs(['--main', 'Main', '--output', 'out-rel', '-q'], dir);
    const relOut = execFileSync(process.execPath, [path.join(dir, 'out-rel/Main/main.mjs')], {
      encoding: 'utf8',
    });
    assert.equal(relOut, expected);

    const relMainJs = fs.readFileSync(path.join(dir, 'out-rel/Main/index.js'), 'utf8');
    // Record.Builder chain should fold cleanly into a flat object literal with zero FFI / delete!
    assert.doesNotMatch(relMainJs, /Record_Builder/);
    assert.doesNotMatch(relMainJs, /\bdelete\b/);
    // Static tailRecM/tailRec loops should scalarize cleanly with zero `Loop` allocations!
    const beforeDyn = relMainJs.split('const dynStep$u')[0];
    assert.match(beforeDyn, /while \(true\)/);
    assert.doesNotMatch(beforeDyn, /\/\* Loop \*\//);

    // 2. --dev build: string tags + tailRecM fallback must produce exact same output!
    runPurjs(['--main', 'Main', '--dev', '--output', 'out-dev', '-q'], dir);
    const devOut = execFileSync(process.execPath, [path.join(dir, 'out-dev/Main/main.mjs')], {
      encoding: 'utf8',
    });
    assert.equal(devOut, expected);

    // 3. Patch Record.Builder.js -> SHA-256 mismatch -> must fall back cleanly!
    const origRb = fs.readFileSync(
      path.join(ROOT, '.spago/p/record-4.0.0/src/Record/Builder.js'),
      'utf8',
    );
    fs.writeFileSync(
      path.join(dir, 'custom-ffi/Record/Builder.js'),
      origRb.replace('rec[l] = f(rec[l]);', 'rec[l] = f(rec[l]) + 1000;'),
    );
    runPurjs(['--main', 'Main', '--ffi', 'custom-ffi', '--output', 'out-custom', '-q'], dir);
    const customOut = execFileSync(process.execPath, [path.join(dir, 'out-custom/Main/main.mjs')], {
      encoding: 'utf8',
    });
    assert.match(customOut, /rb:1017\|alpha/);
  });
});
