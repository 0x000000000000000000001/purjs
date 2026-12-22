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
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-jspass-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('JsPass TcoRecordOpt scalarizes record & product TCO loops while preserving aliasing safety', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: jspasstest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - tuples',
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
        'import Data.Tuple (Tuple(..))',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        '',
        '-- Closed record accumulator: should be scalarized into local scalars in Release.',
        'recLoop :: Int -> { sum :: Int, prod :: Number, label :: String } -> { sum :: Int, prod :: Number, label :: String }',
        'recLoop n acc',
        '  | n <= 0 = acc',
        '  | mod n 2 == 0 = recLoop (n - 1) (acc { sum = acc.sum + n, prod = acc.prod + 0.5 })',
        '  | otherwise = recLoop (n - 1) acc',
        '',
        '-- Untagged product (Tuple) accumulator with identity branch.',
        'tupleLoop :: Int -> Tuple Int Int -> Tuple Int Int',
        'tupleLoop n (Tuple a b)',
        '  | n <= 0 = Tuple a b',
        '  | mod n 3 == 0 = tupleLoop (n - 1) (Tuple (a + n) b)',
        '  | otherwise = tupleLoop (n - 1) (Tuple a (b + 1))',
        '',
        '-- Escaping accumulator must NOT corrupt outer references when mutated.',
        'escapeCheck :: Int -> { x :: Int, y :: Int } -> { prev :: { x :: Int, y :: Int }, final :: { x :: Int, y :: Int } }',
        'escapeCheck n initRec = { prev: initRec, final: go n initRec }',
        '  where',
        '  go k r',
        '    | k <= 0 = r',
        '    | otherwise = go (k - 1) { x: r.x + 1, y: r.y + k }',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let r = recLoop 10 { sum: 0, prod: 1.0, label: "ok" }',
        '  let t = tupleLoop 9 (Tuple 0 0)',
        '  let e = escapeCheck 5 { x: 1, y: 2 }',
        '  log (show r.sum <> "," <> show r.prod <> "," <> r.label <> "," <> show t <> "," <> show e.prev.x <> "," <> show e.prev.y <> "," <> show e.final.x <> "," <> show e.final.y)',
        '',
      ].join('\n'),
    );

    const expected = '30,3.5,ok,(Tuple 18 6),1,2,6,17\n';
    for (const [dir, flags] of [
      ['out-rel', ['--main', 'Main', '--bundle', '-q']],
      ['out-dev', ['--main', 'Main', '--dev', '-q']],
    ]) {
      execFileSync(process.execPath, [PURJS_JS, ...flags, '--output', dir], {
        cwd: tmp,
        encoding: 'utf8',
      });
      const out = execFileSync(process.execPath, [path.join(tmp, dir, 'Main/main.mjs')], {
        encoding: 'utf8',
      });
      assert.equal(out, expected);
    }

    const relCode = fs.readFileSync(path.join(tmp, 'out-rel/Main/index.js'), 'utf8');
    assert.match(relCode, /while \(/);
    // Verify scalarized fields exist for recLoop without allocating `{ label, prod, sum }` every step.
    assert.match(relCode, /\$f0/);
  });
});
