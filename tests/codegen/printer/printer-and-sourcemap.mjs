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
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-printer-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('printer edge cases: unary negation, arrow object body parens, reserved keys, lone surrogates', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.writeFileSync(path.join(tmp, 'spago.yaml'), 'package:\n  name: prt\n  dependencies: []\n');
    fs.writeFileSync(
      path.join(tmp, 'src/Main.js'),
      [
        'export const log = (s) => () => { console.log(s); };',
        'export const showInt = (n) => String(n);',
        'export const showNum = (n) => Object.is(n, -0) ? "-0" : String(n);',
        'export const intNeg = (x) => (-x) | 0;',
        'export const intAdd = (a) => (b) => (a + b) | 0;',
        'export const numNeg = (x) => -x;',
        'export const codeUnitAt0 = (s) => s.charCodeAt(0);',
        'export const concat = (a) => (b) => a + b;',
      ].join('\n') + '\n',
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'foreign import data Effect :: Type -> Type',
        'foreign import log :: String -> Effect Unit',
        'foreign import showInt :: Int -> String',
        'foreign import showNum :: Number -> String',
        'foreign import intNeg :: Int -> Int',
        'foreign import intAdd :: Int -> Int -> Int',
        'foreign import numNeg :: Number -> Number',
        'foreign import codeUnitAt0 :: String -> Int',
        'foreign import concat :: String -> String -> String',
        '',
        '-- Arrow returning an object literal must wrap in parentheses: (x) => ({ ... })',
        'mkRec :: Int -> { "class" :: Int, "a-b" :: Int, normal :: Int }',
        'mkRec x = { "class": x, "a-b": intNeg (-5), normal: intAdd x 1 }',
        '',
        '-- Lone UTF-16 surrogate must be escaped as \\uD800 so UTF-8 disk roundtrip preserves it.',
        'loneSurrogate :: String',
        'loneSurrogate = "\\xD800"',
        '',
        'negZero :: Number',
        'negZero = -0.0',
        '',
        'negNegZero :: Number',
        'negNegZero = numNeg (-0.0)',
        '',
        'main :: Effect Unit',
        'main =',
        '  let',
        '    r = mkRec 10',
        '    c = codeUnitAt0 loneSurrogate',
        '    sep a b = concat a (concat "," b)',
        '  in log (sep (showInt r."class") (sep (showInt r."a-b") (sep (showInt r.normal) (sep (showInt c) (sep (showNum negZero) (showNum negNegZero))))))',
        '',
      ].join('\n'),
    );

    for (const extra of [[], ['--dev']]) {
      const outDir = extra.length ? 'out-dev' : 'out-rel';
      execFileSync(
        process.execPath,
        [PURJS_JS, '--main', 'Main', '--bundle', '--output', outDir, '-q', ...extra],
        { cwd: tmp, encoding: 'utf8' },
      );
      const expected = '10,5,11,55296,-0,0\n';
      const modOut = execFileSync(process.execPath, [path.join(tmp, outDir, 'Main/main.mjs')], {
        encoding: 'utf8',
      });
      const bundleOut = execFileSync(
        process.execPath,
        [path.join(tmp, outDir, 'Main/main.bundle.mjs')],
        { encoding: 'utf8' },
      );
      assert.equal(modOut, expected);
      assert.equal(bundleOut, expected);
      const emitted = fs.readFileSync(path.join(tmp, outDir, 'Main/index.js'), 'utf8');
      assert.match(emitted, /\\ud800/i);
    }
  });
});
