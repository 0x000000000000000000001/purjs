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

test('contractual SHA-256 verification falls back cleanly when foreign.js is modified', () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-contract-'));
  try {
    fs.mkdirSync(path.join(dir, 'src'), { recursive: true });
    fs.mkdirSync(path.join(dir, 'custom-ffi'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(dir, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: contracttest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - arrays',
        '    - foldable-traversable',
        '    - foreign-object',
        '    - tuples',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );

    // Override ONLY Data.Functor/foreign.js via --ffi-dir (mismatching official Registry SHA-256).
    fs.mkdirSync(path.join(dir, 'custom-ffi/Data/Functor'), { recursive: true });
    fs.writeFileSync(
      path.join(dir, 'custom-ffi/Data/Functor.js'),
      [
        '// Custom patched foreign.js: adds +100 to mapped Int elements to prove fallback!',
        'export const arrayMap = function (f) {',
        '  return function (arr) {',
        '    var l = arr.length;',
        '    var result = new Array(l);',
        '    for (var i = 0; i < l; i++) {',
        '      result[i] = f(arr[i]) + 100;',
        '    }',
        '    return result;',
        '  };',
        '};',
        '',
      ].join('\n'),
    );

    fs.writeFileSync(
      path.join(dir, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Data.Foldable (foldl)',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let mapped = map (_ * 2) [ 1, 2, 3 ]',
        '  let total = foldl (+) 0 mapped',
        '  log (show mapped <> "|" <> show total)',
        '',
      ].join('\n'),
    );

    // 1. With standard Registry FFI: Data.Functor contract matches -> [2,4,6]|12
    runPurjs(['--main', 'Main', '--output', 'out-std', '-q'], dir);
    const stdOut = execFileSync(process.execPath, [path.join(dir, 'out-std/Main/main.mjs')], {
      encoding: 'utf8',
    });
    assert.equal(stdOut, '[2,4,6]|12\n');
    const stdMainJs = fs.readFileSync(path.join(dir, 'out-std/Main/index.js'), 'utf8');
    assert.doesNotMatch(stdMainJs, /Data_Functor\.arrayMap/);

    // 2. With custom patched Data.Functor.js: SHA-256 mismatches -> MUST fall back to calling Data.Functor.arrayMap!
    runPurjs(['--main', 'Main', '--ffi', 'custom-ffi', '--output', 'out-custom', '-q'], dir);
    const customOut = execFileSync(process.execPath, [path.join(dir, 'out-custom/Main/main.mjs')], {
      encoding: 'utf8',
    });
    assert.equal(customOut, '[102,104,106]|312\n');
    const customMainJs = fs.readFileSync(path.join(dir, 'out-custom/Main/index.js'), 'utf8');
    assert.match(customMainJs, /Data_Functor\.arrayMap/);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
