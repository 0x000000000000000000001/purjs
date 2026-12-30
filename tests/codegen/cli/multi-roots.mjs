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
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-roots-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('CLI --roots enables multi-entry Release Purlog.Demand pruning and preserves library roots', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src/App'), { recursive: true });
    fs.writeFileSync(
      path.join(tmp, 'src/Shared.purs'),
      [
        'module Shared (forA, forB, forLib, unusedHelper) where',
        '',
        'forA :: String',
        'forA = "FROM_A"',
        '',
        'forB :: String',
        'forB = "FROM_B"',
        '',
        'forLib :: String',
        'forLib = "FROM_LIB"',
        '',
        'unusedHelper :: String',
        'unusedHelper = "DEAD_SENTINEL_999"',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/DeadMod.purs'),
      ['module DeadMod (deadVal) where', '', 'deadVal :: String', 'deadVal = "DEAD_MOD"', ''].join(
        '\n',
      ),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/LibRoot.purs'),
      [
        'module LibRoot (exposedValue) where',
        '',
        'import Shared (forLib)',
        '',
        'exposedValue :: String',
        'exposedValue = forLib',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/App/A.purs'),
      [
        'module App.A (main) where',
        '',
        'import Shared (forA)',
        '',
        'foreign import logStr :: String -> Unit -> Unit',
        '',
        'main :: Unit -> Unit',
        'main = logStr forA',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/App/A.js'),
      'export const logStr = (s) => () => { console.log(s); };\n',
    );
    fs.writeFileSync(
      path.join(tmp, 'src/App/B.purs'),
      [
        'module App.B (main) where',
        '',
        'import Shared (forB)',
        '',
        'foreign import logStr :: String -> Unit -> Unit',
        '',
        'main :: Unit -> Unit',
        'main = logStr forB',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/App/B.js'),
      'export const logStr = (s) => () => { console.log(s); };\n',
    );

    const outDir = path.join(tmp, 'out');
    runPurjs(
      ['--release', '--sources', 'src/**/*.purs', '--roots', 'App.A,App.B', '--output', outDir],
      tmp,
    );

    // Both entrypoints run cleanly and produce expected output
    const outA = execFileSync(process.execPath, [path.join(outDir, 'App.A/main.mjs')], {
      encoding: 'utf8',
    }).trim();
    const outB = execFileSync(process.execPath, [path.join(outDir, 'App.B/main.mjs')], {
      encoding: 'utf8',
    }).trim();
    assert.equal(outA, 'FROM_A');
    assert.equal(outB, 'FROM_B');

    // Unreachable module DeadMod and unreferenced LibRoot were pruned
    assert.equal(fs.existsSync(path.join(outDir, 'DeadMod/index.js')), false);
    assert.equal(fs.existsSync(path.join(outDir, 'LibRoot/index.js')), false);

    // Shared.js keeps forA and forB but pruned unusedHelper and forLib
    const sharedJs = fs.readFileSync(path.join(outDir, 'Shared/index.js'), 'utf8');
    assert.match(sharedJs, /FROM_A/);
    assert.match(sharedJs, /FROM_B/);
    assert.doesNotMatch(sharedJs, /DEAD_SENTINEL_999/);
    assert.doesNotMatch(sharedJs, /FROM_LIB/);

    // Including a non-main library root keeps LibRoot and its dependency forLib without emitting LibRoot/main.mjs
    runPurjs(
      [
        '--release',
        '--sources',
        'src/**/*.purs',
        '--roots',
        'App.A,App.B,LibRoot',
        '--output',
        outDir,
      ],
      tmp,
    );
    assert.equal(fs.existsSync(path.join(outDir, 'LibRoot/index.js')), true);
    assert.equal(fs.existsSync(path.join(outDir, 'LibRoot/main.mjs')), false);
    const sharedJs2 = fs.readFileSync(path.join(outDir, 'Shared/index.js'), 'utf8');
    assert.match(sharedJs2, /FROM_LIB/);
    assert.doesNotMatch(sharedJs2, /DEAD_SENTINEL_999/);

    // Unknown root fails clearly
    assert.throws(
      () =>
        runPurjs(
          [
            '--release',
            '--sources',
            'src/**/*.purs',
            '--roots',
            'App.A,NoSuchMod',
            '--output',
            outDir,
          ],
          tmp,
        ),
      (err) => err.status === 1 && /Module not found: NoSuchMod/.test(err.stderr),
    );
  });
});
