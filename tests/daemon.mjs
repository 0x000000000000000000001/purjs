import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  utimesSync,
  writeFileSync,
} from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';

const ROOT = resolve(fileURLToPath(new URL('..', import.meta.url)));
const PURJS_BIN = process.env.PURJS_DAEMON_TEST_BIN || join(ROOT, 'bin', 'purjs-native');
const SPAGO_CACHE = join(ROOT, '.spago');

function runBin(args, cwd, extraEnv = {}) {
  return spawnSync(PURJS_BIN, args, {
    cwd,
    encoding: 'utf8',
    timeout: 45_000,
    env: { ...process.env, ...extraEnv },
  });
}

function collectEmittedFiles(dir, prefix = '') {
  const out = new Map();
  if (!existsSync(dir)) return out;
  for (const ent of readdirSync(dir, { withFileTypes: true })) {
    if (ent.name.startsWith('.')) continue;
    const rel = prefix ? `${prefix}/${ent.name}` : ent.name;
    const full = join(dir, ent.name);
    if (ent.isDirectory()) {
      for (const [k, v] of collectEmittedFiles(full, rel)) out.set(k, v);
    } else if (ent.isFile()) {
      out.set(rel, readFileSync(full));
    }
  }
  return out;
}

function assertOutputParity(dirA, dirB, label) {
  const mapA = collectEmittedFiles(dirA);
  const mapB = collectEmittedFiles(dirB);
  const keysA = [...mapA.keys()].sort();
  const keysB = [...mapB.keys()].sort();
  assert.deepEqual(keysA, keysB, `${label}: emitted file list mismatch`);
  for (const k of keysA) {
    assert.ok(mapA.get(k).equals(mapB.get(k)), `${label}: byte mismatch in ${k}`);
  }
}

function writeSource(filePath, content, bumpSec = 0) {
  writeFileSync(filePath, content, 'utf8');
  if (bumpSec > 0) {
    const t = Date.now() / 1000 + bumpSec;
    utimesSync(filePath, t, t);
  }
}

function createFixtureProject(baseDir) {
  mkdirSync(join(baseDir, 'src'), { recursive: true });
  const preludeDir = readdirSync(join(SPAGO_CACHE, 'p')).find((d) => d.startsWith('prelude-'));
  const effectDir = readdirSync(join(SPAGO_CACHE, 'p')).find((d) => d.startsWith('effect-'));
  const consoleDir = readdirSync(join(SPAGO_CACHE, 'p')).find((d) => d.startsWith('console-'));
  assert.ok(preludeDir && effectDir && consoleDir, 'expected spago cache packages in purjs/.spago');

  const sources = [
    join(SPAGO_CACHE, 'p', preludeDir, 'src/**/*.purs'),
    join(SPAGO_CACHE, 'p', effectDir, 'src/**/*.purs'),
    join(SPAGO_CACHE, 'p', consoleDir, 'src/**/*.purs'),
    'src/**/*.purs',
  ];

  writeSource(
    join(baseDir, 'src', 'NativeFfi.js'),
    'export const tagValue = (s) => `[ffi:${s}]`;\n',
  );
  writeSource(
    join(baseDir, 'src', 'NativeFfi.purs'),
    ['module NativeFfi (tagValue) where', 'foreign import tagValue :: String -> String', ''].join(
      '\n',
    ),
  );
  writeSource(
    join(baseDir, 'src', 'Util.purs'),
    [
      'module Util (Payload(..), Wrap(..), renderPayload) where',
      'import Prelude',
      'import NativeFfi (tagValue)',
      'newtype Wrap = Wrap Int',
      'data Payload = PNum Number | PRec { label :: String, ok :: Boolean, count :: Wrap }',
      'renderPayload :: Payload -> String',
      'renderPayload (PNum x) = tagValue (show x)',
      'renderPayload (PRec r) = case r.count of',
      '  Wrap n -> tagValue (r.label <> ":" <> show r.ok <> ":" <> show n)',
      '',
    ].join('\n'),
  );
  writeSource(
    join(baseDir, 'src', 'Main.purs'),
    [
      'module Main (main) where',
      'import Prelude',
      'import Effect (Effect)',
      'import Effect.Console (log)',
      'import Util (Payload(..), Wrap(..), renderPayload)',
      'negZero :: Number',
      'negZero = -0.0',
      'posInf :: Number',
      'posInf = 1.0 / 0.0',
      'nanVal :: Number',
      'nanVal = 0.0 / 0.0',
      'main :: Effect Unit',
      'main = do',
      '  log (renderPayload (PRec { label: "v1", ok: true, count: Wrap 42 }))',
      '  log (renderPayload (PNum negZero) <> "|" <> show (posInf > 100.0) <> "|" <> show (nanVal == nanVal))',
      '',
    ].join('\n'),
  );
  return sources;
}

test(
  'purjs persistent daemon lifecycle, invalidation, and byte-exact parity',
  { skip: !existsSync(PURJS_BIN) },
  () => {
    const work = mkdtempSync(join(tmpdir(), 'purjs-daemon-test-'));
    const sock = join(work, 'd.sock');
    const autoSock = join(work, 'auto.sock');
    try {
      const sources = createFixtureProject(work);
      const srcFlags = sources.flatMap((g) => ['--sources', g]);

      // 1. Lifecycle: status (stopped) -> start -> start (idempotent) -> status (running)
      const st0 = runBin(['daemon', 'status', '--socket', sock], work);
      assert.notEqual(st0.status, 0, 'status before start must exit non-zero');

      const start1 = runBin(['daemon', 'start', '--socket', sock], work);
      assert.equal(start1.status, 0, start1.stderr);
      assert.match(start1.stdout, /started/);

      const start2 = runBin(['daemon', 'start', '--socket', sock], work);
      assert.equal(start2.status, 0, start2.stderr);
      assert.match(start2.stdout, /already running/);

      const st1 = runBin(['daemon', 'status', '--socket', sock], work);
      assert.equal(st1.status, 0, st1.stderr);
      assert.match(st1.stdout, /running/);

      // 2. Cold dev build via daemon vs cold CLI byte-exact parity
      const dOut = join(work, 'out-daemon');
      const cOut = join(work, 'out-cold');
      const b1 = runBin(
        [
          '--daemon',
          '--socket',
          sock,
          '--dev',
          '--main',
          'Main',
          '--output',
          dOut,
          '-q',
          ...srcFlags,
        ],
        work,
      );
      assert.equal(b1.status, 0, b1.stderr);
      const c1 = runBin(
        ['--dev', '--no-cache', '--main', 'Main', '--output', cOut, '-q', ...srcFlags],
        work,
      );
      assert.equal(c1.status, 0, c1.stderr);
      assertOutputParity(dOut, cOut, 'initial dev build');

      const run1 = execFileSync(process.execPath, [join(dOut, 'Main', 'main.mjs')], {
        encoding: 'utf8',
      });
      assert.equal(run1, '[ffi:v1:true:42]\n[ffi:0.0]|true|false\n');

      // 3. No-op build via daemon (must stay byte-identical)
      const bNoop = runBin(
        [
          '--daemon',
          '--socket',
          sock,
          '--dev',
          '--main',
          'Main',
          '--output',
          dOut,
          '-q',
          ...srcFlags,
        ],
        work,
      );
      assert.equal(bNoop.status, 0, bNoop.stderr);
      assertOutputParity(dOut, cOut, 'dev no-op');

      // 4. Literal 1-file edit in Main.purs
      const mainPath = join(work, 'src', 'Main.purs');
      writeSource(mainPath, readFileSync(mainPath, 'utf8').replace('"v1"', '"v2"'), 2);
      const bEdit = runBin(
        [
          '--daemon',
          '--socket',
          sock,
          '--dev',
          '--main',
          'Main',
          '--output',
          dOut,
          '-q',
          ...srcFlags,
        ],
        work,
      );
      assert.equal(bEdit.status, 0, bEdit.stderr);
      rmSync(cOut, { recursive: true, force: true });
      const cEdit = runBin(
        ['--dev', '--no-cache', '--main', 'Main', '--output', cOut, '-q', ...srcFlags],
        work,
      );
      assert.equal(cEdit.status, 0, cEdit.stderr);
      assertOutputParity(dOut, cOut, '1-file literal edit');
      const run2 = execFileSync(process.execPath, [join(dOut, 'Main', 'main.mjs')], {
        encoding: 'utf8',
      });
      assert.equal(run2, '[ffi:v2:true:42]\n[ffi:0.0]|true|false\n');

      // 5. FFI JS edit invalidation
      writeSource(
        join(work, 'src', 'NativeFfi.js'),
        'export const tagValue = (s) => `<ffi:${s}>`;\n',
        4,
      );
      const bFfi = runBin(
        [
          '--daemon',
          '--socket',
          sock,
          '--dev',
          '--main',
          'Main',
          '--output',
          dOut,
          '-q',
          ...srcFlags,
        ],
        work,
      );
      assert.equal(bFfi.status, 0, bFfi.stderr);
      rmSync(cOut, { recursive: true, force: true });
      const cFfi = runBin(
        ['--dev', '--no-cache', '--main', 'Main', '--output', cOut, '-q', ...srcFlags],
        work,
      );
      assert.equal(cFfi.status, 0, cFfi.stderr);
      assertOutputParity(dOut, cOut, 'FFI JS edit');
      const run3 = execFileSync(process.execPath, [join(dOut, 'Main', 'main.mjs')], {
        encoding: 'utf8',
      });
      assert.equal(run3, '<ffi:v2:true:42>\n<ffi:0.0>|true|false\n');

      // 6. Structural interface change in Util.purs (must propagate to Main.purs)
      const origUtil = readFileSync(join(work, 'src', 'Util.purs'), 'utf8');
      writeSource(
        join(work, 'src', 'Util.purs'),
        origUtil
          .replace(
            'module Util (Payload(..), Wrap(..), renderPayload)',
            'module Util (Payload(..), Wrap(..), renderPayload, extraTag)',
          )
          .replace(
            'renderPayload (PNum x) = tagValue (show x)',
            'extraTag :: String\nextraTag = "E"\nrenderPayload (PNum x) = tagValue (show x <> extraTag)',
          ),
        5,
      );
      const bStruct = runBin(
        [
          '--daemon',
          '--socket',
          sock,
          '--dev',
          '--main',
          'Main',
          '--output',
          dOut,
          '-q',
          ...srcFlags,
        ],
        work,
      );
      assert.equal(bStruct.status, 0, bStruct.stderr);
      rmSync(cOut, { recursive: true, force: true });
      const cStruct = runBin(
        ['--dev', '--no-cache', '--main', 'Main', '--output', cOut, '-q', ...srcFlags],
        work,
      );
      assert.equal(cStruct.status, 0, cStruct.stderr);
      assertOutputParity(dOut, cOut, 'structural interface change in Util.purs');
      const runStruct = execFileSync(process.execPath, [join(dOut, 'Main', 'main.mjs')], {
        encoding: 'utf8',
      });
      assert.equal(runStruct, '<ffi:v2:true:42>\n<ffi:0.0E>|true|false\n');

      // 6b. Adding a brand-new module in src/ (verifies local dir mtime invalidation)
      writeSource(
        join(work, 'src', 'Extra.purs'),
        'module Extra (suffix) where\nsuffix :: String\nsuffix = "!"\n',
        6,
      );
      writeSource(
        mainPath,
        readFileSync(mainPath, 'utf8')
          .replace('import Util', 'import Extra (suffix)\nimport Util')
          .replace('"v2"', '"v2" <> suffix'),
        6,
      );
      const bNewMod = runBin(
        [
          '--daemon',
          '--socket',
          sock,
          '--dev',
          '--main',
          'Main',
          '--output',
          dOut,
          '-q',
          ...srcFlags,
        ],
        work,
      );
      assert.equal(bNewMod.status, 0, bNewMod.stderr);
      rmSync(cOut, { recursive: true, force: true });
      const cNewMod = runBin(
        ['--dev', '--no-cache', '--main', 'Main', '--output', cOut, '-q', ...srcFlags],
        work,
      );
      assert.equal(cNewMod.status, 0, cNewMod.stderr);
      assertOutputParity(dOut, cOut, 'adding new module Extra.purs');
      const runNewMod = execFileSync(process.execPath, [join(dOut, 'Main', 'main.mjs')], {
        encoding: 'utf8',
      });
      assert.equal(runNewMod, '<ffi:v2!:true:42>\n<ffi:0.0E>|true|false\n');

      // 6c. Type error propagation + recovery
      const curUtil = readFileSync(join(work, 'src', 'Util.purs'), 'utf8');
      writeSource(
        join(work, 'src', 'Util.purs'),
        curUtil + '\nbad :: Int\nbad = "not-an-int"\n',
        8,
      );
      const bErr = runBin(
        [
          '--daemon',
          '--socket',
          sock,
          '--dev',
          '--main',
          'Main',
          '--output',
          dOut,
          '-q',
          ...srcFlags,
        ],
        work,
      );
      assert.notEqual(bErr.status, 0, 'type error must fail via daemon');
      assert.ok(bErr.stderr.length > 0, 'type error must emit diagnostics on stderr');
      writeSource(join(work, 'src', 'Util.purs'), curUtil, 10);
      const bRec = runBin(
        [
          '--daemon',
          '--socket',
          sock,
          '--dev',
          '--main',
          'Main',
          '--output',
          dOut,
          '-q',
          ...srcFlags,
        ],
        work,
      );
      assert.equal(bRec.status, 0, bRec.stderr);

      // 7. Mode switch --dev -> --release -> --dev in the SAME output directory
      const bRel = runBin(
        [
          '--daemon',
          '--socket',
          sock,
          '--release',
          '--main',
          'Main',
          '--output',
          dOut,
          '-q',
          ...srcFlags,
        ],
        work,
      );
      assert.equal(bRel.status, 0, bRel.stderr);
      rmSync(cOut, { recursive: true, force: true });
      const cRel = runBin(
        ['--release', '--no-cache', '--main', 'Main', '--output', cOut, '-q', ...srcFlags],
        work,
      );
      assert.equal(cRel.status, 0, cRel.stderr);
      assertOutputParity(dOut, cOut, 'switch to --release');

      const bRelNoop = runBin(
        [
          '--daemon',
          '--socket',
          sock,
          '--release',
          '--main',
          'Main',
          '--output',
          dOut,
          '-q',
          ...srcFlags,
        ],
        work,
      );
      assert.equal(bRelNoop.status, 0, bRelNoop.stderr);
      assertOutputParity(dOut, cOut, '--release no-op');

      const bBackDev = runBin(
        [
          '--daemon',
          '--socket',
          sock,
          '--dev',
          '--main',
          'Main',
          '--output',
          dOut,
          '-q',
          ...srcFlags,
        ],
        work,
      );
      assert.equal(bBackDev.status, 0, bBackDev.stderr);
      rmSync(cOut, { recursive: true, force: true });
      const cBackDev = runBin(
        ['--dev', '--no-cache', '--main', 'Main', '--output', cOut, '-q', ...srcFlags],
        work,
      );
      assert.equal(cBackDev.status, 0, cBackDev.stderr);
      assertOutputParity(dOut, cOut, 'switch back to --dev');

      // 8. External rm -rf output recovery (no stale CREATED_DIRS / PACK_CACHE)
      rmSync(dOut, { recursive: true, force: true });
      const bClean = runBin(
        [
          '--daemon',
          '--socket',
          sock,
          '--dev',
          '--main',
          'Main',
          '--output',
          dOut,
          '-q',
          ...srcFlags,
        ],
        work,
      );
      assert.equal(bClean.status, 0, bClean.stderr);
      assertOutputParity(dOut, cOut, 'recovery after external rm -rf output');

      // 9. Stop explicit daemon
      const stop1 = runBin(['daemon', 'stop', '--socket', sock], work);
      assert.equal(stop1.status, 0, stop1.stderr);
      assert.ok(!existsSync(sock), 'socket must be unlinked after stop');

      // 10. Auto-start on --daemon without prior daemon start
      const autoOut = join(work, 'out-auto');
      const bAuto = runBin(
        [
          '--daemon',
          '--socket',
          autoSock,
          '--dev',
          '--main',
          'Main',
          '--output',
          autoOut,
          '-q',
          ...srcFlags,
        ],
        work,
      );
      assert.equal(bAuto.status, 0, bAuto.stderr);
      assertOutputParity(autoOut, cOut, 'auto-started daemon build');
      const stAuto = runBin(['daemon', 'status', '--socket', autoSock], work);
      assert.equal(stAuto.status, 0, stAuto.stderr);
      const stopAuto = runBin(['daemon', 'stop', '--socket', autoSock], work);
      assert.equal(stopAuto.status, 0, stopAuto.stderr);
      assert.ok(!existsSync(autoSock), 'auto-started socket must be unlinked after stop');

      // 11. PURJS_DAEMON=1 opt-in env var (and --no-daemon / CI=true override)
      const envSock = join(work, 'env.sock');
      try {
        const envOut = join(work, 'out-env');
        const bEnv = runBin(
          ['--socket', envSock, '--dev', '--main', 'Main', '--output', envOut, '-q', ...srcFlags],
          work,
          { PURJS_DAEMON: '1', CI: '' },
        );
        assert.equal(bEnv.status, 0, bEnv.stderr);
        assertOutputParity(envOut, cOut, 'PURJS_DAEMON=1 auto-start');
        const stEnv = runBin(['daemon', 'status', '--socket', envSock], work);
        assert.equal(stEnv.status, 0, stEnv.stderr);
        const stopEnv = runBin(['daemon', 'stop', '--socket', envSock], work);
        assert.equal(stopEnv.status, 0, stopEnv.stderr);

        // --no-daemon must NOT start a daemon even with PURJS_DAEMON=1
        const noDaemonOut = join(work, 'out-nodaemon');
        const bNoDaemon = runBin(
          [
            '--no-daemon',
            '--socket',
            envSock,
            '--dev',
            '--main',
            'Main',
            '--output',
            noDaemonOut,
            '-q',
            ...srcFlags,
          ],
          work,
          { PURJS_DAEMON: '1', CI: '' },
        );
        assert.equal(bNoDaemon.status, 0, bNoDaemon.stderr);
        assert.ok(!existsSync(envSock), '--no-daemon must not start daemon');

        // CI=true must suppress PURJS_DAEMON=1 auto-activation
        const ciOut = join(work, 'out-ci');
        const bCi = runBin(
          ['--socket', envSock, '--dev', '--main', 'Main', '--output', ciOut, '-q', ...srcFlags],
          work,
          { PURJS_DAEMON: '1', CI: 'true' },
        );
        assert.equal(bCi.status, 0, bCi.stderr);
        assert.ok(!existsSync(envSock), 'CI=true must not auto-start daemon via PURJS_DAEMON=1');
      } finally {
        runBin(['daemon', 'stop', '--socket', envSock], work);
      }

      // 12. LRU workspace cap (max 4 workspaces in memory)
      const lruSock = join(work, 'lru.sock');
      try {
        const sLru = runBin(['daemon', 'start', '--socket', lruSock], work);
        assert.equal(sLru.status, 0, sLru.stderr);
        for (let i = 1; i <= 5; i++) {
          const outDir = join(work, `out-lru-${i}`);
          const r = runBin(
            [
              '--daemon',
              '--socket',
              lruSock,
              '--dev',
              '--main',
              'Main',
              '--output',
              outDir,
              '-q',
              ...srcFlags,
            ],
            work,
          );
          assert.equal(r.status, 0, r.stderr);
        }
        const stLru = runBin(['daemon', 'status', '--socket', lruSock], work);
        assert.equal(stLru.status, 0, stLru.stderr);
        const wsMatch = stLru.stdout.match(/workspaces=(\d+)/);
        assert.ok(wsMatch, `expected workspaces=N in status: ${stLru.stdout}`);
        assert.ok(Number(wsMatch[1]) <= 4, `expected LRU cap <= 4 workspaces, got ${wsMatch[1]}`);
      } finally {
        runBin(['daemon', 'stop', '--socket', lruSock], work);
      }

      // 13. Auto-shutdown after inactivity (PURJS_DAEMON_IDLE_SECS=1)
      const idleSock = join(work, 'idle.sock');
      try {
        const sIdle = runBin(['daemon', 'start', '--socket', idleSock], work, {
          PURJS_DAEMON_IDLE_SECS: '1',
        });
        assert.equal(sIdle.status, 0, sIdle.stderr);
        const stRunning = runBin(['daemon', 'status', '--socket', idleSock], work);
        assert.equal(stRunning.status, 0, stRunning.stderr);
        const deadline = Date.now() + 5_000;
        while (existsSync(idleSock) && Date.now() < deadline) {
          Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 100);
        }
        assert.ok(
          !existsSync(idleSock),
          'idle daemon must auto-exit and unlink socket after PURJS_DAEMON_IDLE_SECS',
        );
        const stGone = runBin(['daemon', 'status', '--socket', idleSock], work);
        assert.notEqual(stGone.status, 0, 'status after idle auto-shutdown must exit non-zero');
      } finally {
        runBin(['daemon', 'stop', '--socket', idleSock], work);
      }
      // 14. Conflicting daemon flags fail explicitly
      const conflictNoDaemon = runBin(['--daemon', '--no-daemon', '--main', 'Main'], work);
      assert.notEqual(conflictNoDaemon.status, 0);
      assert.match(conflictNoDaemon.stderr, /--daemon and --no-daemon are mutually exclusive/);

      const conflictWatch = runBin(['--daemon', '--watch', '--main', 'Main'], work);
      assert.notEqual(conflictWatch.status, 0);
      assert.match(conflictWatch.stderr, /--daemon and --watch are mutually exclusive/);
    } finally {
      runBin(['daemon', 'stop', '--socket', sock], work);
      runBin(['daemon', 'stop', '--socket', autoSock], work);
      rmSync(work, { recursive: true, force: true });
    }
  },
);

test(
  'purjs daemon invalidates nested new dirs, newly imported pruned modules, and wiped output',
  { skip: !existsSync(PURJS_BIN) },
  () => {
    const work = mkdtempSync(join(tmpdir(), 'purjs-daemon-inval-'));
    const sock = join(work, 'inval.sock');
    try {
      const preludeDir = readdirSync(join(SPAGO_CACHE, 'p')).find((d) => d.startsWith('prelude-'));
      const effectDir = readdirSync(join(SPAGO_CACHE, 'p')).find((d) => d.startsWith('effect-'));
      const consoleDir = readdirSync(join(SPAGO_CACHE, 'p')).find((d) => d.startsWith('console-'));
      assert.ok(preludeDir && effectDir && consoleDir, 'expected spago cache packages');
      const srcFlags = [
        join(SPAGO_CACHE, 'p', preludeDir, 'src/**/*.purs'),
        join(SPAGO_CACHE, 'p', effectDir, 'src/**/*.purs'),
        join(SPAGO_CACHE, 'p', consoleDir, 'src/**/*.purs'),
        'src/**/*.purs',
      ].flatMap((g) => ['--sources', g]);

      // Nested layout: no .purs directly in src/, plus an unreferenced Dormant module.
      mkdirSync(join(work, 'src', 'App'), { recursive: true });
      writeSource(
        join(work, 'src', 'App', 'Main.purs'),
        [
          'module App.Main (main) where',
          'import Prelude',
          'import Effect (Effect)',
          'import Effect.Console (log)',
          'main :: Effect Unit',
          'main = log "base"',
          '',
        ].join('\n'),
      );
      writeSource(
        join(work, 'src', 'App', 'Dormant.purs'),
        ['module App.Dormant (label) where', 'label :: String', 'label = "dormant-v1"', ''].join(
          '\n',
        ),
      );

      const dOut = join(work, 'out-daemon');
      const cOut = join(work, 'out-cold');
      const baseFlags = [
        '--daemon',
        '--socket',
        sock,
        '--dev',
        '--main',
        'App.Main',
        '--output',
        dOut,
        '-q',
        ...srcFlags,
      ];
      const coldFlags = [
        '--dev',
        '--no-cache',
        '--main',
        'App.Main',
        '--output',
        cOut,
        '-q',
        ...srcFlags,
      ];

      assert.equal(runBin(baseFlags, work).status, 0);
      assert.equal(
        execFileSync(process.execPath, [join(dOut, 'App.Main', 'main.mjs')], { encoding: 'utf8' }),
        'base\n',
      );

      // 1. Import an existing previously pruned module, then edit that newly reachable module.
      writeSource(
        join(work, 'src', 'App', 'Main.purs'),
        [
          'module App.Main (main) where',
          'import Prelude',
          'import Effect (Effect)',
          'import Effect.Console (log)',
          'import App.Dormant (label)',
          'main :: Effect Unit',
          'main = log label',
          '',
        ].join('\n'),
        2,
      );
      const bImportDormant = runBin(baseFlags, work);
      assert.equal(bImportDormant.status, 0, bImportDormant.stderr);
      assert.equal(
        execFileSync(process.execPath, [join(dOut, 'App.Main', 'main.mjs')], { encoding: 'utf8' }),
        'dormant-v1\n',
      );

      writeSource(
        join(work, 'src', 'App', 'Dormant.purs'),
        ['module App.Dormant (label) where', 'label :: String', 'label = "dormant-v2"', ''].join(
          '\n',
        ),
        4,
      );
      const bEditDormant = runBin(baseFlags, work);
      assert.equal(bEditDormant.status, 0, bEditDormant.stderr);
      assert.equal(
        execFileSync(process.execPath, [join(dOut, 'App.Main', 'main.mjs')], { encoding: 'utf8' }),
        'dormant-v2\n',
      );

      // 2. Create a brand-new sibling subdirectory under src/ (which had no direct .purs files).
      mkdirSync(join(work, 'src', 'Feature', 'Deep'), { recursive: true });
      writeSource(
        join(work, 'src', 'Feature', 'Deep', 'Helper.purs'),
        ['module Feature.Deep.Helper (msg) where', 'msg :: String', 'msg = "nested-v1"', ''].join(
          '\n',
        ),
        6,
      );
      writeSource(
        join(work, 'src', 'App', 'Main.purs'),
        [
          'module App.Main (main) where',
          'import Prelude',
          'import Effect (Effect)',
          'import Effect.Console (log)',
          'import App.Dormant (label)',
          'import Feature.Deep.Helper (msg)',
          'main :: Effect Unit',
          'main = log (label <> ":" <> msg)',
          '',
        ].join('\n'),
        8,
      );
      const bNested = runBin(baseFlags, work);
      assert.equal(bNested.status, 0, bNested.stderr);
      assert.equal(
        execFileSync(process.execPath, [join(dOut, 'App.Main', 'main.mjs')], { encoding: 'utf8' }),
        'dormant-v2:nested-v1\n',
      );

      // Edit the nested module and verify invalidation.
      writeSource(
        join(work, 'src', 'Feature', 'Deep', 'Helper.purs'),
        ['module Feature.Deep.Helper (msg) where', 'msg :: String', 'msg = "nested-v2"', ''].join(
          '\n',
        ),
        10,
      );
      const bNestedEdit = runBin(baseFlags, work);
      assert.equal(bNestedEdit.status, 0, bNestedEdit.stderr);
      assert.equal(
        execFileSync(process.execPath, [join(dOut, 'App.Main', 'main.mjs')], { encoding: 'utf8' }),
        'dormant-v2:nested-v2\n',
      );

      // 3. Wipe output/ while daemon stays warm and rebuild cleanly with byte-exact parity.
      rmSync(dOut, { recursive: true, force: true });
      const bWiped = runBin(baseFlags, work);
      assert.equal(bWiped.status, 0, bWiped.stderr);
      rmSync(cOut, { recursive: true, force: true });
      const cWiped = runBin(coldFlags, work);
      assert.equal(cWiped.status, 0, cWiped.stderr);
      assertOutputParity(dOut, cOut, 'wiped output rebuild');
    } finally {
      runBin(['daemon', 'stop', '--socket', sock], work);
      rmSync(work, { recursive: true, force: true });
    }
  },
);
