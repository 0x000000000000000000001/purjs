import assert from 'node:assert/strict';
import { execFileSync, spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(fileURLToPath(new URL('../../..', import.meta.url)));
const PURJS_JS = path.join(ROOT, 'bin/purjs.js');
const PURJS_NATIVE = path.join(ROOT, 'bin/purjs-native');

function runBin(bin, args, cwd) {
  const cmd = bin === PURJS_JS ? process.execPath : bin;
  const argv = bin === PURJS_JS ? [PURJS_JS, ...args] : args;
  return execFileSync(cmd, argv, {
    cwd,
    encoding: 'utf8',
    stdio: ['ignore', 'pipe', 'pipe'],
  });
}

function runBinCapture(bin, args, cwd) {
  const cmd = bin === PURJS_JS ? process.execPath : bin;
  const argv = bin === PURJS_JS ? [PURJS_JS, ...args] : args;
  const res = execFileSync(cmd, argv, {
    cwd,
    encoding: 'utf8',
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  return res;
}

function withTempDir(fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-dx-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

function collectFiles(dir, base = dir) {
  const out = new Map();
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    if (entry.name.startsWith('.')) continue;
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      for (const [k, v] of collectFiles(full, base)) out.set(k, v);
    } else {
      out.set(path.relative(base, full), fs.readFileSync(full));
    }
  }
  return out;
}

function setupMultiModuleProject(dir) {
  fs.mkdirSync(path.join(dir, 'src'), { recursive: true });
  fs.writeFileSync(path.join(dir, 'spago.yaml'), 'package:\n  name: dxtest\n  dependencies: []\n');
  fs.writeFileSync(
    path.join(dir, 'src/Base.js'),
    [
      'export const intAdd = (a) => (b) => (a + b) | 0;',
      'export const showInt = (n) => String(n);',
      'export const log = (s) => () => { console.log(s); };',
      'export const crashWith = (msg) => { throw new Error(msg); };',
      'export const bindEff = (a) => (f) => () => f(a())();',
    ].join('\n') + '\n',
  );
  fs.writeFileSync(
    path.join(dir, 'src/Base.purs'),
    [
      'module Base where',
      '',
      'foreign import data Effect :: Type -> Type',
      'foreign import intAdd :: Int -> Int -> Int',
      'foreign import showInt :: Int -> String',
      'foreign import log :: String -> Effect Unit',
      'foreign import crashWith :: String -> String',
      'foreign import bindEff :: forall a b. Effect a -> (a -> Effect b) -> Effect b',
      '',
      'data Tag = Alpha | Beta Int',
      '',
      'tagScore :: Tag -> Int',
      'tagScore t = case t of',
      '  Alpha -> 10',
      '  Beta n -> intAdd n 1',
      '',
      'helper :: Int -> Int',
      'helper x = intAdd x 5',
      '',
    ].join('\n'),
  );
  fs.writeFileSync(
    path.join(dir, 'src/Mid.purs'),
    [
      'module Mid where',
      '',
      'import Base (Tag(..), helper, intAdd, tagScore)',
      '',
      'compute :: Int -> Int',
      'compute x = intAdd (helper x) (tagScore (Beta x))',
      '',
    ].join('\n'),
  );
  fs.writeFileSync(
    path.join(dir, 'src/Main.purs'),
    [
      'module Main where',
      '',
      'import Base (Effect, log, showInt)',
      'import Mid (compute)',
      '',
      'main :: Effect Unit',
      'main = log (showInt (compute 20))',
      '',
    ].join('\n'),
  );
}

test('--source-maps emits valid Source Map v3 and maps Node stack traces to .purs lines', () => {
  withTempDir((tmp) => {
    setupMultiModuleProject(tmp);
    fs.writeFileSync(
      path.join(tmp, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Base (Effect, bindEff, crashWith, log)',
        '',
        'boomHelper :: Int -> Effect Unit',
        'boomHelper _ = bindEff (log "before") (\\_ -> log (crashWith "kaboom-sourcemap"))',
        '',
        'main :: Effect Unit',
        'main = boomHelper 1',
        '',
      ].join('\n'),
    );

    const bins = [PURJS_JS, ...(fs.existsSync(PURJS_NATIVE) ? [PURJS_NATIVE] : [])];
    for (const bin of bins) {
      const outDir = bin === PURJS_JS ? 'output-js' : 'output-native';
      runBin(bin, ['--main', 'Main', '--dev', '--source-maps', '--output', outDir, '-q'], tmp);

      const indexJs = fs.readFileSync(path.join(tmp, outDir, 'Main/index.js'), 'utf8');
      assert.match(indexJs, /\/\/# sourceMappingURL=index\.js\.map\n$/);

      const mapRaw = fs.readFileSync(path.join(tmp, outDir, 'Main/index.js.map'), 'utf8');
      const mapObj = JSON.parse(mapRaw);
      assert.equal(mapObj.version, 3);
      assert.equal(mapObj.file, 'index.js');
      assert.equal(mapObj.sources[0], '../../src/Main.purs');
      assert.ok(mapObj.names.includes('boomHelper'));
      assert.ok(mapObj.mappings.length > 0);

      let stderr = '';
      try {
        execFileSync(
          process.execPath,
          ['--enable-source-maps', path.join(tmp, outDir, 'Main/main.mjs')],
          { encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] },
        );
        assert.fail('expected process to throw');
      } catch (err) {
        stderr = err.stderr || '';
      }
      assert.match(stderr, /kaboom-sourcemap/);
      assert.match(stderr, /src\/Main\.purs:/);
    }
  });
});

test('incremental cache v2: warm hits, invalidation, disk restore, and --no-cache parity', () => {
  withTempDir((tmp) => {
    setupMultiModuleProject(tmp);
    const bin = fs.existsSync(PURJS_NATIVE) ? PURJS_NATIVE : PURJS_JS;

    // 1. Cold build (Release, modular + bundle).
    runBin(bin, ['--main', 'Main', '--bundle', '-q'], tmp);
    const runOut = () =>
      execFileSync(process.execPath, [path.join(tmp, 'output/Main/main.mjs')], {
        encoding: 'utf8',
      });
    const runBundle = () =>
      execFileSync(process.execPath, [path.join(tmp, 'output/Main/main.bundle.mjs')], {
        encoding: 'utf8',
      });
    assert.equal(runOut(), '46\n');
    assert.equal(runBundle(), '46\n');

    // 2. Compare cached output byte-for-byte with fresh --no-cache build.
    runBin(
      bin,
      ['--main', 'Main', '--bundle', '--no-cache', '--output', 'output-nocache', '-q'],
      tmp,
    );
    const cachedFiles = collectFiles(path.join(tmp, 'output'));
    const noCacheFiles = collectFiles(path.join(tmp, 'output-nocache'));
    assert.deepEqual([...cachedFiles.keys()].sort(), [...noCacheFiles.keys()].sort());
    for (const [rel, buf] of cachedFiles) {
      assert.ok(noCacheFiles.get(rel).equals(buf), `Mismatch vs --no-cache on ${rel}`);
    }

    // 3. Delete generated output/Mid/index.js and verify warm build restores it from cache.
    fs.unlinkSync(path.join(tmp, 'output/Mid/index.js'));
    runBin(bin, ['--main', 'Main', '--bundle', '-q'], tmp);
    assert.ok(fs.existsSync(path.join(tmp, 'output/Mid/index.js')));
    assert.equal(runOut(), '46\n');

    // 4. Edit Base.purs (shared dependency) and verify downstream invalidation updates output.
    const baseSrc = fs.readFileSync(path.join(tmp, 'src/Base.purs'), 'utf8');
    fs.writeFileSync(path.join(tmp, 'src/Base.purs'), baseSrc.replace('intAdd x 5', 'intAdd x 50'));
    runBin(bin, ['--main', 'Main', '--bundle', '-q'], tmp);
    assert.equal(runOut(), '91\n');
    assert.equal(runBundle(), '91\n');

    // 5. Verify --jobs 1 vs --jobs 4 byte-for-byte parity.
    runBin(bin, ['--main', 'Main', '--bundle', '--jobs', '1', '--output', 'output-j1', '-q'], tmp);
    runBin(bin, ['--main', 'Main', '--bundle', '--jobs', '4', '--output', 'output-j4', '-q'], tmp);
    const j1 = collectFiles(path.join(tmp, 'output-j1'));
    const j4 = collectFiles(path.join(tmp, 'output-j4'));
    assert.deepEqual([...j1.keys()].sort(), [...j4.keys()].sort());
    for (const [rel, buf] of j1) {
      assert.ok(j4.get(rel).equals(buf), `Mismatch between --jobs 1 and --jobs 4 on ${rel}`);
    }
  });
});

test('--from-corefn compiles pre-emitted TAST corefn.json files', () => {
  withTempDir((tmp) => {
    setupMultiModuleProject(tmp);
    const bin = fs.existsSync(PURJS_NATIVE) ? PURJS_NATIVE : PURJS_JS;

    // Emit TAST corefn.json via --emit-tcorefn.
    runBin(bin, ['--main', 'Main', '--emit-tcorefn', '--output', 'out-tcf', '-q'], tmp);
    assert.ok(fs.existsSync(path.join(tmp, 'out-tcf/Main/corefn.json')));

    // Remove JS artifacts, leaving only corefn.json, then rebuild via --from-corefn.
    for (const mod of ['Base', 'Mid', 'Main']) {
      for (const f of ['index.js', 'main.mjs', 'foreign.js']) {
        const p = path.join(tmp, 'out-tcf', mod, f);
        if (fs.existsSync(p)) fs.unlinkSync(p);
      }
    }
    fs.rmSync(path.join(tmp, 'out-tcf/.purjs-cache'), { recursive: true, force: true });

    runBin(bin, ['--from-corefn', '--main', 'Main', '--output', 'out-tcf', '-q'], tmp);
    const out = execFileSync(process.execPath, [path.join(tmp, 'out-tcf/Main/main.mjs')], {
      encoding: 'utf8',
    });
    assert.equal(out, '46\n');
  });
});

test('--profile-build emits structured JSON timings on stderr', () => {
  withTempDir((tmp) => {
    setupMultiModuleProject(tmp);
    const bin = fs.existsSync(PURJS_NATIVE) ? PURJS_NATIVE : PURJS_JS;
    const cmd = bin === PURJS_JS ? process.execPath : bin;
    const argv =
      bin === PURJS_JS
        ? [PURJS_JS, '--main', 'Main', '--profile-build']
        : ['--main', 'Main', '--profile-build'];
    const res = spawnSync(cmd, argv, { cwd: tmp, encoding: 'utf8' });
    assert.equal(res.status, 0, res.stderr);
    const line = res.stderr.split('\n').find((l) => l.startsWith('[purjs] build-profile: '));
    assert.ok(line, `Missing build-profile JSON in stderr:\n${res.stderr}`);
    const payload = JSON.parse(line.slice('[purjs] build-profile: '.length));
    assert.equal(payload.version, 1);
    assert.equal(payload.status, 'completed');
    assert.ok(payload.totalMs >= 0);
    assert.ok(payload.phases.optimize);
    assert.ok(payload.phases.translate);
  });
});

test('--watch rebuilds on file edits and stops cleanly on SIGINT', () => {
  return new Promise((resolve, reject) => {
    const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-watch-'));
    const cleanup = () => fs.rmSync(tmp, { recursive: true, force: true });
    try {
      setupMultiModuleProject(tmp);
      const bin = fs.existsSync(PURJS_NATIVE) ? PURJS_NATIVE : PURJS_JS;
      const cmd = bin === PURJS_JS ? process.execPath : bin;
      const argv =
        bin === PURJS_JS
          ? [PURJS_JS, '--main', 'Main', '--dev', '--watch']
          : ['--main', 'Main', '--dev', '--watch'];
      const proc = spawn(cmd, argv, { cwd: tmp, stdio: ['ignore', 'pipe', 'pipe'] });
      let stderr = '';
      let phase = 0;
      const timer = setTimeout(() => {
        proc.kill('SIGKILL');
        cleanup();
        reject(new Error(`--watch timed out in phase ${phase}:\n${stderr}`));
      }, 15000);

      proc.stderr.on('data', (chunk) => {
        stderr += chunk.toString('utf8');
        if (phase === 0 && stderr.includes('--watch: watching')) {
          phase = 1;
          const out1 = execFileSync(process.execPath, [path.join(tmp, 'output/Main/main.mjs')], {
            encoding: 'utf8',
          });
          assert.equal(out1, '46\n');
          const src = fs.readFileSync(path.join(tmp, 'src/Main.purs'), 'utf8');
          fs.writeFileSync(
            path.join(tmp, 'src/Main.purs'),
            src.replace('compute 20', 'compute 100'),
          );
        } else if (phase === 1 && stderr.includes('--watch: change detected')) {
          const watchCount = (stderr.match(/--watch: watching/g) || []).length;
          if (watchCount >= 2) {
            phase = 2;
            const out2 = execFileSync(process.execPath, [path.join(tmp, 'output/Main/main.mjs')], {
              encoding: 'utf8',
            });
            assert.equal(out2, '206\n');
            proc.kill('SIGINT');
          }
        }
      });

      proc.on('error', (err) => {
        clearTimeout(timer);
        cleanup();
        reject(err);
      });
      proc.on('close', () => {
        clearTimeout(timer);
        try {
          assert.equal(phase, 2, `Watch did not complete rebuild:\n${stderr}`);
          cleanup();
          resolve();
        } catch (err) {
          cleanup();
          reject(err);
        }
      });
    } catch (err) {
      cleanup();
      reject(err);
    }
  });
});

test('.mu-cache invalidates cleanly when toggling --spago and --spago-test on the same workspace', () => {
  withTempDir((tmp) => {
    setupMultiModuleProject(tmp);
    fs.mkdirSync(path.join(tmp, 'test/Test'), { recursive: true });
    fs.writeFileSync(
      path.join(tmp, 'test/Test/Main.purs'),
      [
        'module Test.Main where',
        '',
        'import Base (Effect, log, showInt)',
        'import Mid (compute)',
        '',
        'main :: Effect Unit',
        'main = log (showInt (compute 100))',
        '',
      ].join('\n'),
    );

    const bin = fs.existsSync(PURJS_NATIVE) ? PURJS_NATIVE : PURJS_JS;
    const cmd = bin === PURJS_JS ? process.execPath : bin;
    const spawnPurjs = (args) =>
      spawnSync(cmd, bin === PURJS_JS ? [PURJS_JS, ...args] : args, {
        cwd: tmp,
        encoding: 'utf8',
      });

    for (const [label, extraFlags, outDir] of [
      ['release', [], 'out-toggle-rel'],
      ['dev', ['--dev'], 'out-toggle-dev'],
    ]) {
      // 1. Building Test.Main WITHOUT --spago-test must fail, and must not poison .mu-cache.
      const miss = spawnPurjs([
        '--spago',
        ...extraFlags,
        '--main',
        'Test.Main',
        '--output',
        outDir,
        '-q',
      ]);
      assert.notEqual(miss.status, 0, `${label}: expected --spago --main Test.Main to fail`);
      assert.match(miss.stderr, /Module not found: Test\.Main/);

      // 2. Enabling --spago-test on the exact same --output MUST discover Test.Main without --force.
      const hitTest = spawnPurjs([
        '--spago',
        '--spago-test',
        ...extraFlags,
        '--main',
        'Test.Main',
        '--output',
        outDir,
        '-q',
      ]);
      assert.equal(
        hitTest.status,
        0,
        `${label}: expected --spago-test to succeed:\n${hitTest.stderr}`,
      );
      const testOut = execFileSync(
        process.execPath,
        [path.join(tmp, outDir, 'Test.Main/main.mjs')],
        {
          encoding: 'utf8',
        },
      );
      assert.equal(testOut, '206\n');

      // 3. Switching back to --spago --main Main and then back to --spago-test --main Test.Main.
      const hitMain = spawnPurjs([
        '--spago',
        ...extraFlags,
        '--main',
        'Main',
        '--output',
        outDir,
        '-q',
      ]);
      assert.equal(hitMain.status, 0, `${label}: expected --spago --main Main:\n${hitMain.stderr}`);
      const mainOut = execFileSync(process.execPath, [path.join(tmp, outDir, 'Main/main.mjs')], {
        encoding: 'utf8',
      });
      assert.equal(mainOut, '46\n');

      const hitTest2 = spawnPurjs([
        '--spago',
        '--spago-test',
        ...extraFlags,
        '--main',
        'Test.Main',
        '--output',
        outDir,
        '-q',
      ]);
      assert.equal(
        hitTest2.status,
        0,
        `${label}: expected second --spago-test:\n${hitTest2.stderr}`,
      );
      const testOut2 = execFileSync(
        process.execPath,
        [path.join(tmp, outDir, 'Test.Main/main.mjs')],
        { encoding: 'utf8' },
      );
      assert.equal(testOut2, '206\n');

      // 4. Attempting --spago-test --main Test.Extra before the file exists, then creating it.
      const missingNew = spawnPurjs([
        '--spago',
        '--spago-test',
        ...extraFlags,
        '--main',
        'Test.Extra',
        '--output',
        outDir,
        '-q',
      ]);
      assert.notEqual(missingNew.status, 0);
      fs.writeFileSync(
        path.join(tmp, 'test/Test/Extra.purs'),
        [
          'module Test.Extra where',
          '',
          'import Base (Effect, log)',
          '',
          'main :: Effect Unit',
          'main = log "extra-ok"',
          '',
        ].join('\n'),
      );
      const foundNew = spawnPurjs([
        '--spago',
        '--spago-test',
        ...extraFlags,
        '--main',
        'Test.Extra',
        '--output',
        outDir,
        '-q',
      ]);
      assert.equal(
        foundNew.status,
        0,
        `${label}: expected newly added Test.Extra to be discovered without --force:\n${foundNew.stderr}`,
      );
      const extraOut = execFileSync(
        process.execPath,
        [path.join(tmp, outDir, 'Test.Extra/main.mjs')],
        { encoding: 'utf8' },
      );
      assert.equal(extraOut, 'extra-ok\n');
      fs.unlinkSync(path.join(tmp, 'test/Test/Extra.purs'));
    }
  });
});

test('--spago selects root package.name over unrelated nested lockfile subpackages in --dev and release', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'examples/shadow/src'), { recursive: true });
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      ['package:', '  name: rootapp', '  dependencies: []', ''].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'spago.lock'),
      JSON.stringify(
        {
          workspace: {
            packages: {
              shadow: {
                path: 'examples/shadow',
                core: { dependencies: [] },
                test: { dependencies: [] },
              },
              rootapp: {
                path: './',
                core: { dependencies: [] },
                test: { dependencies: [] },
              },
            },
            package_set: null,
            extra_packages: {},
          },
          packages: {},
        },
        null,
        2,
      ) + '\n',
    );
    // Unrelated nested subpackage defines Main with no sibling .js file.
    fs.writeFileSync(
      path.join(tmp, 'examples/shadow/src/Main.purs'),
      ['module Main where', '', 'shadowVal :: Int', 'shadowVal = 1', ''].join('\n'),
    );
    // Root package defines Main with foreign imports and a sibling src/Main.js file.
    fs.writeFileSync(
      path.join(tmp, 'src/Main.js'),
      'export const printMsg = (s) => () => { console.log(s); };\n',
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'foreign import data Effect :: Type -> Type',
        'foreign import printMsg :: String -> Effect Unit',
        '',
        'main :: Effect Unit',
        'main = printMsg "WINNER_OK"',
        '',
      ].join('\n'),
    );

    for (const [label, extraFlags, outDir] of [
      ['dev', ['--dev'], 'out-dev'],
      ['release', ['--release'], 'out-rel'],
    ]) {
      // Cold build
      runBin(PURJS_JS, ['--spago', ...extraFlags, '--output', outDir, '-q'], tmp);
      const out1 = execFileSync(process.execPath, [path.join(tmp, outDir, 'Main/main.mjs')], {
        encoding: 'utf8',
      }).trim();
      assert.equal(out1, 'WINNER_OK', `${label} cold output mismatch`);

      // Warm rebuild must preserve rootapp Main without corrupting cache
      runBin(PURJS_JS, ['--spago', ...extraFlags, '--output', outDir, '-q'], tmp);
      const out2 = execFileSync(process.execPath, [path.join(tmp, outDir, 'Main/main.mjs')], {
        encoding: 'utf8',
      }).trim();
      assert.equal(out2, 'WINNER_OK', `${label} warm output mismatch`);
    }

    // Explicit --sources cold --dev build with a shadowed Main also resolves winning FFI cleanly
    runBin(
      PURJS_JS,
      [
        '--sources',
        'examples/shadow/src/**/*.purs',
        '--sources',
        'src/**/*.purs',
        '--dev',
        '--output',
        'out-shadow-dev',
        '-q',
      ],
      tmp,
    );
    const outShadow = execFileSync(
      process.execPath,
      [path.join(tmp, 'out-shadow-dev/Main/main.mjs')],
      { encoding: 'utf8' },
    ).trim();
    assert.equal(outShadow, 'WINNER_OK');
  });
});
