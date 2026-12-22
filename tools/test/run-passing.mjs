#!/usr/bin/env node
// Autonomous, zero-purs runner for the vendored upstream PureScript compiler
// passing fixtures (tests/passing/*.purs). Uses purjs's embedded `mu` frontend
// with a pre-warmed `.mu-cache` and official PureScript Registry packages (zero
// `purjs-*` library forks). Supports modular/bundle/both, --dev, Node V8 / Bun
// JSC runtimes, parallel workers, and deterministic CI sharding (--shard K/N).
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  partitionFixtures,
  selectFixtures,
  setupPassingWorkspace,
  spawnAsync,
  warmMuCache,
} from './passing-fixtures.mjs';

const rootDir = fileURLToPath(new URL('../..', import.meta.url));
const passingDir = path.join(rootDir, 'tests/passing');
const cacheDir = path.join(rootDir, '.passing-runner-cache');

const parseArgs = (argv) => {
  const defaultNative = path.join(rootDir, 'bin/purjs-native');
  const defaultJs = path.join(rootDir, 'bin/purjs.js');
  const opts = {
    bin: fs.existsSync(defaultNative) ? defaultNative : defaultJs,
    mode: 'modular', // modular | bundle | both
    runtime: 'node', // node | bun | both
    dev: false,
    shard: null,
    jobs: Math.max(1, Math.min(4, os.cpus().length)),
    filter: null,
    fixtures: [],
    timeoutMs: 90000,
    verbose: false,
  };
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (a === '--bin') opts.bin = path.resolve(argv[++i]);
    else if (a === '--mode') opts.mode = argv[++i];
    else if (a === '--runtime') opts.runtime = argv[++i];
    else if (a === '--dev') opts.dev = true;
    else if (a === '--jobs' || a === '-j') opts.jobs = Math.max(1, Number(argv[++i]));
    else if (a === '--timeout-ms') opts.timeoutMs = Math.max(1000, Number(argv[++i]));
    else if (a === '--filter') opts.filter = argv[++i];
    else if (a === '--verbose') opts.verbose = true;
    else if (a === '--shard') {
      const m = /^(\d+)\/(\d+)$/.exec(argv[++i] ?? '');
      if (!m) throw new Error('--shard must be K/N (1-indexed, e.g. 1/4)');
      const index = Number(m[1]);
      const total = Number(m[2]);
      if (index < 1 || index > total) throw new Error(`Invalid shard ${index}/${total}`);
      opts.shard = { index, total };
    } else if (a === '-h' || a === '--help') {
      console.log(`Usage: node tools/test/run-passing.mjs [options] [fixture ...]
Options:
  --bin <path>        purjs binary (default: bin/purjs-native if present, else bin/purjs.js)
  --mode <m>          modular | bundle | both (default: modular)
  --runtime <r>       node | bun | both (default: node)
  --dev               compile fixtures using --dev profile
  --shard K/N         run deterministic 1-indexed shard K of N
  --jobs, -j <n>      parallel worker directories (default: min(4, cpus))
  --filter <substr>   only run fixtures containing substring
  --timeout-ms <ms>   per-step timeout (default: 90000)
  --verbose           print each passing fixture`);
      process.exit(0);
    } else if (a.startsWith('-')) {
      throw new Error(`Unknown option: ${a}`);
    } else {
      opts.fixtures.push(a);
    }
  }
  if (!['modular', 'bundle', 'both'].includes(opts.mode)) {
    throw new Error(`Invalid --mode ${opts.mode} (expected modular, bundle, or both)`);
  }
  if (!['node', 'bun', 'both'].includes(opts.runtime)) {
    throw new Error(`Invalid --runtime ${opts.runtime} (expected node, bun, or both)`);
  }
  return opts;
};

const runOneFixture = async (workerDir, file, opts) => {
  const name = path.basename(file);
  const t0 = performance.now();
  const srcDir = path.join(workerDir, 'src');
  fs.rmSync(srcDir, { recursive: true, force: true });
  fs.mkdirSync(srcDir, { recursive: true });
  fs.copyFileSync(file, path.join(srcDir, 'Main.purs'));
  const stem = file.slice(0, -'.purs'.length);
  if (fs.existsSync(`${stem}.js`)) {
    fs.copyFileSync(`${stem}.js`, path.join(srcDir, 'Main.js'));
  }
  if (fs.existsSync(stem) && fs.statSync(stem).isDirectory()) {
    fs.cpSync(stem, srcDir, { recursive: true });
  }
  fs.rmSync(path.join(workerDir, 'output/Main'), { recursive: true, force: true });

  const cliArgs = ['--spago', '--main', 'Main', '--output', 'output', '-q'];
  if (opts.dev) cliArgs.push('--dev');
  if (opts.mode === 'bundle') cliArgs.push('--bundle-only');
  else if (opts.mode === 'both') cliArgs.push('--bundle');

  const comp = await spawnAsync(opts.bin, cliArgs, {
    cwd: workerDir,
    timeout: opts.timeoutMs,
  });
  if (comp.error || comp.status !== 0) {
    return {
      ok: false,
      name,
      stage: 'compile',
      ms: performance.now() - t0,
      detail: comp.error ? comp.error.message : (comp.stderr || comp.stdout).trim(),
    };
  }

  const entrypoints =
    opts.mode === 'modular'
      ? ['output/Main/main.mjs']
      : opts.mode === 'bundle'
        ? ['output/Main/main.bundle.mjs']
        : ['output/Main/main.mjs', 'output/Main/main.bundle.mjs'];

  const runtimes =
    opts.runtime === 'both'
      ? [
          { label: 'node', cmd: process.execPath },
          { label: 'bun', cmd: 'bun' },
        ]
      : [
          {
            label: opts.runtime,
            cmd: opts.runtime === 'node' ? process.execPath : 'bun',
          },
        ];

  let firstOutput = null;
  for (const rt of runtimes) {
    for (const entry of entrypoints) {
      const run = await spawnAsync(rt.cmd, [entry], {
        cwd: workerDir,
        timeout: opts.timeoutMs,
      });
      if (run.error || run.status !== 0) {
        return {
          ok: false,
          name,
          stage: `${rt.label}(${path.basename(entry)})`,
          ms: performance.now() - t0,
          detail: run.error ? run.error.message : (run.stderr || run.stdout).trim(),
        };
      }
      if (run.stdout.includes('Fail')) {
        return {
          ok: false,
          name,
          stage: `assert(${rt.label}:${path.basename(entry)})`,
          ms: performance.now() - t0,
          detail: run.stdout.trim(),
        };
      }
      if (firstOutput === null) firstOutput = run.stdout;
      else if (run.stdout !== firstOutput) {
        return {
          ok: false,
          name,
          stage: `parity(${rt.label}:${path.basename(entry)})`,
          ms: performance.now() - t0,
          detail: `Output mismatch:\n--- first ---\n${firstOutput}\n--- ${rt.label}:${entry} ---\n${run.stdout}`,
        };
      }
    }
  }
  return { ok: true, name, ms: performance.now() - t0 };
};

const createWorkerDirs = (tmpRoot, baseDir, workerCount) => {
  const workerDirs = [];
  for (let w = 0; w < workerCount; w += 1) {
    const wDir = path.join(tmpRoot, `w${w}`);
    fs.mkdirSync(wDir, { recursive: true });
    fs.copyFileSync(path.join(baseDir, 'spago.yaml'), path.join(wDir, 'spago.yaml'));
    if (fs.existsSync(path.join(baseDir, 'spago.lock'))) {
      fs.copyFileSync(path.join(baseDir, 'spago.lock'), path.join(wDir, 'spago.lock'));
    }
    const baseSpago = path.join(baseDir, '.spago');
    if (fs.existsSync(baseSpago)) {
      const target = fs.lstatSync(baseSpago).isSymbolicLink()
        ? fs.readlinkSync(baseSpago)
        : baseSpago;
      fs.symlinkSync(target, path.join(wDir, '.spago'));
    }
    const muCache = path.join(baseDir, 'output/.mu-cache');
    if (fs.existsSync(muCache)) {
      fs.cpSync(muCache, path.join(wDir, 'output/.mu-cache'), { recursive: true });
    }
    workerDirs.push(wDir);
  }
  return workerDirs;
};

const main = async () => {
  const opts = parseArgs(process.argv.slice(2));
  if (!fs.existsSync(opts.bin)) throw new Error(`purjs binary not found: ${opts.bin}`);
  const { active, skipped } = partitionFixtures(selectFixtures(opts, passingDir));

  const tmpRoot = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-passing-'));
  const tStart = performance.now();
  try {
    const baseDir = path.join(tmpRoot, 'base');
    fs.mkdirSync(baseDir, { recursive: true });
    setupPassingWorkspace(baseDir, { rootDir, cacheDir });
    const tWarm0 = performance.now();
    warmMuCache(baseDir, opts);
    const warmMs = Math.round(performance.now() - tWarm0);

    const workerCount = Math.min(opts.jobs, Math.max(1, active.length));
    const workerDirs = createWorkerDirs(tmpRoot, baseDir, workerCount);

    let cursor = 0;
    const results = [];
    const runWorker = async (wDir) => {
      while (cursor < active.length) {
        const idx = cursor;
        cursor += 1;
        const r = await runOneFixture(wDir, active[idx], opts);
        results.push(r);
        if (opts.verbose && r.ok) {
          console.log(`  PASS ${r.name} (${Math.round(r.ms)} ms)`);
        } else if (!r.ok) {
          console.error(`  FAIL ${r.name} [${r.stage}] (${Math.round(r.ms)} ms):\n${r.detail}`);
        }
      }
    };
    await Promise.all(workerDirs.map(runWorker));

    const passed = results.filter((r) => r.ok);
    const failed = results.filter((r) => !r.ok);
    const totalSec = ((performance.now() - tStart) / 1000).toFixed(1);
    const slowest = [...results]
      .sort((a, b) => b.ms - a.ms)
      .slice(0, 5)
      .map((r) => `${r.name} (${Math.round(r.ms)}ms)`)
      .join(', ');
    const shardInfo = opts.shard ? ` shard=${opts.shard.index}/${opts.shard.total}` : '';
    const profileInfo = `${opts.dev ? 'dev' : 'release'} mode=${opts.mode} runtime=${opts.runtime}`;
    console.log(
      `Passing fixtures (${profileInfo}${shardInfo}, warm=${warmMs}ms, total=${totalSec}s): ${passed.length} passed, ${failed.length} failed, ${skipped.length} skipped.`,
    );
    if (slowest) console.log(`Slowest: ${slowest}`);
    if (failed.length > 0) process.exit(1);
  } finally {
    fs.rmSync(tmpRoot, { recursive: true, force: true });
  }
};

main().catch((err) => {
  console.error(`[run-passing] error: ${err.message}`);
  process.exit(1);
});
