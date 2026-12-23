#!/usr/bin/env node
// Run real upstream test suites from official PureScript Registry repositories
// (zero purjs-* library forks): shallow-clones repositories pinned to exact
// package-set tags in tools/test/modtest-manifest.json, compiles each library's
// src/ + test/ suite via `purjs --spago-test --main <Test.Main>` in Release
// (modular, optional --bundle) and --dev modes, and executes them on Node
// (and optionally Bun).
import { createHash } from 'node:crypto';
import { execFileSync, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { runSpagoFetch } from './spago-helper.mjs';

const ROOT = path.resolve(fileURLToPath(new URL('../..', import.meta.url)));
const MANIFEST_PATH = path.join(ROOT, 'tools/test/modtest-manifest.json');
const DEFAULT_CACHE =
  process.env.PURJS_MODTEST_CACHE || path.join(os.homedir(), '.cache', 'purjs-modtest');
const SKIP_COPY = new Set(['.git', '.spago', 'node_modules', 'output', 'spago.yaml', 'spago.lock']);

function printHelp() {
  console.log(`Usage: ./bin/modtest [modules...] [options]

Run complete upstream test suites from official PureScript Registry packages
pinned in tools/test/modtest-manifest.json (zero purjs-* forks).

Selection:
  modules...             Package names to run (e.g. aff spec arrays). Default: all.
  --all                  Run all packages in the manifest.
  --list                 Print selected package names and exit.
  --skip-before NAME     Resume inclusively starting from package NAME.
  --shard K/N            Run shard K of N (1-indexed, round-robin).

Execution:
  --mode release|dev|both  Build modes to test (default: both).
  -d, --dev                Shorthand for --mode dev.
  --release                Shorthand for --mode release.
  --bundle                 Also emit and execute Release single-file bundle.
  --runtime node|bun|both  JS runtime(s) to execute tests on (default: node).
  -k, --keep-going         Continue after package failures and report summary.
  --bin PATH               Compiler binary (default: bin/purjs-native or bin/purjs.js).
  -c, --clean-build        Rebuild selected compiler host once before running.
  -j, --jobs N             Pass -j N to purjs.
  --timeout MS             Per-execution timeout in ms (default: 120000).
  --cache-dir DIR          Cache dir for upstream clones and shared .spago.
  --keep-workspace         Keep temporary workspaces after execution.
  -v, --verbose            Stream upstream test output live.
  -h, --help               Show this help.`);
}

function parseArgs(argv) {
  const opts = {
    targets: [],
    list: false,
    skipBefore: null,
    shard: null,
    mode: 'both',
    bundle: false,
    runtime: 'node',
    keepGoing: false,
    bin: fs.existsSync(path.join(ROOT, 'bin/purjs-native'))
      ? path.join(ROOT, 'bin/purjs-native')
      : path.join(ROOT, 'bin/purjs.js'),
    cleanBuild: false,
    jobs: null,
    timeoutMs: 120000,
    cacheDir: DEFAULT_CACHE,
    keepWorkspace: false,
    verbose: false,
    help: false,
  };

  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === '-h' || arg === '--help') opts.help = true;
    else if (arg === '--all') opts.targets = [];
    else if (arg === '--list') opts.list = true;
    else if (arg === '--skip-before') opts.skipBefore = argv[++i];
    else if (arg === '--shard') opts.shard = argv[++i];
    else if (arg === '--mode') opts.mode = argv[++i];
    else if (arg === '-d' || arg === '--dev') opts.mode = 'dev';
    else if (arg === '--release') opts.mode = 'release';
    else if (arg === '--bundle') opts.bundle = true;
    else if (arg === '--runtime') opts.runtime = argv[++i];
    else if (arg === '-k' || arg === '--keep-going') opts.keepGoing = true;
    else if (arg === '--bin') opts.bin = path.resolve(ROOT, argv[++i]);
    else if (arg === '-c' || arg === '--clean-build') opts.cleanBuild = true;
    else if (arg === '-j' || arg === '--jobs') opts.jobs = argv[++i];
    else if (arg === '--timeout') opts.timeoutMs = Number(argv[++i]);
    else if (arg === '--cache-dir') opts.cacheDir = path.resolve(argv[++i]);
    else if (arg === '--keep-workspace') opts.keepWorkspace = true;
    else if (arg === '-v' || arg === '--verbose') opts.verbose = true;
    else if (arg.startsWith('-')) throw new Error(`Unknown option: ${arg}`);
    else opts.targets.push(arg);
  }

  if (!['release', 'dev', 'both'].includes(opts.mode)) {
    throw new Error(`Invalid --mode: ${opts.mode} (expected release, dev, or both)`);
  }
  if (!['node', 'bun', 'both'].includes(opts.runtime)) {
    throw new Error(`Invalid --runtime: ${opts.runtime} (expected node, bun, or both)`);
  }
  if (opts.shard) {
    const m = /^(\d+)\/(\d+)$/.exec(opts.shard);
    if (!m) throw new Error(`Invalid --shard: ${opts.shard} (expected K/N)`);
    const k = Number(m[1]);
    const n = Number(m[2]);
    if (k < 1 || k > n) throw new Error(`Invalid --shard range: ${opts.shard}`);
    opts.shard = { k, n };
  }
  return opts;
}

function hasBun() {
  return spawnSync('bun', ['--version'], { stdio: 'ignore' }).status === 0;
}

function selectPackages(manifest, opts) {
  const byName = new Map(manifest.packages.map((p) => [p.name, p]));
  let list;
  if (opts.targets.length > 0) {
    list = [];
    for (const raw of opts.targets) {
      const name = raw.replace(/^purescript-/, '');
      const entry = byName.get(name);
      if (!entry) throw new Error(`Unknown package in manifest: ${raw}`);
      list.push(entry);
    }
  } else {
    list = [...manifest.packages];
  }
  if (opts.skipBefore) {
    const target = opts.skipBefore.replace(/^purescript-/, '');
    const idx = list.findIndex((p) => p.name === target);
    if (idx < 0) throw new Error(`--skip-before target not found: ${opts.skipBefore}`);
    list = list.slice(idx);
  }
  if (opts.shard) {
    const { k, n } = opts.shard;
    list = list.filter((_, idx) => idx % n === k - 1);
  }
  return list;
}

function ensureCloned(cacheDir, pkg) {
  const reposDir = path.join(cacheDir, 'repos');
  fs.mkdirSync(reposDir, { recursive: true });
  const dest = path.join(reposDir, `${pkg.name}-${pkg.tag}`);
  if (fs.existsSync(path.join(dest, 'src'))) return dest;
  const tmpDest = `${dest}.tmp-${process.pid}`;
  fs.rmSync(tmpDest, { recursive: true, force: true });
  const url = `https://github.com/${pkg.repo}.git`;
  const res = spawnSync(
    'git',
    [
      '-c',
      'advice.detachedHead=false',
      'clone',
      '--depth',
      '1',
      '--branch',
      pkg.tag,
      '--quiet',
      url,
      tmpDest,
    ],
    { encoding: 'utf8' },
  );
  if (res.status !== 0) {
    fs.rmSync(tmpDest, { recursive: true, force: true });
    throw new Error(`git clone failed for ${pkg.name} (${pkg.repo}@${pkg.tag}): ${res.stderr}`);
  }
  fs.rmSync(dest, { recursive: true, force: true });
  fs.renameSync(tmpDest, dest);
  return dest;
}

function ensureSharedSpago(cacheDir, manifest) {
  const allDeps = new Set();
  for (const pkg of manifest.packages) {
    allDeps.add(pkg.name);
    for (const d of pkg.deps) allDeps.add(d);
    for (const d of pkg.testDeps) allDeps.add(d);
  }
  const sortedDeps = [...allDeps].sort();
  const key = createHash('sha256')
    .update(JSON.stringify({ packageSet: manifest.packageSet, deps: sortedDeps }))
    .digest('hex')
    .slice(0, 12);
  const spagoDir = path.join(cacheDir, `spago-union-${key}`);
  const lockPath = path.join(spagoDir, 'spago.lock');
  const spagoP = path.join(spagoDir, '.spago', 'p');
  if (fs.existsSync(lockPath) && fs.existsSync(spagoP)) {
    return { spagoDir, lock: JSON.parse(fs.readFileSync(lockPath, 'utf8')) };
  }
  fs.mkdirSync(path.join(spagoDir, 'src'), { recursive: true });
  fs.writeFileSync(
    path.join(spagoDir, 'spago.yaml'),
    [
      'package:',
      '  name: purjs-modtest-union',
      '  dependencies:',
      ...sortedDeps.map((d) => `    - ${d}`),
      'workspace:',
      '  packageSet:',
      `    registry: ${manifest.packageSet}`,
      '',
    ].join('\n'),
  );
  fs.writeFileSync(path.join(spagoDir, 'src/Main.purs'), 'module Main where\n');
  console.log(
    `[modtest] Fetching shared Registry package set ${manifest.packageSet} (${sortedDeps.length} packages)...`,
  );
  const res = runSpagoFetch({ cwd: spagoDir, rootDir: ROOT });
  if (res.status !== 0) {
    throw new Error(`Shared spago fetch failed:\n${res.stdout}\n${res.stderr}`);
  }
  return { spagoDir, lock: JSON.parse(fs.readFileSync(lockPath, 'utf8')) };
}

function copyTree(srcDir, dstDir) {
  fs.mkdirSync(dstDir, { recursive: true });
  for (const entry of fs.readdirSync(srcDir, { withFileTypes: true })) {
    if (SKIP_COPY.has(entry.name)) continue;
    const src = path.join(srcDir, entry.name);
    const dst = path.join(dstDir, entry.name);
    if (entry.isDirectory()) copyTree(src, dst);
    else if (entry.isFile()) fs.copyFileSync(src, dst);
  }
}

function synthesizeWorkspace(pkg, repoDir, shared, packageSet) {
  const ws = fs.mkdtempSync(path.join(os.tmpdir(), `purjs-modtest-${pkg.name}-`));
  copyTree(repoDir, ws);
  if (pkg.buildInfo) {
    const biDir = path.join(ws, 'test', 'Spago', 'Generated');
    fs.mkdirSync(biDir, { recursive: true });
    fs.writeFileSync(
      path.join(biDir, 'BuildInfo.purs'),
      [
        'module Spago.Generated.BuildInfo where',
        '',
        'packages :: {}',
        'packages = {}',
        '',
        'pursVersion :: String',
        'pursVersion = "0.15.16"',
        '',
        'spagoVersion :: String',
        'spagoVersion = "1.0.4"',
        '',
      ].join('\n'),
    );
  }
  fs.symlinkSync(path.join(shared.spagoDir, '.spago'), path.join(ws, '.spago'));
  const yamlLines = [
    'package:',
    `  name: ${pkg.name}`,
    '  dependencies:',
    ...(pkg.deps.length > 0 ? pkg.deps.map((d) => `    - ${d}`) : ['    []']),
    '  test:',
    `    main: ${pkg.main}`,
    '    dependencies:',
    ...(pkg.testDeps.length > 0 ? pkg.testDeps.map((d) => `    - ${d}`) : ['    []']),
    'workspace:',
    '  packageSet:',
    `    registry: ${packageSet}`,
    '',
  ];
  // Avoid invalid YAML `dependencies:\n    []`; use inline `dependencies: []` when empty.
  const yamlText = yamlLines.join('\n').replace(/dependencies:\n    \[\]/g, 'dependencies: []');
  fs.writeFileSync(path.join(ws, 'spago.yaml'), yamlText);

  const lockPackages = { ...shared.lock.packages };
  delete lockPackages[pkg.name];
  const synthesizedLock = {
    workspace: {
      package_set: shared.lock.workspace?.package_set,
      packages: {
        [pkg.name]: {
          path: './',
          core: { dependencies: pkg.deps },
          test: { dependencies: pkg.testDeps },
        },
      },
      extra_packages: {},
    },
    packages: lockPackages,
  };
  fs.writeFileSync(path.join(ws, 'spago.lock'), JSON.stringify(synthesizedLock, null, 2) + '\n');
  return ws;
}

function runProcess(cmd, args, { cwd, timeoutMs, verbose }) {
  const start = performance.now();
  const res = spawnSync(cmd, args, {
    cwd,
    encoding: 'utf8',
    timeout: timeoutMs,
    maxBuffer: 32 * 1024 * 1024,
    stdio: verbose ? 'inherit' : ['ignore', 'pipe', 'pipe'],
  });
  const elapsedMs = performance.now() - start;
  if (res.error) {
    throw new Error(`${cmd} failed: ${res.error.message}`);
  }
  if (res.status !== 0) {
    const out = [res.stdout, res.stderr].filter(Boolean).join('\n').trim();
    const tail = out.split('\n').slice(-40).join('\n');
    throw new Error(`${cmd} exited with status ${res.status}${tail ? `\n${tail}` : ''}`);
  }
  return elapsedMs;
}

function runPackage(pkg, opts, shared, packageSet, runtimes) {
  const repoDir = ensureCloned(opts.cacheDir, pkg);
  const ws = synthesizeWorkspace(pkg, repoDir, shared, packageSet);
  const isJsBin = opts.bin.endsWith('.js');
  const purjsCmd = isJsBin ? process.execPath : opts.bin;
  const purjsPrefix = isJsBin ? ['--stack-size=8192', opts.bin] : [];
  const pkgRunArgs = pkg.runArgs || [];
  const jobFlags = opts.jobs ? ['-j', String(opts.jobs)] : [];
  const modes = [];
  if (opts.mode === 'release' || opts.mode === 'both') {
    const useBundle = opts.bundle && pkg.bundle !== false;
    modes.push({
      label: 'rel',
      outDir: 'output-rel',
      args: [
        '--spago-test',
        '--main',
        pkg.main,
        ...(useBundle ? ['--bundle'] : []),
        '--output',
        'output-rel',
        ...jobFlags,
        '-q',
      ],
      entries: useBundle
        ? [`output-rel/${pkg.main}/main.mjs`, `output-rel/${pkg.main}/main.bundle.mjs`]
        : [`output-rel/${pkg.main}/main.mjs`],
    });
  }
  if (opts.mode === 'dev' || opts.mode === 'both') {
    modes.push({
      label: 'dev',
      outDir: 'output-dev',
      args: [
        '--spago-test',
        '--main',
        pkg.main,
        '--dev',
        '--output',
        'output-dev',
        ...jobFlags,
        '-q',
      ],
      entries: [`output-dev/${pkg.main}/main.mjs`],
    });
  }

  const details = [];
  let keep = opts.keepWorkspace;
  try {
    for (const m of modes) {
      const buildMs = runProcess(purjsCmd, [...purjsPrefix, ...m.args], {
        cwd: ws,
        timeoutMs: opts.timeoutMs,
        verbose: opts.verbose,
      });
      const pkgRuntimes = runtimes.filter((rt) => rt !== 'bun' || pkg.bun !== false);
      for (const rt of pkgRuntimes) {
        const rtCmd = rt === 'node' ? process.execPath : 'bun';
        for (const entry of m.entries) {
          const runMs = runProcess(rtCmd, [path.join(ws, entry), ...pkgRunArgs], {
            cwd: ws,
            timeoutMs: opts.timeoutMs,
            verbose: opts.verbose,
          });
          const tag = entry.endsWith('.bundle.mjs')
            ? `${m.label}:bundle:${rt}`
            : `${m.label}:${rt}`;
          details.push(`${tag} ${(buildMs / 1000).toFixed(2)}s+${(runMs / 1000).toFixed(2)}s`);
        }
      }
    }
    return details;
  } catch (err) {
    if (opts.keepWorkspace) keep = true;
    err.workspace = keep ? ws : null;
    throw err;
  } finally {
    if (!keep) fs.rmSync(ws, { recursive: true, force: true });
  }
}

function main() {
  const opts = parseArgs(process.argv.slice(2));
  if (opts.help) {
    printHelp();
    return;
  }
  const manifest = JSON.parse(fs.readFileSync(MANIFEST_PATH, 'utf8'));
  const selected = selectPackages(manifest, opts);
  if (opts.list) {
    for (const pkg of selected) console.log(pkg.name);
    return;
  }
  if (opts.cleanBuild) {
    const script = opts.bin.endsWith('.js') ? 'build' : 'build:native';
    console.log(`[modtest] Rebuilding compiler host via npm run ${script}...`);
    execFileSync('npm', ['run', script], { cwd: ROOT, stdio: 'inherit' });
  }
  if (!fs.existsSync(opts.bin)) {
    throw new Error(`Compiler binary not found: ${opts.bin}`);
  }
  const runtimes =
    opts.runtime === 'both' ? ['node', ...(hasBun() ? ['bun'] : [])] : [opts.runtime];
  if (opts.runtime === 'bun' && !hasBun()) {
    throw new Error('Requested --runtime bun, but `bun` was not found in PATH');
  }

  console.log(
    `[modtest] Selected ${selected.length}/${manifest.packages.length} upstream Registry suites ` +
      `(mode=${opts.mode}${opts.bundle ? '+bundle' : ''}, runtime=${runtimes.join('+')}, host=${path.basename(opts.bin)})`,
  );
  const shared = ensureSharedSpago(opts.cacheDir, manifest);
  const passed = [];
  const failed = [];
  const t0 = performance.now();

  for (let i = 0; i < selected.length; i += 1) {
    const pkg = selected[i];
    const prefix = `[${String(i + 1).padStart(2, ' ')}/${selected.length}] ${pkg.name}@${pkg.tag}`;
    try {
      const details = runPackage(pkg, opts, shared, manifest.packageSet, runtimes);
      passed.push(pkg.name);
      console.log(`  [PASS] ${prefix} | ${details.join(', ')}`);
    } catch (err) {
      failed.push({ name: pkg.name, tag: pkg.tag, message: err.message });
      console.error(`  [FAIL] ${prefix}\n${err.message}`);
      if (!opts.keepGoing) {
        process.exitCode = 1;
        break;
      }
    }
  }

  const totalSec = ((performance.now() - t0) / 1000).toFixed(2);
  console.log(
    `\n[modtest] Summary: ${passed.length}/${selected.length} passed, ${failed.length} failed in ${totalSec}s.`,
  );
  if (failed.length > 0) {
    console.error(`[modtest] Failed suites: ${failed.map((f) => f.name).join(', ')}`);
    process.exitCode = 1;
  }
}

main();
