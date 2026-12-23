#!/usr/bin/env node
// Large-corpus public stress test: compile purjs's full compiler workspace
// (mu + backend-optimizer + purjs, ~400 modules) into an isolated temporary
// directory in both Release and --dev modes, then run `node --check` on every
// emitted `index.js` module.
import { execFile, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';

const execFileAsync = promisify(execFile);
const root = fileURLToPath(new URL('../..', import.meta.url));

function usage() {
  console.log(
    `Usage: node tools/test/self-compile-corpus.mjs [--bin <path>] [--skip-dev] [--min-files <n>] [--jobs <n>]

Options:
  --bin <path>       Compiler executable (default: bin/purjs-native or bin/purjs.js)
  --skip-dev         Compile Release profile only
  --min-files <n>    Minimum expected emitted index.js files (default: 300)
  --jobs <n>         Parallel node --check workers (default: min(8, cpu count))
  --help             Show this help message`,
  );
}

function parseArgs(argv) {
  const defaultNative = path.join(root, 'bin/purjs-native');
  const defaultJs = path.join(root, 'bin/purjs.js');
  const opts = {
    bin: fs.existsSync(defaultNative) ? defaultNative : defaultJs,
    skipDev: false,
    minFiles: 300,
    jobs: Math.max(1, Math.min(8, os.cpus().length || 4)),
  };
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--help' || arg === '-h') {
      usage();
      process.exit(0);
    } else if (arg === '--bin' && argv[i + 1]) {
      opts.bin = path.resolve(argv[++i]);
    } else if (arg === '--skip-dev') {
      opts.skipDev = true;
    } else if (arg === '--min-files' && argv[i + 1]) {
      opts.minFiles = Number.parseInt(argv[++i], 10);
    } else if (arg === '--jobs' && argv[i + 1]) {
      opts.jobs = Math.max(1, Number.parseInt(argv[++i], 10) || 4);
    } else {
      throw new Error(`Unknown or incomplete option: ${arg}`);
    }
  }
  return opts;
}

function collectJsModules(dir, out = []) {
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) collectJsModules(full, out);
    else if (entry.isFile() && entry.name === 'index.js') out.push(full);
  }
  return out;
}

async function checkJsFiles(files, jobs) {
  let next = 0;
  const failures = [];
  async function worker() {
    while (next < files.length) {
      const file = files[next++];
      try {
        await execFileAsync(process.execPath, ['--check', file], { maxBuffer: 4 * 1024 * 1024 });
      } catch (error) {
        failures.push(`${file}: ${(error.stderr || error.stdout || error.message).trim()}`);
      }
    }
  }
  await Promise.all(Array.from({ length: Math.min(jobs, Math.max(1, files.length)) }, worker));
  if (failures.length > 0) {
    throw new Error(
      `node --check failed on ${failures.length} module(s):\n${failures.slice(0, 10).join('\n')}`,
    );
  }
}

function runCompiler(bin, args) {
  const isJs = bin.endsWith('.js') || bin.endsWith('.mjs');
  const cmd = isJs ? process.execPath : bin;
  const cmdArgs = isJs ? [bin, ...args] : args;
  const res = spawnSync(cmd, cmdArgs, {
    cwd: root,
    stdio: 'inherit',
    maxBuffer: 64 * 1024 * 1024,
  });
  if (res.error) throw res.error;
  if (res.status !== 0) {
    throw new Error(`Compiler exited with status ${res.status}: ${cmd} ${cmdArgs.join(' ')}`);
  }
}

async function runProfile(label, opts, extraArgs, outDir) {
  const start = Date.now();
  console.log(`[self-compile-corpus] ${label}: compiling workspace into ${outDir}...`);
  runCompiler(opts.bin, ['--spago', ...extraArgs, '--output', outDir]);
  const jsFiles = collectJsModules(outDir);
  if (jsFiles.length < opts.minFiles) {
    throw new Error(`${label}: expected >= ${opts.minFiles} JS modules, found ${jsFiles.length}`);
  }
  console.log(
    `[self-compile-corpus] ${label}: running node --check on ${jsFiles.length} modules (${opts.jobs} workers)...`,
  );
  await checkJsFiles(jsFiles, opts.jobs);
  console.log(
    `[self-compile-corpus] ${label} PASS (${jsFiles.length} JS modules in ${((Date.now() - start) / 1000).toFixed(1)}s)`,
  );
}

const opts = parseArgs(process.argv.slice(2));
if (!fs.existsSync(opts.bin)) {
  throw new Error(`Compiler executable not found: ${opts.bin}`);
}

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-self-corpus-'));
try {
  await runProfile('release', opts, [], path.join(tmpDir, 'release'));
  if (!opts.skipDev) {
    await runProfile('dev', opts, ['--dev'], path.join(tmpDir, 'dev'));
  }
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
