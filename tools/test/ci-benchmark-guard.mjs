#!/usr/bin/env node
// Two-layer CI benchmark and compile-time guardrail powered by pinned polypurs
// and the shared universal calibrator (polypurs/bin/ci/calibrator.mjs).
//
// Layer 1 (deterministic, zero timing noise, blocking):
//   - Zero-purs compilation of polypurs AppWip (pure core suite) in Release and --dev
//   - --profile-build JSON integrity: 0 rewrite-limit warnings, completed status
//   - Structural codegen sentinels on hot emitted modules (TCO while loop,
//     contractual array loop lowering, valid ESM entry)
//   - Emitted JS code size tracking (+2% warn / +5% fail against calibrated baseline)
//   - 100% exact oracle validation across all benchmarks via polypurs validate.py
//   - Incremental cache invariants (.mu-cache + .purjs-cache): warm no-op (Release
//     and --dev), entry literal edit, entry structural edit, and shared Bench.purs
//     utility edit proving mu + backend per-binding early cutoff
//
// Layer 2 (universal ~50ms C11 multi-profile probe + conditional Pass-2 ABBA):
//   - Interleaves polypurs universal probe (cpu_alu + mem_alloc) before and after
//     Release compile, --dev compile, and AppWip runtime execution
//   - Unified thresholds against calibrated baseline: +5% warn, +10% runtime fail,
//     +15% compile fail (with safe probe-scaled fallback ceilings when no calibrated
//     baseline JSON with probe ratios is supplied)
//   - Optional Pass-2 paired interleaved ABBA escalation (--base-compiler + --ab-on-alert):
//     runs only when Pass-1 crosses alert thresholds (+5% blocking confirmation gate)
//   - Generous wall-clock anti-explosion caps on incremental rebuild scenarios
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { runSpagoFetch } from './spago-helper.mjs';

const rootDir = fileURLToPath(new URL('../..', import.meta.url));
const M4_PRO_CPU_PROBE_MS = 28.5;
const M4_PRO_148_BASELINE_MS = 38.1;

export const DEFAULT_INCREMENTAL_CAPS = Object.freeze({
  maxWarmNoopMs: 10000,
  maxIncSingleMs: 15000,
  maxIncSharedMs: 20000,
});

export function parseCompileOutput(stderr) {
  const text = typeof stderr === 'string' ? stderr : '';
  const muMatch = text.match(/\[purjs\] mu: (\d+) compiled, (\d+) cached \((\d+) total\)/);
  const cacheMatch = text.match(/\[purjs\] cache: (\d+) hits, (\d+) misses, (\d+) stores/);
  const totalMatch = text.match(/\[purjs\] backend total: (\d+) ms/);
  const profileMatch = text.match(/\[purjs\] build-profile: (\{.+\})/);

  let profile = null;
  if (profileMatch) {
    try {
      profile = JSON.parse(profileMatch[1]);
    } catch {
      profile = null;
    }
  }

  return {
    muCompiled: muMatch ? Number(muMatch[1]) : null,
    muCached: muMatch ? Number(muMatch[2]) : null,
    muTotal: muMatch ? Number(muMatch[3]) : null,
    cacheHits: cacheMatch ? Number(cacheMatch[1]) : null,
    cacheMisses: cacheMatch ? Number(cacheMatch[2]) : null,
    cacheStores: cacheMatch ? Number(cacheMatch[3]) : null,
    backendTotalMs: totalMatch ? Number(totalMatch[1]) : null,
    profile,
  };
}

function isPositiveInt(v) {
  return typeof v === 'number' && Number.isInteger(v) && v > 0;
}

function isNonNegativeInt(v) {
  return typeof v === 'number' && Number.isInteger(v) && v >= 0;
}

export function evaluateIncrementalChecks({
  warmNoop,
  entryLiteral,
  entryStructural,
  sharedUtility,
  devWarmNoop = null,
  opts = {},
} = {}) {
  const skipDevRun = Boolean(opts?.skipDevRun);
  const maxWarmNoopMs = opts?.maxWarmNoopMs ?? DEFAULT_INCREMENTAL_CAPS.maxWarmNoopMs;
  const maxIncSingleMs = opts?.maxIncSingleMs ?? DEFAULT_INCREMENTAL_CAPS.maxIncSingleMs;
  const maxIncSharedMs = opts?.maxIncSharedMs ?? DEFAULT_INCREMENTAL_CAPS.maxIncSharedMs;

  const failures = [];
  const checks = {};

  const checkScenario = (key, sample, capMs, validateLayer1) => {
    const scenarioFailures = [];
    if (!sample || typeof sample !== 'object') {
      scenarioFailures.push(`Layer 1 incremental (${key}): missing compile sample`);
    } else {
      validateLayer1(sample, scenarioFailures);

      if (sample.profile && sample.profile.status && sample.profile.status !== 'completed') {
        scenarioFailures.push(
          `Layer 1 incremental (${key}): build-profile status=${sample.profile.status}`,
        );
      }

      const elapsedMs = sample.wallMs ?? sample.backendTotalMs;
      if (elapsedMs != null) {
        if (typeof elapsedMs !== 'number' || !Number.isFinite(elapsedMs) || elapsedMs < 0) {
          scenarioFailures.push(
            `Layer 2 incremental (${key}): invalid wall-clock duration ${String(elapsedMs)}`,
          );
        } else if (elapsedMs > capMs) {
          scenarioFailures.push(
            `Layer 2 incremental (${key}): wall-clock ceiling exceeded (${elapsedMs.toFixed(1)} ms > ${capMs} ms)`,
          );
        }
      }
    }

    checks[key] = {
      status: scenarioFailures.length === 0 ? 'pass' : 'fail',
      capMs,
      failures: scenarioFailures,
    };
    failures.push(...scenarioFailures);
  };

  // Active backend cache module count may be <= muTotal when Purlog.Demand prunes dead modules.
  const warmCacheTotal =
    isNonNegativeInt(warmNoop?.cacheHits) &&
    isNonNegativeInt(warmNoop?.cacheMisses) &&
    warmNoop.cacheHits + warmNoop.cacheMisses > 0
      ? warmNoop.cacheHits + warmNoop.cacheMisses
      : null;

  checkScenario('warm_noop', warmNoop, maxWarmNoopMs, (s, errs) => {
    if (!isPositiveInt(s.muTotal)) {
      errs.push(`Layer 1 incremental (warm_noop): missing/invalid muTotal (${s.muTotal})`);
    }
    if (s.muCompiled !== 0) {
      errs.push(`Layer 1 incremental (warm_noop): expected muCompiled=0, got ${s.muCompiled}`);
    }
    if (!isPositiveInt(s.muCached) || s.muCached !== s.muTotal) {
      errs.push(
        `Layer 1 incremental (warm_noop): expected muCached===muTotal (${s.muTotal}), got ${s.muCached}`,
      );
    }
    if (s.cacheMisses !== 0) {
      errs.push(`Layer 1 incremental (warm_noop): expected cacheMisses=0, got ${s.cacheMisses}`);
    }
    if (s.cacheStores !== 0) {
      errs.push(`Layer 1 incremental (warm_noop): expected cacheStores=0, got ${s.cacheStores}`);
    }
    if (s.cacheHits !== undefined && !isPositiveInt(s.cacheHits)) {
      errs.push(`Layer 1 incremental (warm_noop): expected cacheHits>0, got ${s.cacheHits}`);
    }
    if (Array.isArray(s.profile?.modules)) {
      const optimized = s.profile.modules.filter((m) => m && m.source === 'optimized');
      if (optimized.length > 0) {
        const preview = optimized
          .slice(0, 5)
          .map((m) => m.name || '?')
          .join(', ');
        errs.push(
          `Layer 1 incremental (warm_noop): expected 0 optimized modules in build-profile, got ${optimized.length} (${preview})`,
        );
      }
    }
  });

  const validateSingleEntryEdit = (key) => (s, errs) => {
    if (!isPositiveInt(s.muTotal)) {
      errs.push(`Layer 1 incremental (${key}): missing/invalid muTotal (${s.muTotal})`);
    }
    if (s.muCompiled !== 1) {
      errs.push(`Layer 1 incremental (${key}): expected muCompiled=1, got ${s.muCompiled}`);
    }
    if (s.muCached !== undefined && isPositiveInt(s.muTotal) && s.muCached !== s.muTotal - 1) {
      errs.push(
        `Layer 1 incremental (${key}): expected muCached=${s.muTotal - 1}, got ${s.muCached}`,
      );
    }
    if (s.cacheMisses !== 1) {
      errs.push(`Layer 1 incremental (${key}): expected cacheMisses=1, got ${s.cacheMisses}`);
    }
    const expectedCacheTotal = warmCacheTotal ?? (isPositiveInt(s.muTotal) ? s.muTotal : null);
    if (expectedCacheTotal == null) {
      errs.push(
        `Layer 1 incremental (${key}): cannot validate cacheHits without valid module count`,
      );
    } else if (s.cacheHits !== expectedCacheTotal - 1) {
      const detail =
        expectedCacheTotal !== s.muTotal
          ? ` (active cache modules=${expectedCacheTotal}, muTotal=${s.muTotal})`
          : '';
      errs.push(
        `Layer 1 incremental (${key}): expected cacheHits=${expectedCacheTotal - 1}${detail}, got ${s.cacheHits}`,
      );
    }
  };

  checkScenario(
    'entry_literal',
    entryLiteral,
    maxIncSingleMs,
    validateSingleEntryEdit('entry_literal'),
  );
  checkScenario(
    'entry_structural',
    entryStructural,
    maxIncSingleMs,
    validateSingleEntryEdit('entry_structural'),
  );

  checkScenario('shared_utility', sharedUtility, maxIncSharedMs, (s, errs) => {
    if (!isPositiveInt(s.muTotal)) {
      errs.push(`Layer 1 incremental (shared_utility): missing/invalid muTotal (${s.muTotal})`);
    }
    if (s.muCompiled !== 1) {
      errs.push(`Layer 1 incremental (shared_utility): expected muCompiled=1, got ${s.muCompiled}`);
    }
    if (s.muCached !== undefined && isPositiveInt(s.muTotal) && s.muCached !== s.muTotal - 1) {
      errs.push(
        `Layer 1 incremental (shared_utility): expected muCached=${s.muTotal - 1}, got ${s.muCached}`,
      );
    }
    if (!isNonNegativeInt(s.cacheMisses) || s.cacheMisses < 1 || s.cacheMisses > 3) {
      errs.push(
        `Layer 1 incremental (shared_utility): expected 1 <= cacheMisses <= 3, got ${s.cacheMisses}`,
      );
    }
  });

  if (skipDevRun) {
    checks.dev_warm_noop = { status: 'skipped', capMs: maxWarmNoopMs, failures: [] };
  } else {
    checkScenario('dev_warm_noop', devWarmNoop, maxWarmNoopMs, (s, errs) => {
      if (!isPositiveInt(s.muTotal)) {
        errs.push(`Layer 1 incremental (dev_warm_noop): missing/invalid muTotal (${s.muTotal})`);
      }
      if (s.muCompiled !== 0) {
        errs.push(
          `Layer 1 incremental (dev_warm_noop): expected muCompiled=0, got ${s.muCompiled}`,
        );
      }
      if (s.muCached !== undefined && isPositiveInt(s.muTotal) && s.muCached !== s.muTotal) {
        errs.push(
          `Layer 1 incremental (dev_warm_noop): expected muCached===muTotal (${s.muTotal}), got ${s.muCached}`,
        );
      }
    });
  }

  return {
    ok: failures.length === 0,
    checks,
    failures,
  };
}

function runCmd(cmd, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(cmd, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  return { ...res, wallMs: performance.now() - t0 };
}

function defaultPolypursDir() {
  const worktree = path.resolve(rootDir, '../polypurs-purjs');
  if (fs.existsSync(path.join(worktree, 'bin/ci/calibrator.mjs'))) return worktree;
  return path.resolve(rootDir, '../polypurs');
}

function parseArgs(argv) {
  const out = {
    bin: path.join(rootDir, 'bin/purjs-native'),
    polypurs: defaultPolypursDir(),
    jsonOut: null,
    summaryFile: process.env.GITHUB_STEP_SUMMARY || null,
    baseline: null,
    baseCompiler: null,
    abOnAlert: false,
    compileRounds: 1,
    runtimeRounds: 2,
    totalMultiplier: 3.5,
    relCompileCapMs: 60000,
    devCompileCapMs: 45000,
    skipDevRun: false,
    maxWarmNoopMs: DEFAULT_INCREMENTAL_CAPS.maxWarmNoopMs,
    maxIncSingleMs: DEFAULT_INCREMENTAL_CAPS.maxIncSingleMs,
    maxIncSharedMs: DEFAULT_INCREMENTAL_CAPS.maxIncSharedMs,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--bin') out.bin = path.resolve(argv[++i]);
    else if (a === '--polypurs') out.polypurs = path.resolve(argv[++i]);
    else if (a === '--json') out.jsonOut = path.resolve(argv[++i]);
    else if (a === '--summary-file') out.summaryFile = path.resolve(argv[++i]);
    else if (a === '--baseline') out.baseline = path.resolve(argv[++i]);
    else if (a === '--base-compiler') out.baseCompiler = path.resolve(argv[++i]);
    else if (a === '--ab-on-alert') out.abOnAlert = true;
    else if (a === '--compile-rounds') out.compileRounds = Math.max(1, Number(argv[++i]));
    else if (a === '--runtime-rounds') out.runtimeRounds = Math.max(1, Number(argv[++i]));
    else if (a === '--total-multiplier') out.totalMultiplier = Number(argv[++i]);
    else if (a === '--rel-compile-cap-ms') out.relCompileCapMs = Number(argv[++i]);
    else if (a === '--dev-compile-cap-ms') out.devCompileCapMs = Number(argv[++i]);
    else if (a === '--skip-dev-run') out.skipDevRun = true;
    else if (a === '--max-warm-noop-ms') out.maxWarmNoopMs = Number(argv[++i]);
    else if (a === '--max-inc-single-ms') out.maxIncSingleMs = Number(argv[++i]);
    else if (a === '--max-inc-shared-ms') out.maxIncSharedMs = Number(argv[++i]);
  }
  return out;
}

function measureCodeSizeBytes(dir) {
  if (!fs.existsSync(dir)) return 0;
  let total = 0;
  const walk = (d) => {
    for (const entry of fs.readdirSync(d, { withFileTypes: true })) {
      const full = path.join(d, entry.name);
      if (entry.isDirectory()) walk(full);
      else if (entry.isFile() && (entry.name.endsWith('.js') || entry.name.endsWith('.mjs'))) {
        total += fs.statSync(full).size;
      }
    }
  };
  walk(dir);
  return total;
}

function prepareWorkspace(polypursDir) {
  const casesPath = path.join(polypursDir, 'bin/benchmark/cases.json');
  if (!fs.existsSync(casesPath)) {
    throw new Error(
      `Invalid --polypurs checkout (missing bin/benchmark/cases.json): ${polypursDir}`,
    );
  }
  const work = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-bench-guard-'));
  const srcOut = path.join(work, 'src');
  fs.cpSync(path.join(polypursDir, 'src'), srcOut, {
    recursive: true,
    filter: (p) => {
      const base = path.basename(p);
      return !(
        base === 'JsonTypedAst' ||
        base.startsWith('JsonTypedAst.') ||
        base === 'JsonDecoding' ||
        base.startsWith('JsonDecoding.') ||
        base.endsWith('FFI.purs') ||
        base.endsWith('FFICheatcode.purs')
      );
    },
  });

  const genScript = `
import pathlib, sys
sys.path.insert(0, ${JSON.stringify(path.join(polypursDir, 'bin/benchmark'))})
from status_suite import all_cases, generate_suite_module
cases = all_cases()
pathlib.Path(${JSON.stringify(path.join(srcOut, 'AppWip.purs'))}).write_text(
    generate_suite_module(cases, module_name='AppWip', mode='pure')
)
print(len(cases))
`;
  const genRes = runCmd('python3', ['-B', '-c', genScript], { cwd: polypursDir, timeout: 30000 });
  if (genRes.status !== 0) {
    throw new Error(`Failed to generate AppWip.purs:\n${genRes.stderr || genRes.stdout}`);
  }
  const expectedCases = Number(genRes.stdout.trim().split('\n').pop());
  if (!Number.isInteger(expectedCases) || expectedCases < 148) {
    throw new Error(`Unexpected AppWip case count from polypurs: ${genRes.stdout.trim()}`);
  }

  const spagoYaml = `package:
  name: purjs-bench-guard
  dependencies:
    - arrays
    - console
    - control
    - effect
    - either
    - enums
    - exceptions
    - foldable-traversable
    - foreign-object
    - functions
    - identity
    - integers
    - lazy
    - lists
    - maybe
    - newtype
    - nonempty
    - numbers
    - ordered-collections
    - partial
    - prelude
    - record
    - refs
    - st
    - strings
    - tailrec
    - transformers
    - tuples
    - unfoldable
    - unsafe-coerce
workspace:
  packageSet:
    registry: 77.10.1
`;
  fs.writeFileSync(path.join(work, 'spago.yaml'), spagoYaml);

  const localSpago = path.join(rootDir, '.spago');
  if (fs.existsSync(localSpago)) {
    fs.cpSync(localSpago, path.join(work, '.spago'), { recursive: true });
  }
  const fetched = runSpagoFetch({ cwd: work, rootDir, timeout: 180000 });
  if (fetched.status !== 0) {
    throw new Error(`spago fetch failed:\n${fetched.stderr || fetched.stdout}`);
  }
  return { work, expectedCases };
}

function checkCodegenSentinels(outDir) {
  const checks = [];
  const tcoFile = path.join(outDir, 'Test.TCO/index.js');
  const tcoSrc = fs.existsSync(tcoFile) ? fs.readFileSync(tcoFile, 'utf8') : '';
  checks.push({
    name: 'Test.TCO while-loop lowering',
    ok: /\bwhile\s*\(/.test(tcoSrc),
    detail: /\bwhile\s*\(/.test(tcoSrc) ? 'while loop emitted' : 'missing while loop in Test.TCO',
  });

  const arrFile = path.join(outDir, 'Test.ArrayMap10000/index.js');
  const arrSrc = fs.existsSync(arrFile) ? fs.readFileSync(arrFile, 'utf8') : '';
  checks.push({
    name: 'ArrayMap10000 unboxed loop lowering',
    ok: /\bfor\s*\(/.test(arrSrc) || /\bwhile\s*\(/.test(arrSrc),
    detail: arrSrc.length > 0 ? `${arrSrc.length} bytes emitted` : 'missing Test.ArrayMap10000',
  });

  const entryFile = path.join(outDir, 'AppWip/main.mjs');
  checks.push({
    name: 'AppWip ESM entry emitted',
    ok: fs.existsSync(entryFile),
    detail: fs.existsSync(entryFile) ? 'output/AppWip/main.mjs present' : 'missing entry',
  });
  return checks;
}

function invokeCompiler(compilerBin, work, extraArgs, { noCache = false } = {}) {
  const isJsBin = compilerBin.endsWith('.js');
  const fullArgs = [
    '--spago',
    ...(noCache ? ['--no-cache'] : []),
    '--main',
    'AppWip',
    ...extraArgs,
  ];
  const res = runCmd(
    isJsBin ? process.execPath : compilerBin,
    isJsBin ? [compilerBin, ...fullArgs] : fullArgs,
    { cwd: work, timeout: 180000 },
  );
  if (res.status !== 0) {
    throw new Error(`AppWip compile failed (${compilerBin}):\n${res.stderr.slice(-2000)}`);
  }
  return res;
}

function locateBenchPurs(work) {
  for (const rel of ['src/common/Bench.purs', 'src/Bench.purs']) {
    const full = path.join(work, rel);
    if (fs.existsSync(full)) return full;
  }
  throw new Error(
    `Missing Bench.purs in workspace (checked src/common/Bench.purs and src/Bench.purs): ${work}`,
  );
}

function applyEntryLiteralEdit(source) {
  const anchor = 'Preparing benchmark fixtures outside the measured actions...';
  if (source.includes(anchor)) {
    return source.replace(
      anchor,
      'Preparing benchmark fixtures outside the measured actions [inc-literal]...',
    );
  }
  const mutated = source.replace(/log "/, 'log "[inc-literal] ');
  if (mutated === source) {
    throw new Error('Failed to apply entryLiteral edit to AppWip.purs');
  }
  return mutated;
}

function applyEntryStructuralEdit(source) {
  const pattern = /main :: Effect Unit\r?\nmain = do/;
  if (!pattern.test(source)) {
    throw new Error('Failed to locate main :: Effect Unit in AppWip.purs for entryStructural edit');
  }
  return source.replace(
    pattern,
    [
      'benchGuardStructuralHelper :: String -> Effect Unit',
      'benchGuardStructuralHelper msg = log msg',
      '',
      'main :: Effect Unit',
      'main = do',
      '  benchGuardStructuralHelper "inc-structural-guard"',
    ].join('\n'),
  );
}

function applySharedUtilityEdit(source) {
  if (source.includes('Batch iterations: ')) {
    return source.replace('Batch iterations: ', 'Batch iterations [inc-guard]: ');
  }
  if (source.includes('(Output & Warm-up)')) {
    return source.replace('(Output & Warm-up)', '(Output & Warm-up [inc-guard])');
  }
  throw new Error('Failed to apply sharedUtility edit inside runBench in Bench.purs');
}

function summarizeIncrementalSample(sample) {
  if (!sample) return null;
  const optimizedModules = Array.isArray(sample.profile?.modules)
    ? sample.profile.modules.filter((m) => m && m.source === 'optimized').length
    : null;
  return {
    wallMs: Number(sample.wallMs.toFixed(3)),
    backendTotalMs: sample.backendTotalMs,
    muCompiled: sample.muCompiled,
    muCached: sample.muCached,
    muTotal: sample.muTotal,
    cacheHits: sample.cacheHits,
    cacheMisses: sample.cacheMisses,
    cacheStores: sample.cacheStores,
    profileStatus: sample.profile?.status ?? null,
    optimizedModules,
  };
}

function runAndValidateAppWip(polypursDir, work, outDir) {
  const execRes = runCmd(process.execPath, [path.join(work, outDir, 'AppWip/main.mjs')], {
    cwd: work,
    timeout: 180000,
  });
  if (execRes.status !== 0) {
    throw new Error(`AppWip execution failed:\n${execRes.stderr.slice(-2000)}`);
  }
  const valScript = `
import json, sys
sys.path.insert(0, ${JSON.stringify(path.join(polypursDir, 'bin/benchmark'))})
from validate import validate_output
res = validate_output(sys.stdin.read(), 'pure')
print(json.dumps(res))
`;
  const valRes = runCmd('python3', ['-B', '-c', valScript], {
    input: execRes.stdout,
    timeout: 30000,
  });
  if (valRes.status !== 0) {
    throw new Error(`Oracle validation failed:\n${valRes.stderr || valRes.stdout}`);
  }
  const validated = JSON.parse(valRes.stdout);
  const totalMs = validated.times_us.reduce((a, b) => a + b, 0) / 1000;
  return {
    elapsedMs: totalMs,
    payload: { cases: validated.labels.length, totalMs },
  };
}

function readBaselineJson(baselinePath) {
  if (!baselinePath || !fs.existsSync(baselinePath)) return null;
  return JSON.parse(fs.readFileSync(baselinePath, 'utf8'));
}

function writeSummaryMarkdown(summaryPath, report) {
  if (!summaryPath) return;
  const lines = [
    '### purjs Benchmark Guardrail (Universal Calibrator)',
    '',
    `- Probe: \`${report.probe.kind}\` (cpu=${report.probe.cpu_ms} ms, mem=${report.probe.mem_ms} ms, composite=${report.probe.composite_ms} ms)`,
    `- Code size (Release AppWip): \`${report.codeSizeBytes.toLocaleString()} B\``,
    `- Oracles: \`${report.runtime.cases}/${report.runtime.expectedCases}\` exact PASS`,
    '',
    '| Metric | Raw median (ms) | Probe median (ms) | Normalized ratio | Status |',
    '| --- | ---: | ---: | ---: | --- |',
    `| Compile Release | ${report.compile.release.rawMedianMs.toFixed(1)} | ${report.compile.release.probeMedianMs.toFixed(2)} | ${report.compile.release.normMedianRatio.toFixed(3)}x | ${report.evaluations.compile_release.status.toUpperCase()} (${report.evaluations.compile_release.reason}) |`,
  ];
  if (report.compile.dev && report.evaluations.compile_dev) {
    lines.push(
      `| Compile --dev | ${report.compile.dev.rawMedianMs.toFixed(1)} | ${report.compile.dev.probeMedianMs.toFixed(2)} | ${report.compile.dev.normMedianRatio.toFixed(3)}x | ${report.evaluations.compile_dev.status.toUpperCase()} (${report.evaluations.compile_dev.reason}) |`,
    );
  }
  lines.push(
    `| Runtime AppWip (${report.runtime.cases} cases) | ${report.runtime.rawMedianMs.toFixed(2)} | ${report.runtime.probeMedianMs.toFixed(2)} | ${report.runtime.normMedianRatio.toFixed(4)}x | ${report.evaluations.runtime.status.toUpperCase()} (${report.evaluations.runtime.reason}) |`,
  );
  if (report.incremental?.scenarios) {
    const incRows = [
      ['Incremental warm no-op (Release)', 'warmNoop', 'warm_noop'],
      ['Incremental entry literal', 'entryLiteral', 'entry_literal'],
      ['Incremental entry structural', 'entryStructural', 'entry_structural'],
      ['Incremental shared utility (Bench)', 'sharedUtility', 'shared_utility'],
      ['Incremental warm no-op (--dev)', 'devWarmNoop', 'dev_warm_noop'],
    ];
    for (const [label, sampleKey, checkKey] of incRows) {
      const sample = report.incremental.scenarios[sampleKey];
      const check = report.incremental.checks?.[checkKey];
      if (!sample || !check || check.status === 'skipped') continue;
      const cachePart =
        sample.cacheHits != null
          ? `, cache=${sample.cacheHits}h/${sample.cacheMisses}m/${sample.cacheStores}s`
          : '';
      const detail = `mu=${sample.muCompiled}/${sample.muTotal}${cachePart}, cap ${check.capMs} ms`;
      lines.push(
        `| ${label} | ${sample.wallMs.toFixed(1)} | - | - | ${check.status.toUpperCase()} (${detail}) |`,
      );
    }
  }
  lines.push('');
  if (Object.keys(report.abEscalations).length > 0) {
    lines.push('#### Pass-2 Paired ABBA Escalations', '');
    for (const [metric, ab] of Object.entries(report.abEscalations)) {
      const pct = ((ab.pairedMedianRatio - 1) * 100).toFixed(1);
      lines.push(
        `- \`${metric}\`: base=${ab.baseMedianMs.toFixed(2)} ms, head=${ab.headMedianMs.toFixed(2)} ms, paired=${pct >= 0 ? '+' : ''}${pct}% (${ab.pairs} pairs)`,
      );
    }
    lines.push('');
  }
  fs.appendFileSync(summaryPath, lines.join('\n') + '\n');
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  if (!fs.existsSync(opts.bin)) throw new Error(`Missing purjs binary: ${opts.bin}`);
  if (opts.baseCompiler && !fs.existsSync(opts.baseCompiler)) {
    throw new Error(`Missing --base-compiler binary: ${opts.baseCompiler}`);
  }

  const calibratorPath = path.join(opts.polypurs, 'bin/ci/calibrator.mjs');
  if (!fs.existsSync(calibratorPath)) {
    throw new Error(
      `Missing universal calibrator (${calibratorPath}); update polypurs pin to >= 2a555e33`,
    );
  }
  const { runUniversalProbe, measureInterleaved, runPairedAB, evaluateMetric, DEFAULT_THRESHOLDS } =
    await import(pathToFileURL(calibratorPath).href);

  const failures = [];
  const warnings = [];
  const baseline = readBaselineJson(opts.baseline);

  const probe = runUniversalProbe({ rounds: 3 });
  const rawScale = Number(probe.cpu_ms) / M4_PRO_CPU_PROBE_MS;
  const fallbackScale = Math.min(4.0, Math.max(1.0, rawScale));
  console.log(
    `Universal probe (${probe.kind}): cpu=${probe.cpu_ms} ms, mem=${probe.mem_ms} ms, composite=${probe.composite_ms} ms (fallback scale=${fallbackScale.toFixed(2)}x)`,
  );

  const { work, expectedCases } = prepareWorkspace(opts.polypurs);
  try {
    const checkProfileBuild = (label, stderr) => {
      if (/rewrite limit/i.test(stderr)) {
        failures.push(`Layer 1 ${label}: rewrite-limit warning emitted`);
      }
      const { profile } = parseCompileOutput(stderr);
      if (!profile) {
        failures.push(`Layer 1 ${label}: missing --profile-build JSON line`);
        return;
      }
      if (profile.status !== 'completed') {
        failures.push(`Layer 1 ${label}: build-profile status=${profile.status}`);
      }
    };

    const measureColdCompile = (label, outDir, extraArgs) => {
      let lastStderr = '';
      const outPath = path.join(work, outDir);
      const m = measureInterleaved(
        () => {
          fs.rmSync(outPath, { recursive: true, force: true });
          const res = invokeCompiler(opts.bin, work, [...extraArgs, '--output', outDir], {
            noCache: false,
          });
          lastStderr = res.stderr;
          return { elapsedMs: res.wallMs, payload: null };
        },
        { profile: 'composite', rounds: opts.compileRounds, warmup: 0 },
      );
      checkProfileBuild(label, lastStderr);
      console.log(
        `Compile ${label.padEnd(7)} (AppWip): raw=${Math.round(m.rawMedianMs)} ms, probe=${m.probeMedianMs.toFixed(2)} ms, norm=${m.normMedianRatio.toFixed(3)}x (drift=${(m.maxProbeDrift * 100).toFixed(1)}%)`,
      );
      return m;
    };

    const rel = measureColdCompile('Release', 'output', ['--profile-build']);
    const dev = opts.skipDevRun
      ? null
      : measureColdCompile('--dev', 'output-dev', ['--dev', '--profile-build']);

    const codeSizeBytes = measureCodeSizeBytes(path.join(work, 'output'));
    console.log(`Emitted Release JS code size: ${codeSizeBytes.toLocaleString()} B`);

    const sentinels = checkCodegenSentinels(path.join(work, 'output'));
    for (const s of sentinels) {
      console.log(`  [${s.ok ? 'PASS' : 'FAIL'}] ${s.name}: ${s.detail}`);
      if (!s.ok) failures.push(`Layer 1 sentinel: ${s.name} (${s.detail})`);
    }

    const runtimeMeasure = measureInterleaved(
      () => runAndValidateAppWip(opts.polypurs, work, 'output'),
      { profile: 'cpu', rounds: opts.runtimeRounds, warmup: 0 },
    );
    const validatedCases = runtimeMeasure.payload.cases;
    const totalMs = runtimeMeasure.rawMedianMs;
    const fallbackRuntimeCapMs = Math.max(
      120,
      M4_PRO_148_BASELINE_MS * fallbackScale * opts.totalMultiplier,
    );

    console.log(
      `Runtime (${validatedCases}/${expectedCases} oracles PASS): raw=${totalMs.toFixed(2)} ms, probe=${runtimeMeasure.probeMedianMs.toFixed(2)} ms, norm=${runtimeMeasure.normMedianRatio.toFixed(4)}x (fallback cap ${fallbackRuntimeCapMs.toFixed(0)} ms)`,
    );
    if (validatedCases !== expectedCases) {
      failures.push(`Layer 1 runtime: expected ${expectedCases} cases, got ${validatedCases}`);
    }

    // Layer 1 deterministic code size evaluation (when calibrated baseline exists)
    const evaluations = {};
    const abEscalations = {};

    const baseCodeSize = baseline?.codeSizeBytes ?? null;
    evaluations.code_size = evaluateMetric({
      name: 'code_size',
      kind: 'code_size',
      currentValue: codeSizeBytes,
      baselineValue: baseCodeSize,
      thresholds: DEFAULT_THRESHOLDS,
    });
    if (evaluations.code_size.status === 'fail') failures.push(evaluations.code_size.reason);
    else if (evaluations.code_size.status === 'warn') warnings.push(evaluations.code_size.reason);

    // Layer 2 evaluation: calibrated normalized ratios if baseline carries them,
    // otherwise safe probe-scaled anti-explosion caps for legacy/bootstrap runs.
    const baseRelNorm = baseline?.compile?.release?.normMedianRatio ?? null;
    const baseDevNorm = baseline?.compile?.dev?.normMedianRatio ?? null;
    const baseRtNorm = baseline?.runtime?.normMedianRatio ?? null;

    const evalWithOptionalAb = ({
      key,
      kind,
      measured,
      baseNorm,
      baseRawMs,
      fallbackCapMs,
      makeAbFns,
      abPairs,
      abWarmupPairs,
    }) => {
      if (baseNorm != null && baseNorm > 0) {
        const rawDelta =
          baseRawMs != null
            ? measured.rawMedianMs - baseRawMs
            : (measured.normMedianRatio - baseNorm) * measured.probeMedianMs;
        let ev = evaluateMetric({
          name: key,
          kind,
          currentValue: measured.normMedianRatio,
          baselineValue: baseNorm,
          rawDelta,
          thresholds: DEFAULT_THRESHOLDS,
        });
        if (ev.needsAb && opts.abOnAlert && opts.baseCompiler) {
          console.log(`Pass-1 alert on ${key} (${ev.reason}); escalating to Pass-2 paired ABBA...`);
          const { baseFn, headFn } = makeAbFns();
          const ab = runPairedAB(baseFn, headFn, { pairs: abPairs, warmupPairs: abWarmupPairs });
          abEscalations[key] = ab;
          ev = evaluateMetric({
            name: key,
            kind,
            currentValue: measured.normMedianRatio,
            baselineValue: baseNorm,
            rawDelta,
            thresholds: DEFAULT_THRESHOLDS,
            abResult: ab,
          });
          console.log(`  Pass-2 ABBA (${key}): ${ev.status.toUpperCase()} (${ev.reason})`);
        }
        if (ev.status === 'fail') failures.push(`${key}: ${ev.reason}`);
        else if (ev.status === 'warn') warnings.push(`${key}: ${ev.reason}`);
        return ev;
      }

      if (!Number.isFinite(measured.rawMedianMs) || measured.rawMedianMs > fallbackCapMs) {
        const reason = `Legacy fallback ${kind} ceiling exceeded: ${measured.rawMedianMs.toFixed(2)} ms > ${fallbackCapMs.toFixed(0)} ms`;
        failures.push(`${key}: ${reason}`);
        return { name: key, kind, status: 'fail', ratio: 1.0, reason, needsAb: false };
      }
      return {
        name: key,
        kind,
        status: 'pass',
        ratio: 1.0,
        reason: `ok (fallback cap ${fallbackCapMs.toFixed(0)} ms)`,
        needsAb: false,
      };
    };

    evaluations.compile_release = evalWithOptionalAb({
      key: 'compile_release',
      kind: 'compile',
      measured: rel,
      baseNorm: baseRelNorm,
      baseRawMs: baseline?.compile?.release?.rawMedianMs ?? null,
      fallbackCapMs: opts.relCompileCapMs,
      abPairs: 3,
      abWarmupPairs: 0,
      makeAbFns: () => ({
        baseFn: () => {
          fs.rmSync(path.join(work, 'output-ab-base'), { recursive: true, force: true });
          return {
            elapsedMs: invokeCompiler(opts.baseCompiler, work, ['--output', 'output-ab-base'], {
              noCache: true,
            }).wallMs,
          };
        },
        headFn: () => {
          fs.rmSync(path.join(work, 'output-ab-head'), { recursive: true, force: true });
          return {
            elapsedMs: invokeCompiler(opts.bin, work, ['--output', 'output-ab-head'], {
              noCache: true,
            }).wallMs,
          };
        },
      }),
    });

    if (dev) {
      evaluations.compile_dev = evalWithOptionalAb({
        key: 'compile_dev',
        kind: 'compile',
        measured: dev,
        baseNorm: baseDevNorm,
        baseRawMs: baseline?.compile?.dev?.rawMedianMs ?? null,
        fallbackCapMs: opts.devCompileCapMs,
        abPairs: 3,
        abWarmupPairs: 0,
        makeAbFns: () => ({
          baseFn: () => {
            fs.rmSync(path.join(work, 'output-ab-dev-b'), { recursive: true, force: true });
            return {
              elapsedMs: invokeCompiler(
                opts.baseCompiler,
                work,
                ['--dev', '--output', 'output-ab-dev-b'],
                { noCache: true },
              ).wallMs,
            };
          },
          headFn: () => {
            fs.rmSync(path.join(work, 'output-ab-dev-h'), { recursive: true, force: true });
            return {
              elapsedMs: invokeCompiler(opts.bin, work, ['--dev', '--output', 'output-ab-dev-h'], {
                noCache: true,
              }).wallMs,
            };
          },
        }),
      });
    }

    evaluations.runtime = evalWithOptionalAb({
      key: 'runtime',
      kind: 'runtime',
      measured: runtimeMeasure,
      baseNorm: baseRtNorm,
      baseRawMs: baseline?.runtime?.rawMedianMs ?? null,
      fallbackCapMs: fallbackRuntimeCapMs,
      abPairs: DEFAULT_THRESHOLDS.ab_pairs,
      abWarmupPairs: 0,
      makeAbFns: () => {
        fs.rmSync(path.join(work, 'output-base'), { recursive: true, force: true });
        invokeCompiler(opts.baseCompiler, work, ['--output', 'output-base'], { noCache: true });
        return {
          baseFn: () => runAndValidateAppWip(opts.polypurs, work, 'output-base'),
          headFn: () => runAndValidateAppWip(opts.polypurs, work, 'output'),
        };
      },
    });

    // Incremental cache invariants (.mu-cache + .purjs-cache) run AFTER runtime oracle
    // validation and ABBA so output/ and sources stay untouched during runtime checks.
    const runIncrementalCompile = (label, extraArgs) => {
      const res = invokeCompiler(opts.bin, work, ['--profile-build', ...extraArgs], {
        noCache: false,
      });
      if (/rewrite limit/i.test(res.stderr)) {
        failures.push(`Layer 1 incremental (${label}): rewrite-limit warning emitted`);
      }
      const parsed = parseCompileOutput(res.stderr);
      if (!parsed.profile) {
        failures.push(`Layer 1 incremental (${label}): missing --profile-build JSON line`);
      }
      const sample = { wallMs: res.wallMs, ...parsed };
      const cacheInfo =
        sample.cacheHits != null
          ? `, cache=${sample.cacheHits}h/${sample.cacheMisses}m/${sample.cacheStores}s`
          : '';
      console.log(
        `Incremental ${label.padEnd(16)}: wall=${sample.wallMs.toFixed(1)} ms, backend=${sample.backendTotalMs ?? '?'} ms, mu=${sample.muCompiled ?? '?'}/${sample.muTotal ?? '?'}${cacheInfo}`,
      );
      return sample;
    };

    const warmNoop = runIncrementalCompile('warm_noop', ['--output', 'output']);
    const devWarmNoop = opts.skipDevRun
      ? null
      : runIncrementalCompile('dev_warm_noop', ['--dev', '--output', 'output-dev']);

    const appWipPath = path.join(work, 'src/AppWip.purs');
    const benchPath = locateBenchPurs(work);
    const origAppWip = fs.readFileSync(appWipPath, 'utf8');
    const origBench = fs.readFileSync(benchPath, 'utf8');
    let entryLiteral;
    let entryStructural;
    let sharedUtility;
    try {
      fs.writeFileSync(appWipPath, applyEntryLiteralEdit(origAppWip));
      entryLiteral = runIncrementalCompile('entry_literal', ['--output', 'output']);

      fs.writeFileSync(appWipPath, applyEntryStructuralEdit(origAppWip));
      entryStructural = runIncrementalCompile('entry_structural', ['--output', 'output']);

      fs.writeFileSync(benchPath, applySharedUtilityEdit(origBench));
      sharedUtility = runIncrementalCompile('shared_utility', ['--output', 'output']);
    } finally {
      fs.writeFileSync(appWipPath, origAppWip);
      fs.writeFileSync(benchPath, origBench);
    }

    const incrementalEval = evaluateIncrementalChecks({
      warmNoop,
      entryLiteral,
      entryStructural,
      sharedUtility,
      devWarmNoop,
      opts,
    });
    failures.push(...incrementalEval.failures);

    const stripPayload = (m) => {
      const { payload: _ignored, ...rest } = m;
      return rest;
    };

    const report = {
      ok: failures.length === 0,
      schema: 2,
      probe,
      fallbackScale: Number(fallbackScale.toFixed(4)),
      codeSizeBytes,
      compile: {
        release: stripPayload(rel),
        dev: dev ? stripPayload(dev) : null,
      },
      sentinels,
      runtime: {
        ...stripPayload(runtimeMeasure),
        cases: validatedCases,
        expectedCases,
        totalMs: Number(totalMs.toFixed(3)),
        fallbackCapMs: Number(fallbackRuntimeCapMs.toFixed(1)),
      },
      incremental: {
        ok: incrementalEval.ok,
        capsMs: {
          warmNoop: opts.maxWarmNoopMs,
          incSingle: opts.maxIncSingleMs,
          incShared: opts.maxIncSharedMs,
        },
        scenarios: {
          warmNoop: summarizeIncrementalSample(warmNoop),
          entryLiteral: summarizeIncrementalSample(entryLiteral),
          entryStructural: summarizeIncrementalSample(entryStructural),
          sharedUtility: summarizeIncrementalSample(sharedUtility),
          devWarmNoop: summarizeIncrementalSample(devWarmNoop),
        },
        checks: incrementalEval.checks,
        failures: incrementalEval.failures,
      },
      evaluations,
      abEscalations,
      warnings,
      failures,
    };

    if (opts.jsonOut) {
      fs.writeFileSync(opts.jsonOut, JSON.stringify(report, null, 2) + '\n');
    }
    writeSummaryMarkdown(opts.summaryFile, report);

    if (warnings.length > 0) {
      console.warn('\nBENCHMARK GUARD WARNINGS:');
      for (const w of warnings) console.warn(`  - ${w}`);
    }
    if (failures.length > 0) {
      console.error('\nBENCHMARK GUARD FAILED:');
      for (const f of failures) console.error(`  - ${f}`);
      process.exit(1);
    }
    console.log(
      '\nPASS: all Layer 1 invariants and Layer 2 universal-calibrated guardrails passed.',
    );
  } finally {
    fs.rmSync(work, { recursive: true, force: true });
  }
}

function isEntrypoint() {
  if (!process.argv[1]) return false;
  try {
    return fs.realpathSync(process.argv[1]) === fs.realpathSync(fileURLToPath(import.meta.url));
  } catch {
    return path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);
  }
}

if (isEntrypoint()) {
  main().catch((err) => {
    console.error(err?.stack || String(err));
    process.exit(1);
  });
}
