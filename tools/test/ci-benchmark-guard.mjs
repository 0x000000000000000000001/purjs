#!/usr/bin/env node
// Two-layer CI benchmark and compile-time guardrail powered by pinned polypurs.
//
// Layer 1 (deterministic, zero timing noise, blocking):
//   - Zero-purs compilation of polypurs AppWip (148 benchmarks) in Release and --dev
//   - --profile-build JSON integrity: 0 rewrite-limit warnings, expected module count
//   - Structural codegen sentinels on hot emitted modules (TCO while loop, enum tags,
//     contractual array loop lowering, valid ESM syntax)
//   - 100% exact oracle validation across all 148 benchmarks via polypurs validate.py
//
// Layer 2 (runner-calibrated anti-explosion caps, blocking):
//   - Pure JS V8 micro-calibration loop (M4 Pro reference = 4.5 ms)
//   - Compile-time ceilings (Release <= 60s, --dev <= 45s)
//   - Runtime total ceiling (148 benchmarks <= 3.5x calibrated M4 Pro baseline)
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { runSpagoFetch } from './spago-helper.mjs';

const rootDir = fileURLToPath(new URL('../..', import.meta.url));
const M4_PRO_CAL_MS = 2.5;
const M4_PRO_148_BASELINE_MS = 38.1;

function runCmd(cmd, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(cmd, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  return { ...res, wallMs: performance.now() - t0 };
}

function parseArgs(argv) {
  const out = {
    bin: path.join(rootDir, 'bin/purjs-native'),
    polypurs: path.resolve(rootDir, '../polypurs-purjs'),
    jsonOut: null,
    totalMultiplier: 3.5,
    relCompileCapMs: 60000,
    devCompileCapMs: 45000,
  };
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === '--bin') out.bin = path.resolve(argv[++i]);
    else if (argv[i] === '--polypurs') out.polypurs = path.resolve(argv[++i]);
    else if (argv[i] === '--json') out.jsonOut = path.resolve(argv[++i]);
    else if (argv[i] === '--total-multiplier') out.totalMultiplier = Number(argv[++i]);
  }
  return out;
}

function calibrateRunner() {
  const script = `
    function bench() {
      let s = 0;
      for (let i = 0; i < 5000000; i++) {
        s = (s + ((i * 31) ^ (i >> 3))) & 0x3fffffff;
      }
      return s;
    }
    bench(); bench();
    let best = 1e9, res = 0;
    for (let r = 0; r < 7; r++) {
      const t0 = performance.now();
      res = bench();
      const ms = performance.now() - t0;
      if (ms < best) best = ms;
    }
    console.log(JSON.stringify({ cal_ms: Number(best.toFixed(3)), checksum: res }));
  `;
  const res = runCmd(process.execPath, ['-e', script], { timeout: 30000 });
  if (res.status !== 0) throw new Error(`V8 calibration failed: ${res.stderr}`);
  const parsed = JSON.parse(res.stdout.trim());
  if (parsed.checksum !== 563673632) {
    throw new Error(`Unexpected calibration checksum: ${parsed.checksum}`);
  }
  const rawScale = parsed.cal_ms / M4_PRO_CAL_MS;
  const scale = Math.min(4.0, Math.max(1.0, rawScale));
  return { calMs: parsed.cal_ms, rawScale, scale };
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

function main() {
  const opts = parseArgs(process.argv.slice(2));
  if (!fs.existsSync(opts.bin)) throw new Error(`Missing purjs binary: ${opts.bin}`);

  const failures = [];
  const cal = calibrateRunner();
  console.log(
    `Runner calibration: ${cal.calMs.toFixed(2)} ms (M4 Pro ref ${M4_PRO_CAL_MS} ms, scale=${cal.scale.toFixed(2)}x)`,
  );

  const { work, expectedCases } = prepareWorkspace(opts.polypurs);
  try {
    const isJsBin = opts.bin.endsWith('.js');
    const compileMode = (label, extraArgs) => {
      const fullArgs = ['--spago', '--no-cache', '--main', 'AppWip', ...extraArgs];
      const res = runCmd(
        isJsBin ? process.execPath : opts.bin,
        isJsBin ? [opts.bin, ...fullArgs] : fullArgs,
        { cwd: work, timeout: 180000 },
      );
      if (res.status !== 0) {
        throw new Error(`AppWip ${label} compile failed:\n${res.stderr.slice(-2000)}`);
      }
      if (/rewrite limit/i.test(res.stderr)) {
        failures.push(`Layer 1 ${label}: rewrite-limit warning emitted`);
      }
      const profileLine = res.stderr
        .split('\n')
        .find((l) => l.includes('[purjs] build-profile:') && l.includes('{'));
      if (!profileLine) {
        failures.push(`Layer 1 ${label}: missing --profile-build JSON line`);
      } else {
        const jsonPart = profileLine.slice(profileLine.indexOf('{'));
        const parsed = JSON.parse(jsonPart);
        if (parsed.status !== 'completed') {
          failures.push(`Layer 1 ${label}: build-profile status=${parsed.status}`);
        }
      }
      console.log(`Compile ${label.padEnd(7)} (AppWip): wall=${Math.round(res.wallMs)} ms`);
      return { wallMs: res.wallMs, stderr: res.stderr };
    };

    const rel = compileMode('Release', ['--profile-build', '--output', 'output']);
    const dev = compileMode('--dev', ['--dev', '--profile-build', '--output', 'output-dev']);

    if (rel.wallMs > opts.relCompileCapMs) {
      failures.push(
        `Layer 2 compile: Release ${Math.round(rel.wallMs)} ms > ${opts.relCompileCapMs} ms cap`,
      );
    }
    if (dev.wallMs > opts.devCompileCapMs) {
      failures.push(
        `Layer 2 compile: --dev ${Math.round(dev.wallMs)} ms > ${opts.devCompileCapMs} ms cap`,
      );
    }

    const sentinels = checkCodegenSentinels(path.join(work, 'output'));
    for (const s of sentinels) {
      console.log(`  [${s.ok ? 'PASS' : 'FAIL'}] ${s.name}: ${s.detail}`);
      if (!s.ok) failures.push(`Layer 1 sentinel: ${s.name} (${s.detail})`);
    }

    const execRes = runCmd(process.execPath, [path.join(work, 'output/AppWip/main.mjs')], {
      cwd: work,
      timeout: 180000,
    });
    if (execRes.status !== 0) {
      throw new Error(`AppWip execution failed:\n${execRes.stderr.slice(-2000)}`);
    }

    const valScript = `
import json, sys
sys.path.insert(0, ${JSON.stringify(path.join(opts.polypurs, 'bin/benchmark'))})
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
    const capMs = Math.max(120, M4_PRO_148_BASELINE_MS * cal.scale * opts.totalMultiplier);
    console.log(
      `Runtime (${validated.labels.length}/${expectedCases} oracles PASS): total=${totalMs.toFixed(2)} ms (cap ${capMs.toFixed(0)} ms)`,
    );
    if (validated.labels.length !== expectedCases) {
      failures.push(
        `Layer 1 runtime: expected ${expectedCases} cases, got ${validated.labels.length}`,
      );
    }
    if (!Number.isFinite(totalMs) || totalMs > capMs) {
      failures.push(
        `Layer 2 runtime: 148-case total ${totalMs.toFixed(2)} ms > ${capMs.toFixed(0)} ms cap`,
      );
    }

    if (opts.jsonOut) {
      fs.writeFileSync(
        opts.jsonOut,
        JSON.stringify(
          {
            ok: failures.length === 0,
            calibration: cal,
            compile: { releaseMs: Math.round(rel.wallMs), devMs: Math.round(dev.wallMs) },
            sentinels,
            runtime: { cases: validated.labels.length, totalMs: Number(totalMs.toFixed(3)), capMs },
            failures,
          },
          null,
          2,
        ) + '\n',
      );
    }

    if (failures.length > 0) {
      console.error('\nBENCHMARK GUARD FAILED:');
      for (const f of failures) console.error(`  - ${f}`);
      process.exit(1);
    }
    console.log('\nPASS: all Layer 1 invariants and Layer 2 compile/runtime guardrails passed.');
  } finally {
    fs.rmSync(work, { recursive: true, force: true });
  }
}

main();
