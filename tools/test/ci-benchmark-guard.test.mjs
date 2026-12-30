import assert from 'node:assert/strict';
import test from 'node:test';
import {
  DEFAULT_INCREMENTAL_CAPS,
  evaluateIncrementalChecks,
  parseCompileOutput,
} from './ci-benchmark-guard.mjs';

function makePassingInputs({ muTotal = 254, cacheTotal = 254, withProfile = true } = {}) {
  return {
    warmNoop: {
      wallMs: 220,
      backendTotalMs: 180,
      muCompiled: 0,
      muCached: muTotal,
      muTotal,
      cacheHits: cacheTotal,
      cacheMisses: 0,
      cacheStores: 0,
      profile: withProfile
        ? {
            version: 1,
            status: 'completed',
            modules: [
              { name: 'Prelude', source: 'cache', phases: {} },
              { name: 'Bench', source: 'cache', phases: {} },
              { name: 'AppWip', source: 'cache', phases: {} },
            ],
          }
        : null,
    },
    entryLiteral: {
      wallMs: 310,
      backendTotalMs: 260,
      muCompiled: 1,
      muCached: muTotal - 1,
      muTotal,
      cacheHits: cacheTotal - 1,
      cacheMisses: 1,
      cacheStores: 1,
      profile: withProfile ? { version: 1, status: 'completed', modules: [] } : null,
    },
    entryStructural: {
      wallMs: 340,
      backendTotalMs: 290,
      muCompiled: 1,
      muCached: muTotal - 1,
      muTotal,
      cacheHits: cacheTotal - 1,
      cacheMisses: 1,
      cacheStores: 1,
      profile: withProfile ? { version: 1, status: 'completed', modules: [] } : null,
    },
    sharedUtility: {
      wallMs: 490,
      backendTotalMs: 420,
      muCompiled: 1,
      muCached: muTotal - 1,
      muTotal,
      cacheHits: cacheTotal - 2,
      cacheMisses: 2,
      cacheStores: 2,
      profile: withProfile ? { version: 1, status: 'completed', modules: [] } : null,
    },
    devWarmNoop: {
      wallMs: 85,
      backendTotalMs: 62,
      muCompiled: 0,
      muCached: muTotal,
      muTotal,
      cacheHits: null,
      cacheMisses: null,
      cacheStores: null,
      profile: withProfile ? { version: 1, status: 'completed', modules: [] } : null,
    },
  };
}

test('parseCompileOutput extracts mu, cache, backend total, and build-profile JSON', () => {
  const stderr = [
    '[purjs] mu: 1 compiled, 253 cached (254 total) [in-memory]',
    '[purjs] mu frontend: 42 ms',
    '[purjs] purlog demand: live=1920/2400 dead=480 ext=900 wholeMods=12',
    '[purjs] cache: 230 hits, 2 misses, 2 stores',
    '[purjs] optimize + emit: 35 ms',
    '[purjs] build-profile: {"version":1,"status":"completed","totalMs":77.5,"modules":[{"name":"Bench","source":"optimized"},{"name":"Test.TCO","source":"cache"}]}',
    '[purjs] backend total: 91 ms',
  ].join('\n');

  const parsed = parseCompileOutput(stderr);
  assert.equal(parsed.muCompiled, 1);
  assert.equal(parsed.muCached, 253);
  assert.equal(parsed.muTotal, 254);
  assert.equal(parsed.cacheHits, 230);
  assert.equal(parsed.cacheMisses, 2);
  assert.equal(parsed.cacheStores, 2);
  assert.equal(parsed.backendTotalMs, 91);
  assert.deepEqual(parsed.profile, {
    version: 1,
    status: 'completed',
    totalMs: 77.5,
    modules: [
      { name: 'Bench', source: 'optimized' },
      { name: 'Test.TCO', source: 'cache' },
    ],
  });
});

test('parseCompileOutput handles --dev stderr without [purjs] cache and invalid JSON gracefully', () => {
  const devStderr = [
    '[purjs] mu: 0 compiled, 254 cached (254 total) [dev-direct]',
    '[purjs] build-profile: {not-valid-json}',
    '[purjs] backend total: 14 ms',
  ].join('\n');

  const parsed = parseCompileOutput(devStderr);
  assert.equal(parsed.muCompiled, 0);
  assert.equal(parsed.muCached, 254);
  assert.equal(parsed.muTotal, 254);
  assert.equal(parsed.cacheHits, null);
  assert.equal(parsed.cacheMisses, null);
  assert.equal(parsed.cacheStores, null);
  assert.equal(parsed.backendTotalMs, 14);
  assert.equal(parsed.profile, null);

  const empty = parseCompileOutput('');
  assert.equal(empty.muCompiled, null);
  assert.equal(empty.cacheMisses, null);
  assert.equal(empty.backendTotalMs, null);
  assert.equal(empty.profile, null);
});

test('evaluateIncrementalChecks passes on clean Release + --dev incremental runs', () => {
  const res = evaluateIncrementalChecks(makePassingInputs());
  assert.equal(res.ok, true, res.failures.join('\n'));
  assert.deepEqual(res.failures, []);
  assert.equal(res.checks.warm_noop.status, 'pass');
  assert.equal(res.checks.entry_literal.status, 'pass');
  assert.equal(res.checks.entry_structural.status, 'pass');
  assert.equal(res.checks.shared_utility.status, 'pass');
  assert.equal(res.checks.dev_warm_noop.status, 'pass');
});

test('evaluateIncrementalChecks passes when Purlog.Demand prunes dead modules (cacheTotal < muTotal)', () => {
  const res = evaluateIncrementalChecks(makePassingInputs({ muTotal: 254, cacheTotal: 228 }));
  assert.equal(res.ok, true, res.failures.join('\n'));
  assert.deepEqual(res.failures, []);
});

test('evaluateIncrementalChecks respects opts.skipDevRun', () => {
  const inputs = makePassingInputs();
  inputs.devWarmNoop = null;
  const res = evaluateIncrementalChecks({ ...inputs, opts: { skipDevRun: true } });
  assert.equal(res.ok, true, res.failures.join('\n'));
  assert.equal(res.checks.dev_warm_noop.status, 'skipped');
});

test('evaluateIncrementalChecks detects warmNoop regressions (mu compile, cache misses/stores, optimized module)', () => {
  const inputs = makePassingInputs();
  inputs.warmNoop.muCompiled = 1;
  inputs.warmNoop.muCached = 253;
  inputs.warmNoop.cacheMisses = 1;
  inputs.warmNoop.cacheStores = 1;
  inputs.warmNoop.profile.modules.push({ name: 'AppWip', source: 'optimized', phases: {} });

  const res = evaluateIncrementalChecks(inputs);
  assert.equal(res.ok, false);
  assert.equal(res.checks.warm_noop.status, 'fail');
  assert.match(res.failures.join('\n'), /expected muCompiled=0/);
  assert.match(res.failures.join('\n'), /expected cacheMisses=0/);
  assert.match(res.failures.join('\n'), /expected cacheStores=0/);
  assert.match(res.failures.join('\n'), /expected 0 optimized modules/);
});

test('evaluateIncrementalChecks detects entryLiteral and entryStructural false invalidations', () => {
  const inputs = makePassingInputs();
  inputs.entryLiteral.cacheMisses = 4;
  inputs.entryLiteral.cacheHits = 250;
  inputs.entryStructural.muCompiled = 2;
  inputs.entryStructural.cacheHits = 252;

  const res = evaluateIncrementalChecks(inputs);
  assert.equal(res.ok, false);
  assert.equal(res.checks.entry_literal.status, 'fail');
  assert.equal(res.checks.entry_structural.status, 'fail');
  assert.match(res.failures.join('\n'), /entry_literal.*expected cacheMisses=1/);
  assert.match(res.failures.join('\n'), /entry_literal.*expected cacheHits=253/);
  assert.match(res.failures.join('\n'), /entry_structural.*expected muCompiled=1/);
});

test('evaluateIncrementalChecks detects sharedUtility early-cutoff regression and missing metrics', () => {
  const inputs = makePassingInputs();
  inputs.sharedUtility.muCompiled = 155;
  inputs.sharedUtility.cacheMisses = 155;

  const res = evaluateIncrementalChecks(inputs);
  assert.equal(res.ok, false);
  assert.equal(res.checks.shared_utility.status, 'fail');
  assert.match(res.failures.join('\n'), /shared_utility.*expected muCompiled=1/);
  assert.match(res.failures.join('\n'), /shared_utility.*expected 1 <= cacheMisses <= 3/);

  // Null cacheMisses must never pass <= 3 via JS numeric coercion.
  const missingInputs = makePassingInputs();
  missingInputs.sharedUtility.cacheMisses = null;
  const resMissing = evaluateIncrementalChecks(missingInputs);
  assert.equal(resMissing.ok, false);
  assert.equal(resMissing.checks.shared_utility.status, 'fail');
});

test('evaluateIncrementalChecks detects devWarmNoop recompile and Layer 2 wall-clock cap breaches', () => {
  const inputs = makePassingInputs();
  inputs.devWarmNoop.muCompiled = 2;
  inputs.warmNoop.wallMs = DEFAULT_INCREMENTAL_CAPS.maxWarmNoopMs + 1;
  inputs.entryLiteral.wallMs = DEFAULT_INCREMENTAL_CAPS.maxIncSingleMs + 1;
  inputs.sharedUtility.wallMs = DEFAULT_INCREMENTAL_CAPS.maxIncSharedMs + 1;

  const res = evaluateIncrementalChecks(inputs);
  assert.equal(res.ok, false);
  assert.equal(res.checks.dev_warm_noop.status, 'fail');
  assert.match(res.failures.join('\n'), /dev_warm_noop.*expected muCompiled=0/);
  assert.match(res.failures.join('\n'), /warm_noop.*wall-clock ceiling exceeded/);
  assert.match(res.failures.join('\n'), /entry_literal.*wall-clock ceiling exceeded/);
  assert.match(res.failures.join('\n'), /shared_utility.*wall-clock ceiling exceeded/);
});

test('evaluateIncrementalChecks handles custom caps, failed profile status, and parsed stderr end-to-end', () => {
  const fromStderr = (stderr, wallMs) => ({ wallMs, ...parseCompileOutput(stderr) });
  const okProfile =
    '{"version":1,"status":"completed","modules":[{"name":"AppWip","source":"cache"}]}';

  const res = evaluateIncrementalChecks({
    warmNoop: fromStderr(
      [
        '[purjs] mu: 0 compiled, 254 cached (254 total) [in-memory]',
        '[purjs] cache: 230 hits, 0 misses, 0 stores',
        `[purjs] build-profile: ${okProfile}`,
        '[purjs] backend total: 120 ms',
      ].join('\n'),
      150,
    ),
    entryLiteral: fromStderr(
      [
        '[purjs] mu: 1 compiled, 253 cached (254 total) [in-memory]',
        '[purjs] cache: 229 hits, 1 misses, 1 stores',
        `[purjs] build-profile: ${okProfile}`,
        '[purjs] backend total: 220 ms',
      ].join('\n'),
      260,
    ),
    entryStructural: fromStderr(
      [
        '[purjs] mu: 1 compiled, 253 cached (254 total) [in-memory]',
        '[purjs] cache: 229 hits, 1 misses, 1 stores',
        `[purjs] build-profile: ${okProfile}`,
        '[purjs] backend total: 240 ms',
      ].join('\n'),
      280,
    ),
    sharedUtility: fromStderr(
      [
        '[purjs] mu: 1 compiled, 253 cached (254 total) [in-memory]',
        '[purjs] cache: 228 hits, 2 misses, 2 stores',
        `[purjs] build-profile: ${okProfile}`,
        '[purjs] backend total: 350 ms',
      ].join('\n'),
      410,
    ),
    devWarmNoop: fromStderr(
      [
        '[purjs] mu: 0 compiled, 254 cached (254 total) [dev-direct]',
        `[purjs] build-profile: ${okProfile}`,
        '[purjs] backend total: 40 ms',
      ].join('\n'),
      55,
    ),
    opts: { maxWarmNoopMs: 200, maxIncSingleMs: 300, maxIncSharedMs: 500 },
  });
  assert.equal(res.ok, true, res.failures.join('\n'));

  const badInputs = makePassingInputs();
  badInputs.entryStructural.profile.status = 'failed';
  badInputs.sharedUtility = null;
  const badRes = evaluateIncrementalChecks(badInputs);
  assert.equal(badRes.ok, false);
  assert.match(badRes.failures.join('\n'), /entry_structural.*build-profile status=failed/);
  assert.match(badRes.failures.join('\n'), /shared_utility.*missing compile sample/);
});
