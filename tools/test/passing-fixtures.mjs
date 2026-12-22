// Fixture skip lists, selection/sharding, Registry workspace setup, and process
// helpers for `tools/test/run-passing.mjs`. Zero `purjs-*` library forks.
import { spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { PASSING_PACKAGES, REGISTRY_VERSION, runSpagoFetch } from './spago-helper.mjs';

// Fixtures relying on upstream purs-only syntax/typechecker/deriving edge cases
// not yet supported by the embedded `mu` frontend.
export const EXCLUDED_MU_FRONTEND = new Map([
  ['DerivingClause.purs', 'upstream purs deriving syntax'],
  ['DerivingContravariant.purs', 'upstream purs deriving syntax'],
  ['DerivingFunctorFromBi.purs', 'upstream purs deriving syntax'],
  ['DerivingFunctorFromPro.purs', 'upstream purs deriving syntax'],
  ['DerivingProfunctor.purs', 'upstream purs deriving syntax'],
  ['DerivingBifunctor.purs', 'mu: derive Bifunctor unsupported'],
  ['DerivingFoldable.purs', 'mu: derived Foldable record field order'],
  ['DerivingFunctor.purs', 'mu: derived Functor edge case'],
  ['DerivingFunctorFromContra.purs', 'mu: derived Functor contravariant edge case'],
  ['DerivingFunctorPrefersSimplerClasses.purs', 'mu: derive Bifunctor unsupported'],
  ['2197-1.purs', 'mu: qualified Prim synonym unification'],
  ['2626.purs', 'mu: typechecker edge case'],
  ['2803.purs', 'mu: typechecker edge case'],
  ['2941.purs', 'mu: skolem scoping edge case'],
  ['3238.purs', 'mu: fundep solving edge case'],
  ['3510.purs', 'mu: derive Eq on imported/local alias'],
  ['3595.purs', 'mu: qualified Unit unification'],
  ['4483.purs', 'mu: instance member check edge case'],
  ['4500.purs', 'mu: row Show solving edge case'],
  ['Ado.purs', 'mu: Ado Applicative constraint'],
  ['AppendInReverse.purs', 'mu: Symbol.Append reverse fundep'],
  ['BigFunction.purs', 'mu: 140-clause pattern-guard desugaring complexity'],
  ['BlockStringEdgeCases.purs', 'mu: triple-quote edge case'],
  ['Coercible.purs', 'mu: Coercible solving'],
  ['ConstraintInference.purs', 'mu: constraint inference'],
  ['ContextSimplification.purs', 'mu: context simplification'],
  ['DctorOperatorAlias.purs', 'mu: data constructor operator alias'],
  ['Do.purs', 'mu: partial case check inside do'],
  ['EntailsKindedType.purs', 'mu: kinded constraint entailment'],
  ['ExtendedInfixOperators.purs', 'mu: extended infix operator syntax'],
  ['FinalTagless.purs', 'mu: final tagless class lookup'],
  ['Generalization1.purs', 'mu: let generalization'],
  ['GenericsRep.purs', 'mu: GenericsRep edge case'],
  ['Let.purs', 'mu: partial case check in let'],
  ['MonadState.purs', 'mu: MonadState instance solving'],
  ['NestedRecordUpdate.purs', 'mu: nested record update'],
  ['NestedRecordUpdateWildcards.purs', 'mu: nested record update wildcards'],
  ['NewtypeClass.purs', 'mu: Newtype class deriving'],
  ['NumberLiterals.purs', 'mu: numeric literal syntax'],
  ['OptionalQualified.purs', 'mu: optional qualified do'],
  ['ParseTypeInt.purs', 'mu: type-level Int parsing'],
  ['PolykindBindingGroup2.purs', 'mu: polykind binding group'],
  ['PolykindInstanceDispatch.purs', 'mu: polykind instance dispatch'],
  ['QualifiedAdo.purs', 'mu: qualified ado'],
  ['RowPolyInstanceContext.purs', 'mu: row-polymorphic instance context'],
  ['RowsInInstanceContext.purs', 'mu: rows in instance context'],
  ['ScopedTypeVariables.purs', 'mu: scoped type variable skolem'],
  ['ShadowedTCOLet.purs', 'mu: partial case check in shadowed TCO let'],
  ['SolvingCompareInt.purs', 'mu: Prim.Int.Compare solving'],
  ['SolvingReflectable.purs', 'mu: Data.Reflectable Prim.Int'],
  ['TopLevelCase.purs', 'mu: partial case check in top-level case'],
  ['TransitiveImport.purs', 'mu: transitive instance import'],
  ['TransitiveImportUnnamedInstance.purs', 'mu: transitive unnamed instance import'],
  ['TypeOperators.purs', 'mu: type operator unification'],
  ['TypeSynonymInData.purs', 'mu: partial case check with type synonym'],
  ['TypeWildcards.purs', 'mu: type wildcard solving'],
  ['UnifyInTypeInstanceLookup.purs', 'mu: instance lookup unification'],
  ['Where.purs', 'mu: partial case check in where'],
  ['WildcardType.purs', 'mu: wildcard type unification'],
]);

// Upstream fixtures that assert purs-specific behavior superseded by purjs/PBO:
// - 4179.purs asserts exact purs "(module M, line N)" strings in ReferenceError
//   (purjs throws the same ReferenceError without purs line numbers).
// - TCOMutRec.purs asserts that ntco2..ntco4 stack-overflow, whereas PBO+purjs
//   successfully TCO-optimizes them (the fixture's own comment notes assertions
//   should change once optimized).
export const EXCLUDED_PURJS_SUPERSEDED = new Map([
  ['4179.purs', 'asserts exact purs "(module M, line N)" suffix in lazy ReferenceError'],
  ['TCOMutRec.purs', 'asserts ntco* stack overflow; PBO+purjs TCO-optimizes them'],
]);

export const EXCLUDED = new Map([...EXCLUDED_PURJS_SUPERSEDED, ...EXCLUDED_MU_FRONTEND]);

export const selectFixtures = (opts, passingDir) => {
  let files;
  if (opts.fixtures.length > 0) {
    files = opts.fixtures.map((arg) => {
      const candidates = [
        path.resolve(arg),
        path.join(passingDir, arg),
        path.join(passingDir, `${arg}.purs`),
      ];
      const found = candidates.find((c) => fs.existsSync(c) && c.endsWith('.purs'));
      if (!found) throw new Error(`Fixture not found: ${arg}`);
      return found;
    });
  } else {
    files = fs
      .readdirSync(passingDir)
      .filter((name) => name.endsWith('.purs'))
      .sort()
      .map((name) => path.join(passingDir, name));
  }
  if (opts.filter) {
    files = files.filter((f) => path.basename(f).includes(opts.filter));
  }
  if (opts.shard) {
    files = files.filter((_, idx) => idx % opts.shard.total === opts.shard.index - 1);
  }
  return files;
};

export const partitionFixtures = (selected) => {
  const active = [];
  const skipped = [];
  for (const file of selected) {
    const name = path.basename(file);
    if (EXCLUDED.has(name)) skipped.push({ name, reason: EXCLUDED.get(name) });
    else active.push(file);
  }
  return { active, skipped };
};

export const setupPassingWorkspace = (baseDir, { rootDir, cacheDir }) => {
  const spagoYaml = [
    'package:',
    '  name: purjs-passing-runner',
    '  dependencies:',
    ...PASSING_PACKAGES.map((p) => `    - ${p}`),
    'workspace:',
    '  packageSet:',
    `    registry: ${REGISTRY_VERSION}`,
    '',
  ].join('\n');
  fs.writeFileSync(path.join(baseDir, 'spago.yaml'), spagoYaml);

  // Reuse cached runner .spago / spago.lock if present to avoid re-fetching.
  fs.mkdirSync(cacheDir, { recursive: true });
  const cachedSpago = path.join(cacheDir, '.spago');
  const cachedLock = path.join(cacheDir, 'spago.lock');
  const cachedYaml = path.join(cacheDir, 'spago.yaml');
  if (
    fs.existsSync(cachedSpago) &&
    fs.existsSync(cachedLock) &&
    fs.existsSync(cachedYaml) &&
    fs.readFileSync(cachedYaml, 'utf8') === spagoYaml
  ) {
    fs.symlinkSync(cachedSpago, path.join(baseDir, '.spago'));
    fs.copyFileSync(cachedLock, path.join(baseDir, 'spago.lock'));
    return;
  }

  // Fetch directly in cacheDir so subsequent runs are instant.
  fs.writeFileSync(cachedYaml, spagoYaml);
  const fetched = runSpagoFetch({ cwd: cacheDir, rootDir, timeout: 180000 });
  if (fetched.status !== 0) {
    throw new Error(
      `spago fetch failed in passing workspace:\n${fetched.stderr || fetched.stdout}`,
    );
  }
  fs.symlinkSync(cachedSpago, path.join(baseDir, '.spago'));
  fs.copyFileSync(cachedLock, path.join(baseDir, 'spago.lock'));
};

export const warmMuCache = (baseDir, opts) => {
  fs.mkdirSync(path.join(baseDir, 'src'), { recursive: true });
  fs.writeFileSync(
    path.join(baseDir, 'src/Main.purs'),
    'module Main where\nimport Prelude\nimport Effect (Effect)\nmain :: Effect Unit\nmain = pure unit\n',
  );
  const res = spawnSync(opts.bin, ['--spago', '--output', 'output', '-q'], {
    cwd: baseDir,
    encoding: 'utf8',
    timeout: 120000,
  });
  if (res.status !== 0) {
    throw new Error(`Failed to pre-warm .mu-cache:\n${res.stdout}\n${res.stderr}`);
  }
  fs.rmSync(path.join(baseDir, 'output/Main'), { recursive: true, force: true });
};

export const spawnAsync = (cmd, args, { cwd, timeout }) =>
  new Promise((resolve) => {
    const child = spawn(cmd, args, { cwd, stdio: ['ignore', 'pipe', 'pipe'] });
    let stdout = '';
    let stderr = '';
    let timedOut = false;
    child.stdout.setEncoding('utf8');
    child.stderr.setEncoding('utf8');
    child.stdout.on('data', (d) => {
      stdout += d;
    });
    child.stderr.on('data', (d) => {
      stderr += d;
    });
    const timer = setTimeout(() => {
      timedOut = true;
      child.kill('SIGKILL');
    }, timeout);
    child.on('error', (error) => {
      clearTimeout(timer);
      resolve({ status: -1, stdout, stderr, error });
    });
    child.on('close', (status) => {
      clearTimeout(timer);
      resolve({
        status,
        stdout,
        stderr,
        error: timedOut ? new Error(`Timed out after ${timeout} ms`) : undefined,
      });
    });
  });
