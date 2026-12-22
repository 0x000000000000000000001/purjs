// Shared Spago fetch helper (with a lightweight `purs --version` shim so
// `spago fetch` works without a real `purs` compiler on PATH) and official
// Registry core package list for `tools/test/` runners. Zero `purjs-*` forks.
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';

export const REGISTRY_VERSION = '77.10.1';

export const PASSING_PACKAGES = [
  'arrays',
  'assert',
  'bifunctors',
  'console',
  'const',
  'contravariant',
  'effect',
  'either',
  'enums',
  'exceptions',
  'foldable-traversable',
  'foreign',
  'foreign-object',
  'functions',
  'integers',
  'lists',
  'maybe',
  'newtype',
  'numbers',
  'ordered-collections',
  'partial',
  'prelude',
  'profunctor',
  'record',
  'refs',
  'safe-coerce',
  'st',
  'strings',
  'tailrec',
  'tuples',
  'typelevel-prelude',
  'unfoldable',
  'unsafe-coerce',
];

export function resolveSpagoBin(rootDir) {
  const localBin = path.join(rootDir, 'node_modules/.bin/spago');
  return fs.existsSync(localBin) ? localBin : 'spago';
}

export function runSpagoFetch({ cwd, rootDir, timeout = 180000, pursVersion = '0.15.16' }) {
  const spagoBin = resolveSpagoBin(rootDir);
  const shimDir = path.join(cwd, '.purs-version-shim');
  fs.mkdirSync(shimDir, { recursive: true });
  fs.writeFileSync(path.join(shimDir, 'purs'), `#!/bin/sh\necho ${pursVersion}\n`, {
    mode: 0o755,
  });
  try {
    return spawnSync(spagoBin, ['fetch'], {
      cwd,
      encoding: 'utf8',
      maxBuffer: 64 * 1024 * 1024,
      timeout,
      env: { ...process.env, PATH: `${shimDir}${path.delimiter}${process.env.PATH || ''}` },
    });
  } finally {
    fs.rmSync(shimDir, { recursive: true, force: true });
  }
}
