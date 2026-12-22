#!/usr/bin/env node
// Release smoke verification for a compiled purjs binary (or JS host fallback):
// checks --version, --help, `install.sh --from-file`, `purjs init`, and all
// checked-in examples across modular and single-file bundle outputs.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../..', import.meta.url));
const pkg = JSON.parse(fs.readFileSync(path.join(root, 'package.json'), 'utf8'));

function parseArg(name, fallback) {
  const idx = process.argv.indexOf(name);
  return idx >= 0 && idx + 1 < process.argv.length ? process.argv[idx + 1] : fallback;
}

const binPath = path.resolve(root, parseArg('--bin', 'bin/purjs-native'));
assert.ok(fs.existsSync(binPath), `purjs executable not found: ${binPath}`);
const isJsBin = binPath.endsWith('.js');
const runBin = (bin, args, opts = {}) => {
  const cmd = bin.endsWith('.js') ? process.execPath : bin;
  const argv = bin.endsWith('.js') ? [bin, ...args] : args;
  return execFileSync(cmd, argv, { encoding: 'utf8', ...opts });
};

// 1. --version & --help
const versionOut = runBin(binPath, ['--version']).trim();
assert.equal(versionOut, `purjs ${pkg.version}`, `unexpected --version output: ${versionOut}`);
const helpOut = runBin(binPath, ['--help']);
assert.ok(helpOut.includes('purjs init'), 'help must document `purjs init`');
assert.ok(helpOut.includes('--source-maps'), 'help must document `--source-maps`');

const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-release-smoke-'));
try {
  // 2. install.sh --from-file
  const installDir = path.join(tmp, 'installed-bin');
  execFileSync('sh', [path.join(root, 'install.sh'), '--from-file', binPath, '--dir', installDir], {
    encoding: 'utf8',
  });
  const installedBin = path.join(installDir, 'purjs');
  assert.ok(fs.existsSync(installedBin), 'install.sh did not copy binary');
  const activeBin = isJsBin ? binPath : installedBin;
  if (!isJsBin) {
    assert.equal(
      execFileSync(installedBin, ['--version'], { encoding: 'utf8' }).trim(),
      `purjs ${pkg.version}`,
    );
  }

  // 3. purjs init + modular & bundle compile + Node execution
  const helloDir = path.join(tmp, 'hello');
  runBin(activeBin, ['init', helloDir]);
  runBin(activeBin, ['--main', 'Main', '--bundle', '-q'], { cwd: helloDir });
  const modOut = execFileSync(process.execPath, ['output/Main/main.mjs'], {
    cwd: helloDir,
    encoding: 'utf8',
  });
  const bundleOut = execFileSync(process.execPath, ['output/Main/main.bundle.mjs'], {
    cwd: helloDir,
    encoding: 'utf8',
  });
  assert.equal(modOut, 'Hello from purjs!\n');
  assert.equal(bundleOut, modOut);

  // 4. Checked-in examples: hello-world, hello-ffi, npm-ffi, browser-demo
  const expectedExamples = [
    ['examples/hello-world', 'Hello from purjs!\nfib(35) = 9227465\n'],
    ['examples/hello-ffi', 'default: purjs (v1)\nupdated: purjs-es2022 (v2)\nsum: 42\n'],
    ['examples/npm-ffi', 'sha256(purjs) = 560f618872cb8836\nhost = example.com\n'],
    ['examples/browser-demo', ''],
  ];
  for (const [relDir, expectedOut] of expectedExamples) {
    const outDir = path.join(tmp, relDir.replaceAll('/', '-'));
    runBin(activeBin, ['--main', 'Main', '--bundle', '--output', outDir, '-q'], {
      cwd: path.join(root, relDir),
    });
    for (const entry of ['Main/main.mjs', 'Main/main.bundle.mjs']) {
      const out = execFileSync(process.execPath, [path.join(outDir, entry)], {
        encoding: 'utf8',
      });
      assert.equal(out, expectedOut, `unexpected output for ${relDir} (${entry}): ${out}`);
    }
  }

  console.log(`Release smoke passed for ${binPath} (purjs ${pkg.version})`);
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}
