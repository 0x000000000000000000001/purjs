#!/usr/bin/env node
// End-to-end test for examples/task-list-api across Release modular, --bundle-only,
// and --dev modular modes: verifies CRUD, error codes, restart persistence, and SIGTERM.
import assert from 'node:assert/strict';
import { execFileSync, spawn } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const EXAMPLE_DIR = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(EXAMPLE_DIR, '../..');

function parseBinArg() {
  const idx = process.argv.indexOf('--bin');
  if (idx >= 0 && idx + 1 < process.argv.length) {
    return path.resolve(ROOT, process.argv[idx + 1]);
  }
  const nativeBin = path.join(ROOT, 'bin/purjs-native');
  return fs.existsSync(nativeBin) ? nativeBin : path.join(ROOT, 'bin/purjs.js');
}

function startServer(entryScript, dbPath) {
  return new Promise((resolve, reject) => {
    const proc = spawn(process.execPath, [entryScript], {
      env: { ...process.env, HOST: '127.0.0.1', PORT: '0', DB_PATH: dbPath },
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    let stdout = '';
    let stderr = '';
    let started = false;
    const timer = setTimeout(() => {
      proc.kill('SIGKILL');
      reject(new Error(`Server startup timeout:\nstdout=${stdout}\nstderr=${stderr}`));
    }, 10000);
    proc.stdout.on('data', (chunk) => {
      stdout += chunk.toString('utf8');
      const m = /LISTENING (http:\/\/[^\s]+)/.exec(stdout);
      if (m && !started) {
        started = true;
        clearTimeout(timer);
        resolve({ proc, baseUrl: m[1], getStdout: () => stdout });
      }
    });
    proc.stderr.on('data', (chunk) => {
      stderr += chunk.toString('utf8');
    });
    proc.on('exit', (code) => {
      if (!started) {
        clearTimeout(timer);
        reject(new Error(`Server exited early (${code}):\n${stderr}`));
      }
    });
  });
}

function stopServer(srv) {
  return new Promise((resolve, reject) => {
    const timer = setTimeout(() => {
      srv.proc.kill('SIGKILL');
      reject(new Error('Graceful SIGTERM shutdown timed out'));
    }, 5000);
    srv.proc.on('close', (code) => {
      clearTimeout(timer);
      try {
        assert.equal(code, 0);
        assert.match(srv.getStdout(), /STOPPED/);
        resolve();
      } catch (e) {
        reject(e);
      }
    });
    srv.proc.kill('SIGTERM');
  });
}

async function exerciseApi(entryScript, dbPath) {
  let srv = await startServer(entryScript, dbPath);
  try {
    const health = await fetch(`${srv.baseUrl}/health`);
    assert.equal(health.status, 200);
    assert.deepEqual(await health.json(), { status: 'ok' });

    const bad = await fetch(`${srv.baseUrl}/tasks`, {
      method: 'POST',
      body: JSON.stringify({ title: '   ' }),
    });
    assert.equal(bad.status, 400);

    const created = await fetch(`${srv.baseUrl}/tasks`, {
      method: 'POST',
      body: JSON.stringify({ title: 'Ship purjs 1.0' }),
    });
    assert.equal(created.status, 201);
    const task = await created.json();
    assert.deepEqual(task, { id: 1, title: 'Ship purjs 1.0', done: false });

    const done = await fetch(`${srv.baseUrl}/tasks/1/done`, { method: 'PATCH' });
    assert.equal(done.status, 200);
    assert.equal((await done.json()).done, true);

    const missing = await fetch(`${srv.baseUrl}/tasks/999/done`, { method: 'PATCH' });
    assert.equal(missing.status, 404);
  } finally {
    await stopServer(srv);
  }

  // Restart and verify persistence across process restarts.
  srv = await startServer(entryScript, dbPath);
  try {
    const list = await fetch(`${srv.baseUrl}/tasks`);
    assert.equal(list.status, 200);
    assert.deepEqual(await list.json(), {
      tasks: [{ id: 1, title: 'Ship purjs 1.0', done: true }],
    });

    const del = await fetch(`${srv.baseUrl}/tasks/1`, { method: 'DELETE' });
    assert.equal(del.status, 204);

    const listAfter = await fetch(`${srv.baseUrl}/tasks`);
    assert.deepEqual(await listAfter.json(), { tasks: [] });
  } finally {
    await stopServer(srv);
  }
}

async function main() {
  const bin = parseBinArg();
  const isJs = bin.endsWith('.js');
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-task-api-'));
  try {
    const modes = [
      {
        label: 'release-modular',
        flags: ['--main', 'Main', '--output', path.join(tmp, 'out-rel'), '-q'],
        entry: path.join(tmp, 'out-rel/Main/main.mjs'),
      },
      {
        label: 'release-bundle',
        flags: ['--main', 'Main', '--bundle-only', '--output', path.join(tmp, 'out-bun'), '-q'],
        entry: path.join(tmp, 'out-bun/Main/main.bundle.mjs'),
      },
      {
        label: 'dev-modular',
        flags: ['--main', 'Main', '--dev', '--output', path.join(tmp, 'out-dev'), '-q'],
        entry: path.join(tmp, 'out-dev/Main/main.mjs'),
      },
    ];
    for (const m of modes) {
      execFileSync(isJs ? process.execPath : bin, isJs ? [bin, ...m.flags] : m.flags, {
        cwd: EXAMPLE_DIR,
        encoding: 'utf8',
      });
      await exerciseApi(m.entry, path.join(tmp, `${m.label}.json`));
      console.log(`  [PASS] task-list-api (${m.label})`);
    }
    console.log(`task-list-api e2e passed with ${path.relative(ROOT, bin)}`);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
