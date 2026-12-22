#!/usr/bin/env node
// Byte-for-byte golden corpus for generated JavaScript & Source Maps.
//
//   npm run test:golden     compare emitted output against expected/
//   npm run golden:update   refresh expected/ after an intentional codegen change
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { cases } from './cases.mjs';

const here = path.dirname(fileURLToPath(import.meta.url));
const expectedRoot = path.join(here, 'expected');
const update = process.argv.includes('--update');

function walk(directory) {
  if (!fs.existsSync(directory)) return [];
  return fs
    .readdirSync(directory, { withFileTypes: true })
    .flatMap((entry) => {
      const full = path.join(directory, entry.name);
      return entry.isDirectory() ? walk(full) : [full];
    })
    .sort();
}

function describeDifference(expected, actual) {
  const expectedLines = expected.split('\n');
  const actualLines = actual.split('\n');
  const length = Math.max(expectedLines.length, actualLines.length);
  for (let index = 0; index < length; index += 1) {
    if (expectedLines[index] === actualLines[index]) continue;
    return [
      `  line ${index + 1}:`,
      `    expected: ${JSON.stringify(expectedLines[index] ?? '<missing>')}`,
      `    actual:   ${JSON.stringify(actualLines[index] ?? '<missing>')}`,
    ].join('\n');
  }
  return `  sizes differ: expected ${expected.length} bytes, actual ${actual.length} bytes`;
}

const failures = [];
const produced = new Set();
const updated = [];

for (const testCase of cases) {
  const files = await testCase.render();
  for (const [file, contents] of Object.entries(files)) {
    if (!file || path.isAbsolute(file) || file.split('/').includes('..')) {
      throw new Error(`${testCase.name}: unsafe golden path ${JSON.stringify(file)}`);
    }
    const relative = `${testCase.name}/${file}`;
    produced.add(relative);
    const target = path.join(expectedRoot, relative);
    if (update) {
      fs.mkdirSync(path.dirname(target), { recursive: true });
      fs.writeFileSync(target, contents);
      updated.push(relative);
      continue;
    }
    if (!fs.existsSync(target)) {
      failures.push(`${relative}: missing expected file (run npm run golden:update)`);
      continue;
    }
    const expected = fs.readFileSync(target, 'utf8');
    if (expected !== contents) {
      failures.push(`${relative}: output changed\n${describeDifference(expected, contents)}`);
    }
  }
}

for (const file of walk(expectedRoot)) {
  const relative = path.relative(expectedRoot, file).split(path.sep).join('/');
  if (produced.has(relative)) continue;
  if (update) {
    fs.rmSync(file);
    updated.push(`${relative} (removed)`);
  } else {
    failures.push(`${relative}: stale expected file (run npm run golden:update)`);
  }
}

if (update) {
  console.log(`${updated.length} golden files written.`);
  for (const file of updated) console.log(`  ${file}`);
  process.exit(0);
}

if (failures.length > 0) {
  for (const failure of failures) console.error(`FAIL ${failure}`);
  console.error(
    `${failures.length} golden failure(s). If intentional, run npm run golden:update and review the diff.`,
  );
  process.exitCode = 1;
} else {
  console.log(`Golden: ${produced.size} files across ${cases.length} cases match.`);
}
