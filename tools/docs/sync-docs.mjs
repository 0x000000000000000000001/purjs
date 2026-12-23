#!/usr/bin/env node
// Synchronize (or --check) the package.json version across compiler source,
// Nix flake, installer, README, and governance docs.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const rootDir = fileURLToPath(new URL('../..', import.meta.url));
const checkOnly = process.argv.includes('--check');

const pkg = JSON.parse(fs.readFileSync(path.join(rootDir, 'package.json'), 'utf8'));
const ver = pkg.version;
if (!/^\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?$/.test(ver)) {
  throw new Error(`Invalid SemVer in package.json: ${ver}`);
}

const VER_RE = '\\d+\\.\\d+\\.\\d+(?:-[0-9A-Za-z.-]+)?';

const IDENTITY_BLOCK = [
  '<!-- purjs:identity:start -->',
  '| Item | Source of truth |',
  '| --- | --- |',
  '| Package | `@keywinf/purjs` (CLI `purjs`) |',
  `| Documentation target | \`${ver}\`, the version in this checkout |`,
  '| Published release | [Latest GitHub release](https://github.com/0x000000000000000000001/purjs/releases/latest) |',
  '| npm registry | [Current npm versions](https://www.npmjs.com/package/@keywinf/purjs?activeTab=versions) |',
  '| Source version | [`package.json`](../package.json) |',
  '| Versioning | [Semantic Versioning 2.0.0](https://semver.org/) |',
  `| Version tag | \`v${ver}\` (annotated tag, SHA-256 checksums, GitHub build provenance) |`,
  '<!-- purjs:identity:end -->',
].join('\n');

function replaceRequired(text, pattern, replacement, file, label) {
  const probe = new RegExp(pattern.source, pattern.flags.replace('g', ''));
  if (!probe.test(text)) {
    throw new Error(`sync-docs: expected pattern (${label}) did not match in ${file}`);
  }
  return text.replace(pattern, replacement);
}

const rules = [
  {
    file: 'src/Main/Options.purs',
    update: (s, file) =>
      replaceRequired(
        s,
        new RegExp(`(purjsVersion = ")${VER_RE}(")`),
        `$1${ver}$2`,
        file,
        'purjsVersion',
      ),
  },
  {
    file: 'src/Main/Generate.purs',
    update: (s, file) =>
      replaceRequired(
        s,
        new RegExp(`(purjsVersion: ")${VER_RE}(")`),
        `$1${ver}$2`,
        file,
        'Generate cache purjsVersion',
      ),
  },
  {
    file: 'flake.nix',
    update: (s, file) => {
      let out = replaceRequired(
        s,
        new RegExp(`(version = ")${VER_RE}(";)`),
        `$1${ver}$2`,
        file,
        'flake package version',
      );
      out = replaceRequired(
        out,
        new RegExp(`(grep -q 'purjs )${VER_RE}(' version\\.log)`),
        `$1${ver}$2`,
        file,
        'flake version check',
      );
      return out;
    },
  },
  {
    file: 'README.md',
    update: (s, file) => {
      const steps = [
        [
          new RegExp(`(Pin a specific version \\(\`)${VER_RE}(\`)`, 'g'),
          `$1${ver}$2`,
          'pin version',
        ],
        [new RegExp(`(PURJS_VERSION=)${VER_RE}`, 'g'), `$1${ver}`, 'PURJS_VERSION'],
        [new RegExp(`(@keywinf/purjs@)${VER_RE}`, 'g'), `$1${ver}`, 'npm @keywinf/purjs@ver'],
        [
          new RegExp(`(github:0x000000000000000000001/purjs/v)${VER_RE}`, 'g'),
          `$1${ver}`,
          'nix flake tag',
        ],
        [new RegExp(`(git checkout v)${VER_RE}`, 'g'), `$1${ver}`, 'git checkout tag'],
        [new RegExp(`(purjs-)${VER_RE}(-<target>)`, 'g'), `$1${ver}$2`, 'release asset name'],
        [
          new RegExp(
            `(\\[release \`v)${VER_RE}(\`\\]\\(https://github\\.com/0x000000000000000000001/purjs/releases/tag/v)${VER_RE}(\\))`,
            'g',
          ),
          `$1${ver}$2${ver}$3`,
          'release tag link',
        ],
      ];
      let out = s;
      for (const [pattern, replacement, label] of steps) {
        out = replaceRequired(out, pattern, replacement, file, label);
      }
      return out;
    },
  },
  {
    file: 'docs/quality.md',
    update: (s, file) => {
      let out = replaceRequired(
        s,
        new RegExp(`(# Quality record \\(\`v)${VER_RE}(\`\\))`),
        `$1${ver}$2`,
        file,
        'quality heading version',
      );
      out = replaceRequired(
        out,
        new RegExp(`(for \`purjs\` \`v)${VER_RE}(\`\\.)`),
        `$1${ver}$2`,
        file,
        'quality lead version',
      );
      return out;
    },
  },
  {
    file: 'docs/publication-scope.md',
    update: (s, file) =>
      replaceRequired(
        s,
        /<!-- purjs:identity:start -->[\s\S]*?<!-- purjs:identity:end -->/,
        IDENTITY_BLOCK,
        file,
        'identity block markers',
      ),
  },
];

const stale = [];
for (const { file, update } of rules) {
  const fullPath = path.join(rootDir, file);
  const before = fs.readFileSync(fullPath, 'utf8');
  const after = update(before, file);
  if (after !== before) {
    stale.push(file);
    if (!checkOnly) {
      fs.writeFileSync(fullPath, after);
    }
  }
}

if (checkOnly) {
  if (stale.length > 0) {
    console.error(`Version sync drift detected (package.json is ${ver}):`);
    for (const f of stale) console.error(`  - ${f}`);
    console.error('Run `node tools/docs/sync-docs.mjs` to synchronize.');
    process.exit(1);
  }
  console.log(`sync-docs: ${rules.length} files synchronized with purjs ${ver}.`);
} else if (stale.length > 0) {
  console.log(`sync-docs: updated ${stale.length} file(s) to purjs ${ver}: ${stale.join(', ')}`);
} else {
  console.log(`sync-docs: all ${rules.length} files already match purjs ${ver}.`);
}
