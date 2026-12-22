import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(fileURLToPath(new URL('../..', import.meta.url)));
const PURJS_JS = path.join(ROOT, 'bin/purjs.js');

function compileGolden({ files, extraFlags = [], keepFiles }) {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-golden-'));
  try {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      'package:\n  name: golden\n  dependencies: []\n',
    );
    for (const [rel, content] of Object.entries(files)) {
      const dst = path.join(tmp, rel);
      fs.mkdirSync(path.dirname(dst), { recursive: true });
      fs.writeFileSync(dst, content);
    }
    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--no-cache', '-q', ...extraFlags],
      { cwd: tmp, encoding: 'utf8' },
    );
    const out = {};
    for (const rel of keepFiles) {
      out[rel] = fs.readFileSync(path.join(tmp, 'output', rel), 'utf8');
    }
    return out;
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

export const cases = [
  {
    name: 'adt-and-enums',
    render: () =>
      compileGolden({
        files: {
          'src/Main.js': 'export const log = (s) => () => { console.log(s); };\n',
          'src/Main.purs': [
            'module Main where',
            '',
            'foreign import data Effect :: Type -> Type',
            'foreign import log :: String -> Effect Unit',
            '',
            'data Color = Red | Green | Blue',
            'data Tree a = Leaf a | Node (Tree a) (Tree a)',
            'data Pair a b = Pair a b',
            '',
            'colorName :: Color -> String',
            'colorName c = case c of',
            '  Red -> "red"',
            '  Green -> "green"',
            '  Blue -> "blue"',
            '',
            'firstLeaf :: forall a. Tree a -> a',
            'firstLeaf t = case t of',
            '  Leaf x -> x',
            '  Node l _ -> firstLeaf l',
            '',
            'fstPair :: forall a b. Pair a b -> a',
            'fstPair (Pair a _) = a',
            '',
            'main :: Effect Unit',
            'main = log (fstPair (Pair (colorName (firstLeaf (Node (Leaf Green) (Leaf Red)))) Blue))',
            '',
          ].join('\n'),
        },
        keepFiles: ['Main/index.js', 'Main/main.mjs'],
      }),
  },
  {
    name: 'tco-and-records',
    render: () =>
      compileGolden({
        files: {
          'src/Main.js':
            [
              'export const add = (a) => (b) => (a + b) | 0;',
              'export const sub = (a) => (b) => (a - b) | 0;',
              'export const eq = (a) => (b) => a === b;',
              'export const showInt = (n) => String(n);',
              'export const log = (s) => () => { console.log(s); };',
            ].join('\n') + '\n',
          'src/Main.purs': [
            'module Main where',
            '',
            'foreign import data Effect :: Type -> Type',
            'foreign import add :: Int -> Int -> Int',
            'foreign import sub :: Int -> Int -> Int',
            'foreign import eq :: Int -> Int -> Boolean',
            'foreign import showInt :: Int -> String',
            'foreign import log :: String -> Effect Unit',
            '',
            'sumRec :: Int -> { sum :: Int, steps :: Int } -> { sum :: Int, steps :: Int }',
            'sumRec n acc =',
            '  if eq n 0 then acc',
            '  else sumRec (sub n 1) (acc { sum = add acc.sum n, steps = add acc.steps 1 })',
            '',
            'main :: Effect Unit',
            'main = log (showInt (sumRec 10 { sum: 0, steps: 0 }).sum)',
            '',
          ].join('\n'),
        },
        keepFiles: ['Main/index.js'],
      }),
  },
  {
    name: 'ffi-and-bundle',
    render: () =>
      compileGolden({
        files: {
          'src/Main.js':
            [
              'export const greet = (name) => "Hello, " + name;',
              'export const log = (s) => () => { console.log(s); };',
            ].join('\n') + '\n',
          'src/Main.purs': [
            'module Main where',
            '',
            'foreign import data Effect :: Type -> Type',
            'foreign import greet :: String -> String',
            'foreign import log :: String -> Effect Unit',
            '',
            'main :: Effect Unit',
            'main = log (greet "purjs")',
            '',
          ].join('\n'),
        },
        extraFlags: ['--bundle'],
        keepFiles: ['Main/index.js', 'Main/main.bundle.mjs'],
      }),
  },
  {
    name: 'dev-and-sourcemap',
    render: () =>
      compileGolden({
        files: {
          'src/Main.js': 'export const log = (s) => () => { console.log(s); };\n',
          'src/Main.purs': [
            'module Main where',
            '',
            'foreign import data Effect :: Type -> Type',
            'foreign import log :: String -> Effect Unit',
            '',
            'greeting :: String',
            'greeting = "dev-ok"',
            '',
            'main :: Effect Unit',
            'main = log greeting',
            '',
          ].join('\n'),
        },
        extraFlags: ['--dev', '--source-maps'],
        keepFiles: ['Main/index.js', 'Main/index.js.map'],
      }),
  },
];
