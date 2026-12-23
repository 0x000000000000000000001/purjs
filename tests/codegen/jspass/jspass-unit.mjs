import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(fileURLToPath(new URL('../../..', import.meta.url)));
const PURJS_JS = path.join(ROOT, 'bin/purjs.js');

function withTempDir(fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-jspass-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('JsPass TcoRecordOpt scalarizes record & product TCO loops while preserving aliasing safety', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: jspasstest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - tuples',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Data.Tuple (Tuple(..))',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        '',
        '-- Closed record accumulator: should be scalarized into local scalars in Release.',
        'recLoop :: Int -> { sum :: Int, prod :: Number, label :: String } -> { sum :: Int, prod :: Number, label :: String }',
        'recLoop n acc',
        '  | n <= 0 = acc',
        '  | mod n 2 == 0 = recLoop (n - 1) (acc { sum = acc.sum + n, prod = acc.prod + 0.5 })',
        '  | otherwise = recLoop (n - 1) acc',
        '',
        '-- Untagged product (Tuple) accumulator with identity branch.',
        'tupleLoop :: Int -> Tuple Int Int -> Tuple Int Int',
        'tupleLoop n (Tuple a b)',
        '  | n <= 0 = Tuple a b',
        '  | mod n 3 == 0 = tupleLoop (n - 1) (Tuple (a + n) b)',
        '  | otherwise = tupleLoop (n - 1) (Tuple a (b + 1))',
        '',
        '-- Escaping accumulator must NOT corrupt outer references when mutated.',
        'escapeCheck :: Int -> { x :: Int, y :: Int } -> { prev :: { x :: Int, y :: Int }, final :: { x :: Int, y :: Int } }',
        'escapeCheck n initRec = { prev: initRec, final: go n initRec }',
        '  where',
        '  go k r',
        '    | k <= 0 = r',
        '    | otherwise = go (k - 1) { x: r.x + 1, y: r.y + k }',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let r = recLoop 10 { sum: 0, prod: 1.0, label: "ok" }',
        '  let t = tupleLoop 9 (Tuple 0 0)',
        '  let e = escapeCheck 5 { x: 1, y: 2 }',
        '  log (show r.sum <> "," <> show r.prod <> "," <> r.label <> "," <> show t <> "," <> show e.prev.x <> "," <> show e.prev.y <> "," <> show e.final.x <> "," <> show e.final.y)',
        '',
      ].join('\n'),
    );

    const expected = '30,3.5,ok,(Tuple 18 6),1,2,6,17\n';
    for (const [dir, flags] of [
      ['out-rel', ['--main', 'Main', '--bundle', '-q']],
      ['out-dev', ['--main', 'Main', '--dev', '-q']],
    ]) {
      execFileSync(process.execPath, [PURJS_JS, ...flags, '--output', dir], {
        cwd: tmp,
        encoding: 'utf8',
      });
      const out = execFileSync(process.execPath, [path.join(tmp, dir, 'Main/main.mjs')], {
        encoding: 'utf8',
      });
      assert.equal(out, expected);
    }

    const relCode = fs.readFileSync(path.join(tmp, 'out-rel/Main/index.js'), 'utf8');
    assert.match(relCode, /while \(/);
    // Verify scalarized fields exist for recLoop without allocating `{ label, prod, sum }` every step.
    assert.match(relCode, /\$f0/);
  });
});

test('JsPass preserves local mutual recursion, partial recursive apps, colliding IIFE renames, and emits output/package.json', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: mutualrectest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - arrays',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Data.Array as Array',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        '',
        'data Tree n a',
        '  = Node n (Array (Tree n a))',
        '  | Leaf n a',
        '',
        'showTree :: forall n a. Show n => Show a => Tree n a -> String',
        'showTree = case _ of',
        '  Leaf n a -> "L(" <> show n <> ":" <> show a <> ")"',
        '  Node n xs -> "N(" <> show n <> ":[" <> Array.intercalate "," (map showTree xs) <> "])"',
        '',
        '-- 1. Local arity-2 recursive function partially applied in its own body',
        '-- (bimapTreeWithPaths shape: DeadLocal must keep `go` when `go$u` captures `go`).',
        'bimapTreeWithPaths',
        '  :: forall n a b',
        '   . (Array n -> n -> n)',
        '  -> (Array n -> a -> b)',
        '  -> Tree n a',
        '  -> Tree n b',
        'bimapTreeWithPaths fn fa = go []',
        '  where',
        '  go path = case _ of',
        '    Node n xs ->',
        '      let',
        "        path' = Array.snoc path n",
        '      in',
        "        Node (fn path n) (map (go path') xs)",
        '    Leaf n a ->',
        '      Leaf (fn path n) (fa path a)',
        '',
        '-- 2. Local arity-3 recursive function inside an expression IIFE',
        '-- (annotateWithPaths shape: IifeSimplify must not inline `go` or `go$u`).',
        'annotateWithPaths',
        '  :: forall a',
        '   . Array (Tree String a)',
        '  -> Array (Tree String { idx :: Int, depth :: Int, val :: a })',
        'annotateWithPaths = Array.mapWithIndex (go [])',
        '  where',
        '  go path idx = case _ of',
        '    Node name xs ->',
        '      let',
        '        nextPath = Array.snoc path name',
        '      in',
        '        Node (name <> "#" <> show idx) (Array.mapWithIndex (go nextPath) xs)',
        '    Leaf name v ->',
        '      Leaf (name <> "#" <> show idx) { idx, depth: Array.length path, val: v }',
        '',
        '-- 3. General local mutual recursion (live + unreachable pure cycle).',
        'mutualParity :: Int -> { even :: Boolean, odd :: Boolean }',
        'mutualParity n =',
        '  let',
        '    isEven k = if k <= 0 then true else isOdd (k - 1)',
        '    isOdd k = if k <= 0 then false else isEven (k - 1)',
        '    deadCycleA x = deadCycleB (x + 1)',
        '    deadCycleB x = deadCycleA (x + 1)',
        '  in',
        '    { even: isEven n, odd: isOdd n }',
        '',
        '-- 4. Colliding local `go` inside nested blocks / IIFEs (self + mutual recursion).',
        'nestedCollision :: Int -> Int',
        'nestedCollision n =',
        '  let',
        '    go x = if x <= 0 then 100 else go (x - 1) + 1',
        '    inner = case n > 0 of',
        '      true ->',
        '        let',
        '          go k = if k <= 0 then 1 else k * go (k - 1)',
        '        in',
        '          go n',
        '      false -> 0',
        '  in',
        '    go 2 + inner',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let sample = Node "r" [ Leaf "a" 1, Node "b" [ Leaf "c" 2 ] ]',
        '  let mapped = bimapTreeWithPaths (\\p n -> n <> "@" <> show (Array.length p)) (\\p v -> v + Array.length p) sample',
        '  let mappedNum = bimapTreeWithPaths (\\p n -> n <> "/" <> show (Array.length p)) (\\p v -> v + 0.5) (Node "x" [ Leaf "y" 1.5 ])',
        '  let annotated = annotateWithPaths [ sample ]',
        '  let p7 = mutualParity 7',
        '  let p8 = mutualParity 8',
        '  let col = nestedCollision 5',
        '  log (showTree mapped)',
        '  log (showTree mappedNum)',
        '  log (Array.intercalate ";" (map showTree annotated))',
        '  log (show p7.even <> "," <> show p7.odd <> "," <> show p8.even <> "," <> show p8.odd <> "," <> show col)',
        '',
      ].join('\n'),
    );

    const expected = [
      'N("r@0":[L("a@1":2),N("b@1":[L("c@2":4)])])',
      'N("x/0":[L("y/1":2.0)])',
      'N("r#0":[L("a#0":{ depth: 1, idx: 0, val: 1 }),N("b#1":[L("c#0":{ depth: 2, idx: 0, val: 2 })])])',
      'false,true,true,false,222',
      '',
    ].join('\n');

    for (const [dir, flags] of [
      ['out-rel', ['--main', 'Main', '--bundle', '-q']],
      ['out-dev', ['--main', 'Main', '--dev', '-q']],
    ]) {
      execFileSync(process.execPath, [PURJS_JS, ...flags, '--output', dir], {
        cwd: tmp,
        encoding: 'utf8',
      });
      // Modular output emits output/package.json so importing output/*/index.js directly
      // triggers zero MODULE_TYPELESS_PACKAGE_JSON warnings even without a parent package.json.
      const pkgPath = path.join(tmp, dir, 'package.json');
      assert.equal(fs.readFileSync(pkgPath, 'utf8'), '{"type":"module"}\n');

      const out = execFileSync(process.execPath, [path.join(tmp, dir, 'Main/main.mjs')], {
        encoding: 'utf8',
      });
      assert.equal(out, expected);

      const directImport = spawnSync(
        process.execPath,
        [
          '-e',
          `import { main } from ${JSON.stringify(path.join(tmp, dir, 'Main/index.js'))}; main();`,
        ],
        { cwd: tmp, encoding: 'utf8' },
      );
      assert.equal(directImport.status, 0);
      assert.equal(directImport.stderr, '');
      assert.equal(directImport.stdout, expected);
    }

    // Verify bundle-only does not emit output/package.json and still runs cleanly.
    execFileSync(
      process.execPath,
      [PURJS_JS, '--main', 'Main', '--bundle-only', '--output', 'out-bundle', '-q'],
      { cwd: tmp, encoding: 'utf8' },
    );
    assert.equal(fs.existsSync(path.join(tmp, 'out-bundle/package.json')), false);
    const bundleOut = execFileSync(
      process.execPath,
      [path.join(tmp, 'out-bundle/Main/main.bundle.mjs')],
      { encoding: 'utf8' },
    );
    assert.equal(bundleOut, expected);

    // Dead pure mutual-recursion cycles are still eliminated in Release mode.
    const relCode = fs.readFileSync(path.join(tmp, 'out-rel/Main/index.js'), 'utf8');
    assert.doesNotMatch(relCode, /deadCycleA|deadCycleB/);
  });
});
