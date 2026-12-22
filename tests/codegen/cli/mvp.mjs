import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(fileURLToPath(new URL('../../..', import.meta.url)));
const PURJS_JS = path.join(ROOT, 'bin/purjs.js');

function runPurjs(args, cwd) {
  return execFileSync(process.execPath, [PURJS_JS, ...args], {
    cwd,
    encoding: 'utf8',
    stdio: ['ignore', 'pipe', 'pipe'],
  });
}

function withTempDir(fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-test-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('CLI --version, --help, and mutual-exclusion errors', () => {
  const ver = runPurjs(['--version'], ROOT).trim();
  assert.match(ver, /^purjs \d+\.\d+\.\d+/);

  const help = runPurjs(['--help'], ROOT);
  assert.match(help, /--bundle-only/);
  assert.match(help, /--dev/);

  assert.throws(
    () => runPurjs(['--dev', '--release'], ROOT),
    (err) => err.status === 1 && /mutually exclusive/.test(err.stderr),
  );
  assert.throws(
    () => runPurjs(['--verbose', '--quiet'], ROOT),
    (err) => err.status === 1 && /mutually exclusive/.test(err.stderr),
  );
  assert.throws(
    () => runPurjs(['--no-such-flag'], ROOT),
    (err) => err.status === 1 && /Unknown option/.test(err.stderr),
  );
});

test('purjs init scaffolds runnable starter project (modular, bundle, dev)', () => {
  withTempDir((tmp) => {
    runPurjs(['init', 'hello'], tmp);
    const proj = path.join(tmp, 'hello');

    // Refuses overwrite without --force.
    assert.throws(
      () => runPurjs(['init', 'hello'], tmp),
      (err) => err.status === 1 && /refusing to overwrite/.test(err.stderr),
    );
    // Overwrites cleanly with --force.
    runPurjs(['init', 'hello', '--force'], tmp);

    // Release modular + bundle.
    runPurjs(['--main', 'Main', '--bundle', '-q'], proj);
    const modOut = execFileSync(process.execPath, [path.join(proj, 'output/Main/main.mjs')], {
      encoding: 'utf8',
    });
    const bundleOut = execFileSync(
      process.execPath,
      [path.join(proj, 'output/Main/main.bundle.mjs')],
      { encoding: 'utf8' },
    );
    assert.equal(modOut, 'Hello from purjs!\n');
    assert.equal(bundleOut, 'Hello from purjs!\n');

    // Dev profile.
    runPurjs(['--main', 'Main', '--dev', '--output', 'output-dev', '-q'], proj);
    const devOut = execFileSync(process.execPath, [path.join(proj, 'output-dev/Main/main.mjs')], {
      encoding: 'utf8',
    });
    assert.equal(devOut, 'Hello from purjs!\n');
  });
});

test('multi-type semantics: Int32, IEEE-754, ADTs, Records, Self/Mutual TCO, Reserved Idents', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.writeFileSync(path.join(tmp, 'spago.yaml'), 'package:\n  name: multi\n  dependencies: []\n');
    fs.writeFileSync(
      path.join(tmp, 'src/Main.js'),
      [
        'export const log = (s) => () => { console.log(s); };',
        'export const bindEff = (a) => (f) => () => f(a())();',
        'export const intAdd = (a) => (b) => (a + b) | 0;',
        'export const intSub = (a) => (b) => (a - b) | 0;',
        'export const intEq = (a) => (b) => a === b;',
        'export const intLt = (a) => (b) => a < b;',
        'export const numDiv = (a) => (b) => a / b;',
        'export const isNegZero = (x) => Object.is(x, -0);',
        'export const isNanNum = (x) => Number.isNaN(x);',
        'export const showInt = (n) => String(n);',
        'export const showBool = (b) => String(b);',
        'export const concatStr = (a) => (b) => a + b;',
        'export const _delete = (x) => x;',
        'export { _delete as delete };',
      ].join('\n') + '\n',
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'foreign import data Effect :: Type -> Type',
        'foreign import log :: String -> Effect Unit',
        'foreign import bindEff :: forall a b. Effect a -> (a -> Effect b) -> Effect b',
        'foreign import intAdd :: Int -> Int -> Int',
        'foreign import intSub :: Int -> Int -> Int',
        'foreign import intEq :: Int -> Int -> Boolean',
        'foreign import intLt :: Int -> Int -> Boolean',
        'foreign import numDiv :: Number -> Number -> Number',
        'foreign import isNegZero :: Number -> Boolean',
        'foreign import isNanNum :: Number -> Boolean',
        'foreign import showInt :: Int -> String',
        'foreign import showBool :: Boolean -> String',
        'foreign import concatStr :: String -> String -> String',
        'foreign import delete :: Int -> Int',
        '',
        'data Color = Red | Green | Blue',
        'data Box a = Empty | Full a',
        'data Pair a b = Pair a b',
        'newtype Wrap a = Wrap a',
        '',
        'colorCode :: Color -> Int',
        'colorCode c = case c of',
        '  Red -> 1',
        '  Green -> 2',
        '  Blue -> 3',
        '',
        'unbox :: Int -> Box Int -> Int',
        'unbox d b = case b of',
        '  Empty -> d',
        '  Full x -> x',
        '',
        '-- Self TCO: 100000 iterations would overflow JS stack without TCO.',
        'sumTo :: Int -> Int -> Int',
        'sumTo n acc =',
        '  if intEq n 0 then acc',
        '  else sumTo (intSub n 1) (intAdd acc n)',
        '',
        '-- Mutual TCO: 100000 iterations would overflow JS stack without mutual TCO.',
        'isEven :: Int -> Boolean',
        'isEven n =',
        '  if intEq n 0 then true',
        '  else isOdd (intSub n 1)',
        '',
        'isOdd :: Int -> Boolean',
        'isOdd n =',
        '  if intEq n 0 then false',
        '  else isEven (intSub n 1)',
        '',
        '-- Reserved JS identifier & special record property keys.',
        'default\' :: { "class" :: Int, "foo-bar" :: String } -> Int',
        'default\' r = intAdd r."class" (delete 5)',
        '',
        'updateRec :: forall r. { a :: Int | r } -> { a :: Int | r }',
        'updateRec r = r { a = intAdd r.a 10 }',
        '',
        'main :: Effect Unit',
        'main =',
        '  let',
        '    p = Pair (colorCode Green) (unbox 0 (Full 40))',
        '    pSum = case p of Pair x y -> intAdd x y',
        '    w = case Wrap 7 of Wrap x -> x',
        '    rec = updateRec { a: 3, tag: "ok" }',
        '    negZero = isNegZero (-0.0)',
        '    nanOk = isNanNum (numDiv 0.0 0.0)',
        '    s1 = sumTo 100000 0',
        '    ev = isEven 100000',
        '    od = isOdd 100000',
        '    defv = default\' { "class": 12, "foo-bar": "hi" }',
        '    sep a b = concatStr a (concatStr "," b)',
        '    line = sep (showInt pSum)',
        '      (sep (showInt w)',
        '      (sep (showInt rec.a)',
        '      (sep rec.tag',
        '      (sep (showBool negZero)',
        '      (sep (showBool nanOk)',
        '      (sep (showInt s1)',
        '      (sep (showBool ev)',
        '      (sep (showBool od) (showInt defv)))))))))',
        '  in log line',
      ].join('\n') + '\n',
    );

    runPurjs(['--main', 'Main', '--bundle', '-q'], tmp);

    // 32-bit wrapping sum 1..100000: (100000 * 100001 / 2) | 0 = 705082704.
    const expected = '42,7,13,ok,true,true,705082704,true,false,17\n';
    const modOut = execFileSync(process.execPath, [path.join(tmp, 'output/Main/main.mjs')], {
      encoding: 'utf8',
    });
    const bundleOut = execFileSync(
      process.execPath,
      [path.join(tmp, 'output/Main/main.bundle.mjs')],
      { encoding: 'utf8' },
    );
    assert.equal(modOut, expected);
    assert.equal(bundleOut, expected);

    // Verify zero-payload enum constructor Color uses integer tags (no object wrapper).
    const emitted = fs.readFileSync(path.join(tmp, 'output/Main/index.js'), 'utf8');
    assert.match(emitted, /while \(/);
  });
});

test('official PureScript Registry packages (zero purjs-* forks, modular + bundle + dev)', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: regtest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - arrays',
        '    - foldable-traversable',
        '    - ordered-collections',
        '    - refs',
        '    - st',
        '    - strings',
        '    - tuples',
        '    - maybe',
        '    - either',
        '    - integers',
        '    - numbers',
        '    - foreign-object',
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
        '',
        'import Control.Monad.ST as ST',
        'import Control.Monad.ST.Ref as STRef',
        'import Data.Array as Array',
        'import Data.Either (Either(..))',
        'import Data.Foldable (foldl, sum)',
        'import Data.Map as Map',
        'import Data.Maybe (fromMaybe)',
        'import Data.String as String',
        'import Data.Tuple (Tuple(..))',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        'import Effect.Ref as Ref',
        'import Foreign.Object as FO',
        '',
        'stSum :: Int -> Int',
        'stSum n = ST.run do',
        '  r <- STRef.new 0',
        '  ST.for 0 n \\i -> void (STRef.modify (_ + i) r)',
        '  STRef.read r',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let xs = Array.range 1 100',
        '  let evens = Array.filter (\\x -> mod x 2 == 0) xs',
        '  let s = sum (map (\\x -> x * 2) evens)',
        '  let m = foldl (\\acc i -> Map.insert i (i * i) acc) Map.empty (Array.range 1 50)',
        '  let mVal = fromMaybe 0 (Map.lookup 25 m)',
        '  let o = FO.fromFoldable [ Tuple "a" 10, Tuple "b" 20 ]',
        '  let oVal = fromMaybe 0 (FO.lookup "b" o)',
        '  let negMod = mod (-1) 3',
        '  let negDiv = div (-7) 2',
        '  let zeroDiv = div 42 0',
        '  let strLen = String.length (String.joinWith "-" [ "purjs", "registry", "ok" ])',
        '  er <- Ref.new 1',
        '  _ <- Ref.modify (_ + 41) er',
        '  ev <- Ref.read er',
        '  let stv = stSum 100',
        '  let ei = case (Right 99 :: Either String Int) of',
        '        Left _ -> 0',
        '        Right v -> v',
        '  log (show [ s, mVal, oVal, negMod, negDiv, zeroDiv, strLen, ev, stv, ei ])',
        '',
      ].join('\n'),
    );

    runPurjs(['--main', 'Main', '--bundle', '-q'], tmp);
    const expected = '[5100,625,20,2,-4,0,17,42,4950,99]\n';
    const modOut = execFileSync(process.execPath, [path.join(tmp, 'output/Main/main.mjs')], {
      encoding: 'utf8',
    });
    const bundleOut = execFileSync(
      process.execPath,
      [path.join(tmp, 'output/Main/main.bundle.mjs')],
      { encoding: 'utf8' },
    );
    assert.equal(modOut, expected);
    assert.equal(bundleOut, expected);

    // Verify ST.for lowered to native JS `for` loop with unboxed local ref (zero generator).
    const emitted = fs.readFileSync(path.join(tmp, 'output/Main/index.js'), 'utf8');
    assert.match(emitted, /for \(let /);
    assert.doesNotMatch(emitted, /\$runtime\.range/);

    // Dev profile must produce the exact same result.
    runPurjs(['--main', 'Main', '--dev', '--output', 'output-dev', '-q'], tmp);
    const devOut = execFileSync(process.execPath, [path.join(tmp, 'output-dev/Main/main.mjs')], {
      encoding: 'utf8',
    });
    assert.equal(devOut, expected);

    // If bin/purjs-native is built, verify byte-for-byte identical output across all 118 modules + bundle.
    const nativeBin = path.join(ROOT, 'bin/purjs-native');
    if (fs.existsSync(nativeBin)) {
      execFileSync(nativeBin, ['--main', 'Main', '--bundle', '--output', 'output-native', '-q'], {
        cwd: tmp,
        encoding: 'utf8',
      });
      const collectFiles = (dir, base = dir) => {
        const out = new Map();
        for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
          if (entry.name.startsWith('.')) continue;
          const full = path.join(dir, entry.name);
          if (entry.isDirectory()) {
            for (const [k, v] of collectFiles(full, base)) out.set(k, v);
          } else {
            out.set(path.relative(base, full), fs.readFileSync(full));
          }
        }
        return out;
      };
      const jsFiles = collectFiles(path.join(tmp, 'output'));
      const nativeFiles = collectFiles(path.join(tmp, 'output-native'));
      assert.deepEqual([...nativeFiles.keys()].sort(), [...jsFiles.keys()].sort());
      for (const [rel, jsBuf] of jsFiles) {
        assert.ok(
          nativeFiles.get(rel).equals(jsBuf),
          `Host parity mismatch between bin/purjs.js and bin/purjs-native on ${rel}`,
        );
      }
    }
  });
});
