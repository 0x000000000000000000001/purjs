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
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-strings-show-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('Data.String.CodePoints streaming & Data.Show contracts cover Unicode, IEEE-754, and fallback', () => {
  withTempDir((dir) => {
    fs.mkdirSync(path.join(dir, 'src'), { recursive: true });
    fs.mkdirSync(path.join(dir, 'custom-ffi/Data/String'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(dir, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: stringsshowtest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - maybe',
        '    - arrays',
        '    - enums',
        '    - foldable-traversable',
        '    - numbers',
        '    - strings',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );

    fs.writeFileSync(
      path.join(dir, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Data.Array as Array',
        'import Data.Enum (fromEnum, toEnum)',
        'import Data.Foldable (foldl)',
        'import Data.Maybe (fromMaybe)',
        'import Data.Number as Num',
        'import Data.String.CodePoints as CP',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        '',
        'noinline :: forall a. a -> a',
        'noinline x = x',
        '',
        'sumCodePoints :: String -> Int',
        'sumCodePoints s = foldl (\\acc cp -> acc + fromEnum cp) 0 (CP.toCodePointArray s)',
        '',
        'idxCodePoints :: String -> Array Int',
        'idxCodePoints s = Array.mapWithIndex (\\i cp -> i * 1000000 + fromEnum cp) (CP.toCodePointArray s)',
        '',
        'filterAstral :: String -> Array Int',
        'filterAstral s = map fromEnum (Array.filter (\\cp -> fromEnum cp > 65535) (CP.toCodePointArray s))',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let emptyS = noinline ""',
        '  let asciiS = noinline "Hello"',
        '  let uniS = noinline "a😀b𝐀cé"',
        '  let loneHi = noinline ("\\xd800" <> "a")',
        '  let loneLo = noinline ("\\xdc00" <> "b")',
        '  let badPair = noinline ("\\xdc00" <> "\\xd800")',
        '  log ("len:" <> show [ CP.length emptyS, CP.length asciiS, CP.length uniS, CP.length loneHi, CP.length loneLo, CP.length badPair ])',
        '  log ("sum:" <> show [ sumCodePoints emptyS, sumCodePoints uniS, sumCodePoints loneHi ])',
        '  log ("idx:" <> show (idxCodePoints uniS))',
        '  log ("flt:" <> show (filterAstral uniS))',
        '  log ("take:" <> show [ CP.take (-1) uniS, CP.take 0 uniS, CP.take 2 uniS, CP.take 4 uniS, CP.take 99 uniS ])',
        '  log ("drop:" <> show [ CP.drop (-1) uniS, CP.drop 0 uniS, CP.drop 2 uniS, CP.drop 4 uniS, CP.drop 99 uniS ])',
        '  log ("pref:" <> show [ CP.countPrefix (\\cp -> fromEnum cp < 128000) uniS, CP.countPrefix (const true) uniS ])',
        '  log ("at:" <> show [ map fromEnum (CP.codePointAt (-1) uniS), map fromEnum (CP.codePointAt 0 uniS), map fromEnum (CP.codePointAt 1 uniS), map fromEnum (CP.codePointAt 3 uniS), map fromEnum (CP.codePointAt 6 uniS) ])',
        '  let bigArr = Array.replicate 5000 (fromMaybe bottom (toEnum 65))',
        '  let bigStr = CP.fromCodePointArray bigArr',
        '  log ("big:" <> show (CP.length bigStr) <> ":" <> CP.take 3 bigStr)',
        '  log ("rt:" <> show (CP.fromCodePointArray (CP.toCodePointArray uniS) == uniS))',
        '  let nums = map noinline [ 0.0, (-0.0), 1.0, 1.5, (-42.0), 1.0e20, 1.0e21, (-1.0e20), (-1.0e21), Num.nan, Num.infinity, (-Num.infinity), 9007199254740991.0, 5.0e-324 ]',
        '  log ("nums:" <> show (map (\\x -> show x) nums))',
        '  let ints = map noinline [ 0, 1, (-1), top, bottom ]',
        '  log ("ints:" <> show (map (\\x -> show x) ints))',
        '',
      ].join('\n'),
    );

    // 1. Standard Registry FFI: contracts active -> streaming loops, no _toCodePointArray / showNumberImpl calls
    runPurjs(['--main', 'Main', '--output', 'out-std', '-q'], dir);
    const stdOut = execFileSync(process.execPath, [path.join(dir, 'out-std/Main/main.mjs')], {
      encoding: 'utf8',
    });
    const expected = [
      'len:[0,5,6,2,2,2]',
      'sum:[0,248847,55393]',
      'idx:[97,1128512,2000098,3119808,4000099,5000233]',
      'flt:[128512,119808]',
      'take:["","","a😀","a😀b𝐀","a😀b𝐀cé"]',
      'drop:["a😀b𝐀cé","a😀b𝐀cé","b𝐀cé","cé",""]',
      'pref:[1,6]',
      'at:[Nothing,(Just 97),(Just 128512),(Just 119808),Nothing]',
      'big:5000:AAA',
      'rt:true',
      'nums:["0.0","0.0","1.0","1.5","-42.0","100000000000000000000.0","1e+21","-100000000000000000000.0","-1e+21","NaN","Infinity","-Infinity","9007199254740991.0","5e-324"]',
      'ints:["0","1","-1","2147483647","-2147483648"]',
      '',
    ].join('\n');
    assert.equal(stdOut, expected);

    const stdMainJs = fs.readFileSync(path.join(dir, 'out-std/Main/index.js'), 'utf8');
    assert.doesNotMatch(stdMainJs, /_toCodePointArray/);
    assert.doesNotMatch(stdMainJs, /showNumberImpl/);
    assert.match(stdMainJs, /codePointAt/);

    // 2. Patch Data.Show.js and Data.String.CodePoints.js -> SHA-256 mismatch -> MUST fall back cleanly!
    const origShow = fs.readFileSync(
      path.join(ROOT, '.spago/p/prelude-6.0.2/src/Data/Show.js'),
      'utf8',
    );
    fs.writeFileSync(
      path.join(dir, 'custom-ffi/Data/Show.js'),
      origShow.replace('return n.toString();', 'return "CUSTOM_INT:" + n.toString();'),
    );
    const origCp = fs.readFileSync(
      path.join(ROOT, '.spago/p/strings-6.0.1/src/Data/String/CodePoints.js'),
      'utf8',
    );
    fs.writeFileSync(
      path.join(dir, 'custom-ffi/Data/String/CodePoints.js'),
      '// custom patched\n' + origCp,
    );

    runPurjs(['--main', 'Main', '--ffi', 'custom-ffi', '--output', 'out-custom', '-q'], dir);
    const customOut = execFileSync(process.execPath, [path.join(dir, 'out-custom/Main/main.mjs')], {
      encoding: 'utf8',
    });
    assert.match(customOut, /CUSTOM_INT:2147483647/);
  });
});
