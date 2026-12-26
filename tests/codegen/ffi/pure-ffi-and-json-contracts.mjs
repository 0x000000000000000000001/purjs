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
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-json-ffi-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('PureFfi unfolding, Data.Int / Foreign.Object contracts, prototype keys, and side-effect fallback', () => {
  withTempDir((dir) => {
    fs.mkdirSync(path.join(dir, 'src'), { recursive: true });
    fs.mkdirSync(path.join(dir, 'custom-int-ffi'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(dir, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: jsonffitest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - maybe',
        '    - either',
        '    - arrays',
        '    - foldable-traversable',
        '    - foreign-object',
        '    - integers',
        '    - numbers',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );

    fs.writeFileSync(
      path.join(dir, 'src/PureShim.purs'),
      [
        'module PureShim where',
        '',
        'foreign import pickSecond :: forall a b. a -> b -> b',
        'foreign import forwardApply :: forall a b. (a -> b) -> a -> b',
        'foreign import emptyObjApply :: forall r. ({} -> r) -> r',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(dir, 'src/PureShim.js'),
      [
        '// Pure curried shims with zero top-level side effects',
        'export const pickSecond = _a => b => b;',
        'export const forwardApply = f => x => f(x);',
        'export const emptyObjApply = f => f({});',
        '',
      ].join('\n'),
    );

    fs.writeFileSync(
      path.join(dir, 'src/ImpureShim.purs'),
      [
        'module ImpureShim where',
        '',
        'foreign import pickWithSideEffect :: forall a b. a -> b -> b',
        'foreign import readInitCount :: Unit -> Int',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(dir, 'src/ImpureShim.js'),
      [
        'globalThis.__purjsImpureInit = (globalThis.__purjsImpureInit || 0) + 1;',
        'export const pickWithSideEffect = _a => b => b;',
        'export const readInitCount = _u => globalThis.__purjsImpureInit;',
        '',
      ].join('\n'),
    );

    fs.writeFileSync(
      path.join(dir, 'custom-int-ffi/Data.Int.js'),
      [
        'export const fromNumberImpl = just => nothing => n => (n | 0) === n ? just((n | 0) + 1000) : nothing;',
        'export const toNumber = n => n;',
        'export const fromStringAsImpl = _j => nothing => _r => _s => nothing;',
        'export const toStringAs = r => i => i.toString(r);',
        'export const quot = x => y => (x / y) | 0;',
        'export const rem = x => y => x % y;',
        'export const pow = x => y => Math.pow(x, y) | 0;',
        '',
      ].join('\n'),
    );

    fs.writeFileSync(
      path.join(dir, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Data.Either (Either(..))',
        'import Data.Int as Int',
        'import Data.Maybe (Maybe(..), fromMaybe)',
        'import Data.Number (infinity, nan)',
        'import Data.Traversable (traverse)',
        'import Data.TraversableWithIndex (traverseWithIndex)',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        'import Foreign.Object as Object',
        'import ImpureShim (pickWithSideEffect, readInitCount)',
        'import PureShim (emptyObjApply, forwardApply, pickSecond)',
        '',
        'lookupRight :: String -> Either String (Object.Object Int) -> Maybe Int',
        'lookupRight k = case _ of',
        '  Right o -> Object.lookup k o',
        '  Left _ -> Nothing',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let p1 = pickSecond "dropped" 42',
        '  let p2 = forwardApply (_ + 8) 34',
        '  let p3 :: Either String {}',
        '      p3 = emptyObjApply Right',
        '  let p3Ok = case p3 of',
        '        Right _ -> true',
        '        Left _ -> false',
        '  let imp = pickWithSideEffect 1 (readInitCount unit)',
        '  let ints = [ Int.fromNumber 7.0, Int.fromNumber (-0.0), Int.fromNumber 0.5, Int.fromNumber nan, Int.fromNumber infinity, Int.fromNumber 1.0e20 ]',
        '  let intStr = show ints <> "|" <> show (Int.quot (-7) 2) <> "|" <> show (Int.rem (-7) 2)',
        '  let obj = Object.insert "b" 2 (Object.insert "a" 1 Object.empty)',
        '  let protoAbsent = [ Object.lookup "toString" obj, Object.lookup "constructor" obj, Object.lookup "__proto__" obj ]',
        '  let objWithToStr = Object.insert "toString" 99 obj',
        '  let protoPresent = Object.lookup "toString" objWithToStr',
        '  let travOk :: Either String (Object.Object Int)',
        '      travOk = traverse (\\v -> Right (v * 10)) obj',
        '  let travFail :: Either String (Object.Object Int)',
        '      travFail = traverseWithIndex (\\k v -> if k == "b" then Left "bad-b" else Right v) obj',
        '  let travMaybe :: Maybe (Object.Object Int)',
        '      travMaybe = traverse (\\v -> if v > 0 then Just (v + 1) else Nothing) obj',
        '  let travId :: Either String (Object.Object Int)',
        '      travId = traverse Right obj',
        '  log (show p1 <> "|" <> show p2 <> "|" <> show p3Ok <> "|" <> show imp)',
        '  log intStr',
        '  log (show protoAbsent <> "|" <> show protoPresent)',
        '  log (show (fromMaybe (-1) (lookupRight "b" travOk)) <> "|" <> show travFail <> "|" <> show (map (Object.lookup "a") travMaybe) <> "|" <> show (lookupRight "a" travId))',
        '',
      ].join('\n'),
    );

    runPurjs(['--main', 'Main', '--output', 'out-std', '-q'], dir);
    const stdMainJs = fs.readFileSync(path.join(dir, 'out-std/Main/index.js'), 'utf8');
    assert.ok(
      !stdMainJs.includes('PureShim'),
      'PureShim wrappers should be completely unfolded by PureFfi',
    );
    assert.ok(
      stdMainJs.includes('ImpureShim'),
      'ImpureShim with top-level side effect must NOT be eliminated',
    );
    assert.ok(
      stdMainJs.includes('Object.hasOwn'),
      'Foreign.Object lookup/traversal contract should emit Object.hasOwn',
    );

    const stdOut = execFileSync(process.execPath, [path.join(dir, 'out-std/Main/main.mjs')], {
      encoding: 'utf8',
    });
    const lines = stdOut.trim().split('\n');
    assert.equal(lines[0], '42|42|true|1');
    assert.equal(lines[1], '[(Just 7),(Just 0),Nothing,Nothing,Nothing,Nothing]|-3|-1');
    assert.equal(lines[2], '[Nothing,Nothing,Nothing]|(Just 99)');
    assert.equal(lines[3], '20|(Left "bad-b")|(Just (Just 2))|(Just 1)');

    runPurjs(['--main', 'Main', '--dev', '--output', 'out-dev', '-q'], dir);
    const devOut = execFileSync(process.execPath, [path.join(dir, 'out-dev/Main/main.mjs')], {
      encoding: 'utf8',
    });
    assert.equal(devOut, stdOut, '--dev must match --release on Foreign.Object prototype keys');

    runPurjs(['--main', 'Main', '--output', 'out-patched', '--ffi', 'custom-int-ffi', '-q'], dir);
    const patchedOut = execFileSync(
      process.execPath,
      [path.join(dir, 'out-patched/Main/main.mjs')],
      { encoding: 'utf8' },
    );
    const pLines = patchedOut.trim().split('\n');
    assert.equal(pLines[1], '[(Just 1007),(Just 1000),Nothing,Nothing,Nothing,Nothing]|-3|-1');
  });
});

// Exact official Registry Data.Argonaut.Core/foreign.js (SHA-256 verified by Contracts.purs).
const OFFICIAL_ARGONAUT_CORE_FFI = `/* eslint-disable no-eq-null, eqeqeq */
function id(x) {
  return x;
}

export {id as fromBoolean};
export {id as fromNumber};
export {id as fromString};
export {id as fromArray};
export {id as fromObject};
export const jsonNull = null;

export function stringify(j) {
  return JSON.stringify(j);
}

export function stringifyWithIndent(i) {
  return function (j) {
    return JSON.stringify(j, null, i);
  };
}

function isArray(a) {
  return Object.prototype.toString.call(a) === "[object Array]";
}

export function _caseJson(isNull, isBool, isNum, isStr, isArr, isObj, j) {
  if (j == null) return isNull();
  else if (typeof j === "boolean") return isBool(j);
  else if (typeof j === "number") return isNum(j);
  else if (typeof j === "string") return isStr(j);
  else if (Object.prototype.toString.call(j) === "[object Array]")
    return isArr(j);
  else return isObj(j);
}

export function _compare(EQ, GT, LT, a, b) {
  if (a == null) {
    if (b == null) return EQ;
    else return LT;
  } else if (typeof a === "boolean") {
    if (typeof b === "boolean") {
      // boolean / boolean
      if (a === b) return EQ;
      else if (a === false) return LT;
      else return GT;
    } else if (b == null) return GT;
    else return LT;
  } else if (typeof a === "number") {
    if (typeof b === "number") {
      if (a === b) return EQ;
      else if (a < b) return LT;
      else return GT;
    } else if (b == null) return GT;
    else if (typeof b === "boolean") return GT;
    else return LT;
  } else if (typeof a === "string") {
    if (typeof b === "string") {
      if (a === b) return EQ;
      else if (a < b) return LT;
      else return GT;
    } else if (b == null) return GT;
    else if (typeof b === "boolean") return GT;
    else if (typeof b === "number") return GT;
    else return LT;
  } else if (isArray(a)) {
    if (isArray(b)) {
      for (var i = 0; i < Math.min(a.length, b.length); i++) {
        var ca = _compare(EQ, GT, LT, a[i], b[i]);
        if (ca !== EQ) return ca;
      }
      if (a.length === b.length) return EQ;
      else if (a.length < b.length) return LT;
      else return GT;
    } else if (b == null) return GT;
    else if (typeof b === "boolean") return GT;
    else if (typeof b === "number") return GT;
    else if (typeof b === "string") return GT;
    else return LT;
  } else {
    if (b == null) return GT;
    else if (typeof b === "boolean") return GT;
    else if (typeof b === "number") return GT;
    else if (typeof b === "string") return GT;
    else if (isArray(b)) return GT;
    else {
      var akeys = Object.keys(a);
      var bkeys = Object.keys(b);
      if (akeys.length < bkeys.length) return LT;
      else if (akeys.length > bkeys.length) return GT;
      var keys = akeys.concat(bkeys).sort();
      for (var j = 0; j < keys.length; j++) {
        var k = keys[j];
        if (a[k] === undefined) return LT;
        else if (b[k] === undefined) return GT;
        var ck = _compare(EQ, GT, LT, a[k], b[k]);
        if (ck !== EQ) return ck;
      }
      return EQ;
    }
  }
}
`;

test('Data.Argonaut.Core contract specializes JSON dispatch and falls back when foreign.js is patched', () => {
  withTempDir((dir) => {
    fs.mkdirSync(path.join(dir, 'src/Data/Argonaut'), { recursive: true });
    fs.mkdirSync(path.join(dir, 'patched-ffi'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(dir, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: argonautcontracttest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - maybe',
        '    - either',
        '    - functions',
        '    - foreign-object',
        '    - numbers',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );

    fs.writeFileSync(
      path.join(dir, 'src/Data/Argonaut/Core.purs'),
      [
        'module Data.Argonaut.Core where',
        '',
        'import Prelude',
        'import Data.Function.Uncurried (Fn7, runFn7)',
        'import Data.Maybe (Maybe(..))',
        'import Foreign.Object (Object)',
        '',
        'foreign import data Json :: Type',
        'foreign import data JNull :: Type',
        'foreign import jsonNull :: Json',
        'foreign import fromBoolean :: Boolean -> Json',
        'foreign import fromNumber :: Number -> Json',
        'foreign import fromString :: String -> Json',
        'foreign import fromArray :: Array Json -> Json',
        'foreign import fromObject :: Object Json -> Json',
        'foreign import _caseJson :: forall a. Fn7 (JNull -> a) (Boolean -> a) (Number -> a) (String -> a) (Array Json -> a) (Object Json -> a) Json a',
        '',
        'caseJson :: forall a. (JNull -> a) -> (Boolean -> a) -> (Number -> a) -> (String -> a) -> (Array Json -> a) -> (Object Json -> a) -> Json -> a',
        'caseJson a b c d e f j = runFn7 _caseJson a b c d e f j',
        '',
        'caseJsonNull :: forall a. a -> (JNull -> a) -> Json -> a',
        'caseJsonNull d f j = runFn7 _caseJson f (const d) (const d) (const d) (const d) (const d) j',
        '',
        'caseJsonString :: forall a. a -> (String -> a) -> Json -> a',
        'caseJsonString d f j = runFn7 _caseJson (const d) (const d) (const d) f (const d) (const d) j',
        '',
        'caseJsonObject :: forall a. a -> (Object Json -> a) -> Json -> a',
        'caseJsonObject d f j = runFn7 _caseJson (const d) (const d) (const d) (const d) (const d) f j',
        '',
        'isNull :: Json -> Boolean',
        'isNull = caseJsonNull false (const true)',
        '',
        'isObject :: Json -> Boolean',
        'isObject = caseJsonObject false (const true)',
        '',
        'toString :: Json -> Maybe String',
        'toString = caseJsonString Nothing Just',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(path.join(dir, 'src/Data/Argonaut/Core.js'), OFFICIAL_ARGONAUT_CORE_FFI);

    // Patched Data.Argonaut.Core/foreign.js that tags strings with "patched:".
    fs.writeFileSync(
      path.join(dir, 'patched-ffi/Data.Argonaut.Core.js'),
      OFFICIAL_ARGONAUT_CORE_FFI.replace(
        'else if (typeof j === "string") return isStr(j);',
        'else if (typeof j === "string") return isStr("patched:" + j);',
      ),
    );

    fs.writeFileSync(
      path.join(dir, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Data.Argonaut.Core as J',
        'import Data.Either (Either(..))',
        'import Data.Maybe (Maybe(..))',
        'import Data.Number (nan)',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        'import Foreign.Object as Object',
        '',
        'onlyStr :: J.Json -> Either String String',
        'onlyStr = J.caseJson (const (Left "not-str")) (const (Left "not-str")) (const (Left "not-str")) Right (const (Left "not-str")) (const (Left "not-str"))',
        '',
        'classify :: J.Json -> String',
        'classify = J.caseJson (const "null") (\\b -> "bool:" <> show b) (\\n -> "num:" <> show n) (\\s -> "str:" <> s) (\\_ -> "arr") (\\_ -> "obj")',
        '',
        '-- Nested caseJsonObject + caseJsonString + repeated outer object lookups',
        '-- (regression guard against IIFE flattening variable capture on $j).',
        'decodeNestedRec :: J.Json -> Either String String',
        'decodeNestedRec raw = do',
        '  obj <- J.caseJsonObject (Left "not-obj") Right raw',
        '  tVal <- case Object.lookup "title" obj of',
        '    Nothing -> Left "missing-title"',
        '    Just v -> Right v',
        '  title <- J.caseJsonString (Left "bad-title") Right tVal',
        '  vVal <- case Object.lookup "version" obj of',
        '    Nothing -> Left "missing-version"',
        '    Just v -> Right v',
        '  ver <- J.caseJsonString (Left "bad-version") Right vVal',
        '  pure (title <> ":" <> ver)',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let vals = [ J.jsonNull, J.fromBoolean true, J.fromNumber (-0.0), J.fromNumber nan, J.fromString "hi", J.fromArray [], J.fromObject Object.empty ]',
        '  let recJson = J.fromObject (Object.insert "version" (J.fromString "2") (Object.insert "title" (J.fromString "purjs") Object.empty))',
        '  log (show (map classify vals))',
        '  log (show (map onlyStr [ J.jsonNull, J.fromString "ok", J.fromArray [] ]))',
        '  log (show [ J.isNull J.jsonNull, J.isNull (J.fromArray []), J.isObject (J.fromArray []), J.isObject (J.fromObject Object.empty) ])',
        '  log (show (J.toString (J.fromString "abc")))',
        '  log (show (decodeNestedRec recJson))',
        '',
      ].join('\n'),
    );

    runPurjs(['--main', 'Main', '--output', 'out-std', '-q'], dir);
    const mainJs = fs.readFileSync(path.join(dir, 'out-std/Main/index.js'), 'utf8');
    assert.ok(
      mainJs.includes('Array.isArray') && !mainJs.includes('_caseJson'),
      'Verified Data.Argonaut.Core contract should emit inline Array.isArray/typeof without _caseJson',
    );
    const stdOut = execFileSync(process.execPath, [path.join(dir, 'out-std/Main/main.mjs')], {
      encoding: 'utf8',
    })
      .trim()
      .split('\n');
    assert.equal(stdOut[0], '["null","bool:true","num:0.0","num:NaN","str:hi","arr","obj"]');
    assert.equal(stdOut[1], '[(Left "not-str"),(Right "ok"),(Left "not-str")]');
    assert.equal(stdOut[2], '[true,false,false,true]');
    assert.equal(stdOut[3], '(Just "abc")');
    assert.equal(stdOut[4], '(Right "purjs:2")');

    runPurjs(['--main', 'Main', '--output', 'out-patched', '--ffi', 'patched-ffi', '-q'], dir);
    const patchedOut = execFileSync(
      process.execPath,
      [path.join(dir, 'out-patched/Main/main.mjs')],
      { encoding: 'utf8' },
    )
      .trim()
      .split('\n');
    assert.equal(patchedOut[1], '[(Left "not-str"),(Right "patched:ok"),(Left "not-str")]');
    assert.equal(patchedOut[3], '(Just "patched:abc")');
    assert.equal(patchedOut[4], '(Right "patched:purjs:patched:2")');
  });
});
