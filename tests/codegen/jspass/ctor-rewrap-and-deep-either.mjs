import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(fileURLToPath(new URL('../../..', import.meta.url)));
const PURJS_JS = path.join(ROOT, 'bin/purjs.js');

function withTempDir(fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-wave3d-'));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test('Wave 3d passes (CtorRewrap, deep EitherUnbox, EtaLift, Show record spec, Ternary scalarize) preserve multi-type semantics', () => {
  withTempDir((tmp) => {
    fs.mkdirSync(path.join(tmp, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(tmp, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(tmp, 'spago.lock'));
    fs.writeFileSync(
      path.join(tmp, 'spago.yaml'),
      [
        'package:',
        '  name: wave3dtest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - maybe',
        '    - either',
        '    - arrays',
        '    - tuples',
        '    - numbers',
        '    - newtype',
        '    - partial',
        '    - record',
        'workspace:',
        '  packageSet:',
        '    registry: 77.10.1',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Helper.purs'),
      [
        'module Helper where',
        '',
        'import Prelude',
        'import Data.Either (Either(..))',
        '',
        'foreign import opaqueBoxedCall :: forall a b. (a -> Either String b) -> a -> Either String b',
        '',
        '-- Small exported HOF that NonRecInline should inline across modules',
        'withTagged :: forall a b. String -> (a -> Either String b) -> a -> Either String b',
        'withTagged tag f x = case f x of',
        '  Left e -> Left (tag <> ":" <> e)',
        '  Right v -> Right v',
        '',
      ].join('\n'),
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Helper.js'),
      'export const opaqueBoxedCall = (f) => (x) => f(x);\n',
    );
    fs.writeFileSync(
      path.join(tmp, 'src/Main.purs'),
      [
        'module Main where',
        '',
        'import Prelude',
        'import Data.Either (Either(..))',
        'import Data.Maybe (Maybe(..), maybe)',
        'import Data.Newtype (class Newtype)',
        'import Data.Number (infinity, isNaN, nan)',
        'import Data.Tuple (Tuple(..))',
        'import Effect (Effect)',
        'import Effect.Console (log)',
        'import Helper (opaqueBoxedCall, withTagged)',
        'import Partial.Unsafe (unsafeCrashWith)',
        '',
        'newtype Tag = Tag String',
        'derive instance Newtype Tag _',
        'derive newtype instance Show Tag',
        '',
        '-- 1. CtorRewrap: Just/Left/Right identity clone elimination across types',
        'rewrapJust :: forall a. Maybe a -> Maybe a',
        'rewrapJust = case _ of',
        '  Nothing -> Nothing',
        '  Just x -> Just x',
        '',
        'rewrapNested :: forall a b. Maybe (Either a b) -> Maybe (Either a b)',
        'rewrapNested = case _ of',
        '  Nothing -> Nothing',
        '  Just (Left e) -> Just (Left e)',
        '  Just (Right v) -> Just (Right v)',
        '',
        '-- 2. Deep EitherUnbox with multi-arg curried callback factory + boxed HOF tail fallback',
        'data Tree a = Leaf a | Pair (Tree a) (Tree a) | Opaque a',
        '',
        'decodeLeaf :: String -> Int -> Int -> Either String Int',
        'decodeLeaf prefix bias n =',
        '  if n < 0 then Left (prefix <> show n)',
        '  else Right (n + bias)',
        '',
        'decodeTree :: forall a. (Int -> Either String a) -> Tree Int -> Either String (Array a)',
        'decodeTree dec = case _ of',
        '  Leaf n -> map pure (withTagged "leaf" dec n)',
        '  Pair l r -> do',
        '    let sub = decodeTree dec',
        '    a <- sub l',
        '    b <- sub r',
        '    pure (a <> b)',
        '  Opaque n -> map pure (opaqueBoxedCall dec n)',
        '',
        'runWithFactory :: forall a. (Int -> Int -> Either String a) -> Int -> Tree Int -> Either String (Array a)',
        'runWithFactory factory bias t = decodeTree (factory bias) t',
        '',
        'runFactoryDemo :: String -> Int -> Tree Int -> Either String (Array Int)',
        'runFactoryDemo prefix bias t = runWithFactory (decodeLeaf prefix) bias t',
        '',
        '-- 3. EtaLift: StateT-style branch returning \\s -> Either Err (Tuple a s)',
        'data Op = AddOp Int | ScaleOp Number | LabelOp String | FlagOp Boolean | SubOp Op Op',
        '',
        'type St = { sum :: Int, scale :: Number, label :: String, ok :: Boolean }',
        '',
        'evalOp :: Int -> Op -> St -> Either String (Tuple Int St)',
        'evalOp limit = case _ of',
        '  AddOp k -> \\st ->',
        '    let n = st.sum + k',
        '    in if n > limit then Left "overflow" else Right (Tuple n (st { sum = n }))',
        '  ScaleOp f -> \\st -> Right (Tuple st.sum (st { scale = st.scale * f }))',
        '  LabelOp s -> \\st -> Right (Tuple st.sum (st { label = st.label <> s }))',
        '  FlagOp b -> \\st -> Right (Tuple st.sum (st { ok = st.ok && b }))',
        '  SubOp a b -> \\st -> case evalOp limit a st of',
        '    Left e -> Left e',
        '    Right (Tuple x st1) -> case evalOp limit b st1 of',
        '      Left e -> Left e',
        '      Right (Tuple y st2) -> Right (Tuple (x + y) st2)',
        '',
        '-- 4. Ternary record scalarization (must remain lazy on untouched branch)',
        'type Info = { flag :: Boolean, count :: Int, tag :: String }',
        '',
        'readInfo :: Maybe Info -> String',
        'readInfo mb =',
        '  let',
        '    info = case mb of',
        '      Nothing -> { flag: false, count: 0, tag: "none" }',
        '      Just r -> r',
        '  in if info.flag then info.tag <> ":" <> show info.count else "off:" <> info.tag',
        '',
        'lazyTernaryCheck :: Boolean -> Int',
        'lazyTernaryCheck cond =',
        '  let',
        '    rec = if cond then { a: 7, b: "ok" } else unsafeCrashWith "must not evaluate"',
        '  in rec.a',
        '',
        '-- 5. Recursive local fn inside expression must NOT be substituted by IifeSimplify',
        'localRecCount :: Int -> Int',
        'localRecCount n =',
        '  let',
        '    go i acc = if i <= 0 then acc else go (i - 1) (acc + i)',
        '  in go n 0',
        '',
        '-- 6. Closed record Show specialization + string concat folding across multi-types & IEEE-754',
        'showMixedRecord :: Int -> Number -> String -> Boolean -> Tag -> String',
        'showMixedRecord i n s b t = show { a: i, b: n, c: s, d: b, e: t }',
        '',
        'main :: Effect Unit',
        'main = do',
        '  let r1 = rewrapJust (Just { x: 1, y: -0.0 })',
        '  let r2 = rewrapJust (Just nan)',
        '  let r3 = rewrapNested (Just (Left "err" :: Either String String))',
        '  let r4 = rewrapNested (Just (Right "ok" :: Either String String))',
        '  log $ "rewrap:" <> show (maybe (-1) _.x r1) <> "," <> show (maybe false isNaN r2)',
        '  log $ "nested:" <> show r3 <> "," <> show r4',
        '  let treeOk = Pair (Leaf 3) (Opaque 4)',
        '  let treeBad = Pair (Leaf 3) (Leaf (-2))',
        '  log $ "treeOk:" <> show (runFactoryDemo "p" 10 treeOk)',
        '  log $ "treeBad:" <> show (runFactoryDemo "p" 10 treeBad)',
        '  let st0 = { sum: 1, scale: 2.0, label: "a", ok: true }',
        '  let prog = SubOp (SubOp (AddOp 5) (ScaleOp (-0.5))) (SubOp (LabelOp "b") (FlagOp false))',
        '  log $ "op:" <> show (evalOp 100 prog st0)',
        '  log $ "opOver:" <> show (evalOp 3 (AddOp 5) st0)',
        '  log $ "info:" <> readInfo Nothing <> "|" <> readInfo (Just { flag: true, count: 9, tag: "hi" })',
        '  log $ "lazy:" <> show (lazyTernaryCheck true) <> ",rec:" <> show (localRecCount 10)',
        '  log $ "show:" <> showMixedRecord 42 (-0.0) "hi" true (Tag "T")',
        '  log $ "showNan:" <> showMixedRecord (-1) nan "" false (Tag "N") <> "|" <> showMixedRecord 0 infinity "x" true (Tag "I")',
        '',
      ].join('\n'),
    );

    const expectedLines = [
      'rewrap:1,true',
      'nested:(Just (Left "err")),(Just (Right "ok"))',
      'treeOk:(Right [13,14])',
      'treeBad:(Left "leaf:p-2")',
      'op:(Right (Tuple 24 { label: "ab", ok: false, scale: -1.0, sum: 6 }))',
      'opOver:(Left "overflow")',
      'info:off:none|hi:9',
      'lazy:7,rec:55',
      'show:{ a: 42, b: 0.0, c: "hi", d: true, e: "T" }',
      'showNan:{ a: -1, b: NaN, c: "", d: false, e: "N" }|{ a: 0, b: Infinity, c: "x", d: true, e: "I" }',
    ];

    // Library-mode build (without --main) keeps exported helpers (runFactoryDemo,
    // runWithFactory, decodeLeaf) alive so deep EitherUnbox on curried callback
    // factories is directly verified alongside EtaLift and Show specialization.
    const libOutDir = path.join(tmp, 'out-lib');
    execFileSync(process.execPath, [PURJS_JS, '--spago', '--no-cache', '--output', libOutDir], {
      cwd: tmp,
      stdio: 'pipe',
    });

    const libMainJs = fs.readFileSync(path.join(libOutDir, 'Main/index.js'), 'utf8');
    // Verify Show record dictionary chain was specialized away
    assert.ok(
      !libMainJs.includes('showRecordFieldsCons'),
      'expected Data.Show.showRecordFieldsCons to be specialized away for closed record',
    );
    // Verify EtaLift lifted evalOp to 3-arg uncurried function (limit, op, state)
    assert.match(
      libMainJs,
      /const evalOp\$u = \([^,]+, [^,]+, [^,)]+\) =>/,
      'expected EtaLift to lift evalOp to 3-arg uncurried form',
    );
    // Verify deep EitherUnbox generated $r companions for curried callback factory
    assert.match(
      libMainJs,
      /const decodeLeaf\$u\$r =/,
      'expected EitherUnbox $r companion for decodeLeaf',
    );
    assert.match(
      libMainJs,
      /const decodeTree\$u\$r =/,
      'expected EitherUnbox $r companion for decodeTree',
    );

    const libStdout = execFileSync(process.execPath, [path.join(libOutDir, 'Main/main.mjs')], {
      cwd: tmp,
      encoding: 'utf8',
    }).trim();
    assert.deepEqual(libStdout.split('\n'), expectedLines);

    // Whole-program --main build (with Purlog.Demand) must preserve identical
    // runtime semantics and key codegen specializations.
    const mainOutDir = path.join(tmp, 'out-main');
    execFileSync(
      process.execPath,
      [PURJS_JS, '--spago', '--no-cache', '--main', 'Main', '--output', mainOutDir],
      { cwd: tmp, stdio: 'pipe' },
    );
    const mainJs = fs.readFileSync(path.join(mainOutDir, 'Main/index.js'), 'utf8');
    assert.ok(
      !mainJs.includes('showRecordFieldsCons'),
      'expected Data.Show.showRecordFieldsCons to be specialized away with --main',
    );
    assert.match(
      mainJs,
      /const evalOp\$u = \([^,]+, [^,]+, [^,)]+\) =>/,
      'expected EtaLift to lift evalOp to 3-arg uncurried form with --main',
    );
    assert.match(
      mainJs,
      /const decodeTree\$u\$r =/,
      'expected EitherUnbox $r companion for decodeTree with --main',
    );
    const mainStdout = execFileSync(process.execPath, [path.join(mainOutDir, 'Main/main.mjs')], {
      cwd: tmp,
      encoding: 'utf8',
    }).trim();
    assert.deepEqual(mainStdout.split('\n'), expectedLines);
  });
});
