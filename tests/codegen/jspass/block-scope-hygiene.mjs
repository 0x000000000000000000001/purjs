import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(fileURLToPath(new URL('../../..', import.meta.url)));
const PURJS_JS = path.join(ROOT, 'bin/purjs.js');

function withRegistryProject(files, fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-hygiene-'));
  try {
    fs.mkdirSync(path.join(dir, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(dir, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: hygienetest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - either',
        '    - maybe',
        '    - strings',
        '    - tuples',
        '',
      ].join('\n'),
    );
    for (const [rel, content] of Object.entries(files)) {
      const full = path.join(dir, rel);
      fs.mkdirSync(path.dirname(full), { recursive: true });
      fs.writeFileSync(full, content);
    }
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

function compileAndCheck(dir, modeFlags, outDir) {
  execFileSync(
    process.execPath,
    [PURJS_JS, '--spago', ...modeFlags, '--main', 'Main', '--output', outDir, '-q'],
    { cwd: dir, encoding: 'utf8' },
  );
  const absOut = path.join(dir, outDir);
  for (const entry of fs.readdirSync(absOut, { withFileTypes: true })) {
    if (!entry.isDirectory()) continue;
    const idx = path.join(absOut, entry.name, 'index.js');
    if (fs.existsSync(idx)) {
      execFileSync(process.execPath, ['--check', idx], { encoding: 'utf8' });
    }
  }
  return execFileSync(process.execPath, [path.join(absOut, 'Main/main.mjs')], {
    encoding: 'utf8',
  }).trim();
}

test('block-wide variable hygiene across LoopClean, IifeSimplify, Peephole, and MaybeDeforest', () => {
  const mainPurs = `module Main where

import Prelude
import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Data.String.Common (joinWith, toLower)
import Data.String.Regex (regex, replace, split)
import Data.String.Regex.Flags (global, noFlags)
import Effect (Effect)
import Effect.Console (log)

newtype TagBox = TagBox Int

data Choice = OptA Int | OptB String | OptC { x :: Int, y :: Number }

foreign import checkIntImpl :: forall a b. (a -> Either a b) -> (b -> Either a b) -> Int -> Either String Int
foreign import checkNumImpl :: forall a b. (a -> Either a b) -> (b -> Either a b) -> Number -> Either String Number
foreign import checkRecImpl :: forall a b. (a -> Either a b) -> (b -> Either a b) -> { k :: String, n :: Int } -> Either String { k :: String, n :: Int }
foreign import checkBoolImpl :: forall a b. (a -> Either a b) -> (b -> Either a b) -> Boolean -> Either String Boolean
foreign import checkChoiceImpl :: forall a b. (a -> Either a b) -> (b -> Either a b) -> Choice -> Either String Choice

checkInt :: Int -> Either String Int
checkInt = checkIntImpl Left Right

checkNum :: Number -> Either String Number
checkNum = checkNumImpl Left Right

checkRec :: { k :: String, n :: Int } -> Either String { k :: String, n :: Int }
checkRec = checkRecImpl Left Right

checkBool :: Boolean -> Either String Boolean
checkBool = checkBoolImpl Left Right

checkChoice :: Choice -> Either String Choice
checkChoice = checkChoiceImpl Left Right

myEither :: forall a b c. Either a b -> (b -> c) -> (a -> c) -> c
myEither (Right b) f _ = f b
myEither (Left a) _ g = g a

stepStr :: String -> String
stepStr "" = ""
stepStr s = myEither (regex "[-_ .\\\\s]+" global) (\\re -> joinWith "" (split re s)) (const s)

transformStr :: String -> String
transformStr "" = ""
transformStr s =
  let
    a = stepStr s
    u = myEither (regex "([A-Z])" global) (\\re -> replace re "_$1" a) (const a)
    l = toLower u
  in
    myEither (regex "^_+" noFlags) (\\re -> replace re "" l) (const l)

stepInt :: Int -> Int
stepInt 0 = 0
stepInt n = myEither (checkInt n) (\\v -> v + 10) (const (n - 1))

transformInt :: Int -> Int
transformInt 0 = 0
transformInt n =
  let
    a = stepInt n
    b = myEither (checkInt (a * 2)) (\\v -> v + 3) (const a)
    c = b + 1
  in
    myEither (checkInt c) (\\v -> v * 2) (const c)

stepNum :: Number -> Number
stepNum x =
  if x == 0.0 then x
  else myEither (checkNum x) (\\v -> v * 2.0) (const x)

transformNum :: Number -> Number
transformNum x =
  if x == 0.0 then x
  else
    let
      a = stepNum x
      b = myEither (checkNum (a + 0.5)) (\\v -> v + 1.0) (const a)
    in
      myEither (checkNum b) (\\v -> v - 0.25) (const b)

stepBool :: Boolean -> Boolean
stepBool false = false
stepBool flag = myEither (checkBool flag) not (const flag)

transformBool :: Boolean -> Boolean
transformBool false = false
transformBool flag =
  let
    a = stepBool flag
    b = myEither (checkBool a) identity (const true)
  in
    myEither (checkBool b) not (const b)

stepRec :: { k :: String, n :: Int } -> { k :: String, n :: Int }
stepRec r =
  if r.n == 0 then r
  else myEither (checkRec r) (\\v -> v { n = v.n + 5 }) (const r)

transformRec :: { k :: String, n :: Int } -> { k :: String, n :: Int }
transformRec r =
  if r.n == 0 then r
  else
    let
      a = stepRec r
      b = myEither (checkRec a) (\\v -> v { k = v.k <> "!" }) (const a)
    in
      myEither (checkRec b) (\\v -> v { n = v.n * 2 }) (const b)

stepChoice :: Choice -> Int
stepChoice (OptA 0) = 0
stepChoice ch = myEither (checkChoice ch) scoreChoice (const (-1))
  where
  scoreChoice (OptA n) = n + 1
  scoreChoice (OptB s) = if s == "" then 0 else 42
  scoreChoice (OptC rec) = rec.x + if rec.y > 0.0 then 10 else 0

transformChoice :: Choice -> TagBox
transformChoice (OptA 0) = TagBox 0
transformChoice ch =
  let
    a = stepChoice ch
    m = case ch of
      OptA k -> Just (k + a)
      OptB _ -> Just a
      OptC r -> if r.x == 0 then Nothing else Just (r.x + a)
    b = case m of
      Just v -> myEither (checkInt v) (\\x -> x + 2) (const v)
      Nothing -> 0
  in
    TagBox (myEither (checkInt b) (\\x -> x + 100) (const b))

-- Also exercise while/TCO entry guard splicing with colliding inner scrutinees.
loopHygiene :: Int -> Int -> Int
loopHygiene 0 acc = acc
loopHygiene n acc =
  let
    step = if n == 0 then 0 else myEither (checkInt n) (\\v -> v + 1) (const 0)
  in
    loopHygiene (n - 1) (acc + step)

main :: Effect Unit
main = do
  log ("[" <> transformStr "" <> "]")
  log (transformStr "HelloWorld")
  log (transformStr "foo-bar Baz")
  log (show (transformInt 0) <> "," <> show (transformInt 5) <> "," <> show (transformInt (-20)))
  log (show (transformNum 0.0) <> "," <> show (1.0 / transformNum (-0.0)) <> "," <> show (transformNum 1.5) <> "," <> show (transformNum (0.0 / 0.0)) <> "," <> show (transformNum (1.0 / 0.0)))
  log (show (transformBool false) <> "," <> show (transformBool true))
  let r1 = transformRec { k: "ok", n: 3 }
  log (r1.k <> ":" <> show r1.n)
  let
    TagBox c0 = transformChoice (OptA 0)
    TagBox c1 = transformChoice (OptA 4)
    TagBox c2 = transformChoice (OptB "hi")
    TagBox c3 = transformChoice (OptC { x: 2, y: 1.0 })
  log (show c0 <> "," <> show c1 <> "," <> show c2 <> "," <> show c3)
  log (show (loopHygiene 4 0))
`;

  const mainJs = [
    'export const checkIntImpl = (left) => (right) => (n) => (n >= 0 ? right(n) : left("neg"));',
    'export const checkNumImpl = (left) => (right) => (x) => (Number.isFinite(x) ? right(x) : left("nonfin"));',
    'export const checkRecImpl = (left) => (right) => (r) => (r.n > 0 ? right(r) : left("zero"));',
    'export const checkBoolImpl = (left) => (right) => (b) => (b ? right(b) : left("false"));',
    'export const checkChoiceImpl = (_left) => (right) => (c) => right(c);',
    '',
  ].join('\n');

  withRegistryProject({ 'src/Main.purs': mainPurs, 'src/Main.js': mainJs }, (dir) => {
    const expected = [
      '[]',
      'hello_world',
      'foobar_baz',
      '0,68,-20',
      '0.0,-Infinity,4.25,NaN,Infinity',
      'false,false',
      'ok!:16',
      '0,111,144,116',
      '14',
    ].join('\n');

    const relOut = compileAndCheck(dir, ['--release'], 'out-rel');
    assert.equal(relOut, expected, 'Release output mismatch');

    const devOut = compileAndCheck(dir, ['--dev'], 'out-dev');
    assert.equal(devOut, expected, '--dev output mismatch');
  });
});

test('JsPass AST unit: LoopClean, Peephole, and IifeSimplify preserve block-wide & arrow-param hygiene', async () => {
  const [JsAst, CoreFn, LoopClean, Peephole, IifeSimplify, Emit, DataMaybe, DataTuple, NEA] =
    await Promise.all([
      import(path.join(ROOT, 'output/Purjs.JsAst/index.js')),
      import(path.join(ROOT, 'output/PureScript.Backend.Optimizer.CoreFn/index.js')),
      import(path.join(ROOT, 'output/Purjs.JsPass.LoopClean/index.js')),
      import(path.join(ROOT, 'output/Purjs.JsPass.Peephole/index.js')),
      import(path.join(ROOT, 'output/Purjs.JsPass.IifeSimplify/index.js')),
      import(path.join(ROOT, 'output/Purjs.Printer.Emit/index.js')),
      import(path.join(ROOT, 'output/Data.Maybe/index.js')),
      import(path.join(ROOT, 'output/Data.Tuple/index.js')),
      import(path.join(ROOT, 'output/Data.Array.NonEmpty/index.js')),
    ]);

  const modMap = Emit.buildModVarMap([]);
  const emit = (stmts) => stmts.map((s) => Emit.printStmtWith(modMap)(0)(s)).join('\n');
  const id = (s) => JsAst.JsGenIdent.create(s);
  const v = (s) => JsAst.JsVar.create(CoreFn.Qualified.create(DataMaybe.Nothing.value)(id(s)));
  const mkConst = (name, e) =>
    JsAst.JsConst.create(NEA.singleton(DataTuple.Tuple.create(id(name))(e)));
  const mkLet = (name, mb) =>
    JsAst.JsLet.create(NEA.singleton(DataTuple.Tuple.create(id(name))(mb)));
  const mkRet = (e) => JsAst.JsReturn.create(DataMaybe.Just.create(e));
  const add = (a, b) => JsAst.JsBinary.create(JsAst.JsAdd.value)(a)(b);
  const eq = (a, b) => JsAst.JsBinary.create(JsAst.JsEq.value)(a)(b);
  const assign = (name, e) => JsAst.JsExprStmt.create(JsAst.JsAssign.create(v(name))(e));
  const evalFn = (stmts, call) => new Function(`${emit(stmts)}\nreturn ${call};`)();

  // 1. LoopClean known-guard branch splice collides with a later `const $0` in the same block.
  const lcGuard = [
    mkConst(
      'f',
      JsAst.JsArrow.create([id('x')])([
        JsAst.JsIf.create(eq(v('x'), JsAst.JsInt.create(0)))([mkRet(JsAst.JsInt.create(0))])([]),
        mkLet('a', DataMaybe.Nothing.value),
        JsAst.JsIf.create(eq(v('x'), JsAst.JsInt.create(0)))([assign('a', JsAst.JsInt.create(0))])([
          mkConst('$0', add(v('x'), JsAst.JsInt.create(10))),
          assign('a', v('$0')),
        ]),
        mkConst('$0', add(v('a'), JsAst.JsInt.create(100))),
        mkRet(v('$0')),
      ]),
    ),
  ];
  assert.equal(evalFn(LoopClean.run(lcGuard), '[f(0), f(5)]').join(','), '0,115');

  // 2. LoopClean while-entry guard splice collides with a later `const $0` in the loop body.
  const lcWhile = [
    mkConst(
      'g',
      JsAst.JsArrow.create([id('c')])([
        mkLet('out', DataMaybe.Just.create(JsAst.JsInt.create(0))),
        JsAst.JsWhile.create(v('c'))([
          JsAst.JsIf.create(v('c'))([
            mkConst('$0', JsAst.JsInt.create(7)),
            assign('out', add(v('out'), v('$0'))),
          ])([]),
          mkConst('$0', JsAst.JsInt.create(3)),
          assign('out', add(v('out'), v('$0'))),
          JsAst.JsBreak.value,
        ]),
        mkRet(v('out')),
      ]),
    ),
  ];
  assert.equal(evalFn(LoopClean.run(lcWhile), '[g(false), g(true)]').join(','), '0,10');

  // 3. Peephole constant-if splice (`if (true)` and `if (false) ... else ...`) collides with sibling `const $0`.
  const phAst = [
    mkConst(
      'h',
      JsAst.JsArrow.create([id('n')])([
        mkLet('acc', DataMaybe.Just.create(v('n'))),
        JsAst.JsIf.create(JsAst.JsBool.create(true))([
          mkConst('$0', JsAst.JsInt.create(10)),
          assign('acc', add(v('acc'), v('$0'))),
        ])([]),
        JsAst.JsIf.create(JsAst.JsBool.create(false))([])([
          mkConst('$0', JsAst.JsInt.create(20)),
          assign('acc', add(v('acc'), v('$0'))),
        ]),
        mkConst('$0', JsAst.JsInt.create(30)),
        mkRet(add(v('acc'), v('$0'))),
      ]),
    ),
  ];
  assert.equal(evalFn(Peephole.run(phAst), 'h(5)'), 65);

  // 4. IifeSimplify flattening into an arrow whose unused parameter shares a name with an IIFE `const`.
  const iifeParamAst = [
    mkConst(
      'k',
      JsAst.JsArrow.create([id('p')])([
        mkRet(
          JsAst.JsCall.create(
            JsAst.JsArrow.create([])([mkConst('p', JsAst.JsInt.create(42)), mkRet(v('p'))]),
          )([]),
        ),
      ]),
    ),
  ];
  assert.equal(evalFn(IifeSimplify.runFinal(iifeParamAst), 'k(999)'), 42);
});
