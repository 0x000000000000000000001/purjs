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
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'purjs-rel-sound-'));
  try {
    fs.mkdirSync(path.join(dir, 'src'), { recursive: true });
    fs.symlinkSync(path.join(ROOT, '.spago'), path.join(dir, '.spago'));
    fs.copyFileSync(path.join(ROOT, 'spago.lock'), path.join(dir, 'spago.lock'));
    fs.writeFileSync(
      path.join(dir, 'spago.yaml'),
      [
        'package:',
        '  name: relsoundtest',
        '  dependencies:',
        '    - prelude',
        '    - effect',
        '    - console',
        '    - arrays',
        '    - either',
        '    - foldable-traversable',
        '    - lists',
        '    - maybe',
        '    - newtype',
        '    - numbers',
        '    - refs',
        '    - strings',
        '    - tuples',
        '    - unfoldable',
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
    [PURJS_JS, '--spago', '--no-cache', ...modeFlags, '--main', 'Main', '--output', outDir, '-q'],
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

test('Release passes (ProductDeforest.Ternary, ThunkSink, EitherUnbox) preserve multi-type soundness', () => {
  const helperPurs = `module Helper where

import Data.Either (Either)

foreign import opaqueDecode :: forall a b. (a -> Either String b) -> a -> Either String b
`;

  const helperJs = `export const opaqueDecode = (f) => (x) => f(x);\n`;

  const mainPurs = `module Main where

import Prelude
import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (all)
import Data.List (List(..))
import Data.Maybe (Maybe(..))
import Data.Newtype (class Newtype)
import Data.Number (infinity, isNaN, nan)
import Data.Tuple (Tuple(..))
import Data.Unfoldable (unfoldr)
import Effect (Effect)
import Effect.Console (log)
import Effect.Ref as Ref
import Effect.Unsafe (unsafePerformEffect)
import Helper (opaqueDecode)

newtype Label = Label String

derive instance Newtype Label _
derive newtype instance Eq Label
derive newtype instance Show Label

-- 1. ProductDeforest.Ternary + MaybeDeforest.ScalarSplit across Int, Number, String, Boolean, Record, newtype
stepInt :: Int -> Maybe (Tuple Int Int)
stepInt n = if n >= 6 then Nothing else Just (Tuple n (n + 1))

stepNumRec :: Int -> Maybe (Tuple { tag :: Label, val :: Number, ok :: Boolean } Int)
stepNumRec n
  | n >= 3 = Nothing
  | n == 0 = Just (Tuple { tag: Label "neg0", val: -0.0, ok: true } 1)
  | n == 1 = Just (Tuple { tag: Label "nan", val: nan, ok: false } 2)
  | otherwise = Just (Tuple { tag: Label "inf", val: infinity, ok: true } 3)

chainedScalarSplit :: Boolean -> Boolean -> Int -> String
chainedScalarSplit c1 c2 n =
  let
    m1 = if c1 then Nothing else Just { a: n, b: "first" }
    m2 = if c2 then m1 else Just { a: n + 10, b: "second" }
  in
    case m2 of
      Nothing -> "empty"
      Just r -> r.b <> ":" <> show r.a

-- 2. ThunkSink lexical scoping: top-level curried helper shadowed by params and nested if/case locals
combinePair :: Int -> Int -> Int
combinePair a b = a * 100 + b

shadowedByParam :: (Int -> Int) -> Boolean -> Int -> Int
shadowedByParam combinePair cond x =
  if cond then combinePair x else combinePair (x + 1)

shadowedInBranches :: Maybe { key :: Int, val :: String } -> Int -> Array Int -> Boolean
shadowedInBranches mb target ks = case mb of
  Nothing -> all (\\k -> k /= target) ks
  Just { key: k1, val: v } ->
    let
      isBetween k2 = k1 < k2 && k2 < target
    in
      k1 < target && all (not <<< isBetween) ks && v /= ""

-- 3. EitherUnbox callback consistency & loop return-accumulator preservation
-- Tag 0 (NodeVar) intentionally collides with Left tag 0 if unboxed Right ever leaks into a boxed check.
data Raw
  = RawVar String
  | RawInt Int
  | RawNum Number
  | RawBool Boolean
  | RawArr (Array Raw)
  | RawObj (Array (Tuple String Raw))

data Node
  = NodeVar { name :: String, tag :: Label }
  | NodeInt Int
  | NodeNum Number
  | NodeBool Boolean
  | NodeArr (Array Node)
  | NodeObj (Array (Tuple String Node))

data Lit a
  = LitArr (Array a)
  | LitObj (Array (Tuple String a))

decodeRawArr :: Raw -> Either String (Array Raw)
decodeRawArr = case _ of
  RawArr xs -> Right xs
  _ -> Left "expected array"

decodeRawObj :: Raw -> Either String (Array (Tuple String Raw))
decodeRawObj = case _ of
  RawObj xs -> Right xs
  _ -> Left "expected object"

-- Loop with mutable return accumulator (mirrors CoreFn.Json.decodeArrayPS)
decodeArrayLoop :: forall a b. (a -> Either String b) -> Array a -> Either String (Array b)
decodeArrayLoop dec arr = unsafePerformEffect do
  out <- Ref.new []
  idx <- Ref.new 0
  done <- Ref.new false
  res <- Ref.new (Left "uninit")
  let len = Array.length arr
  let
    loop = do
      d <- Ref.read done
      if d then pure unit
      else do
        i <- Ref.read idx
        if i == len then do
          xs <- Ref.read out
          Ref.write (Right xs) res
          Ref.write true done
        else case Array.index arr i of
          Nothing -> do
            Ref.write (Left "oob") res
            Ref.write true done
          Just el -> case dec el of
            Left err -> do
              Ref.write (Left ("@" <> show i <> ":" <> err)) res
              Ref.write true done
            Right v -> do
              Ref.modify_ (\\xs -> Array.snoc xs v) out
              Ref.write (i + 1) idx
              loop
  loop
  Ref.read res

-- Polymorphic HOF where callback is used inside a ternary/case Either bind and inside a nested lambda
decodeLit :: forall a. (Raw -> Either String a) -> Raw -> Either String (Lit a)
decodeLit dec raw = case raw of
  RawArr _ ->
    let
      r = case decodeRawArr raw of
        Left e -> Left e
        Right xs -> decodeArrayLoop dec xs
    in
      case r of
        Left e -> Left ("arr:" <> e)
        Right xs -> Right (LitArr xs)
  RawObj _ ->
    let
      r = case decodeRawObj raw of
        Left e -> Left e
        Right pairs ->
          decodeArrayLoop
            (\\(Tuple k v) -> case dec v of
              Left e -> Left (k <> ":" <> e)
              Right dv -> Right (Tuple k dv)
            )
            pairs
    in
      case r of
        Left e -> Left ("obj:" <> e)
        Right pairs -> Right (LitObj pairs)
  _ -> Left "not lit"

decodeNode :: Raw -> Either String Node
decodeNode = case _ of
  RawVar s -> Right (NodeVar { name: s, tag: Label ("v:" <> s) })
  RawInt n -> Right (NodeInt n)
  RawNum x -> Right (NodeNum x)
  RawBool b -> Right (NodeBool b)
  raw@(RawArr _) -> case decodeLit decodeNode raw of
    Left e -> Left e
    Right (LitArr xs) -> Right (NodeArr xs)
    Right _ -> Left "unexpected"
  raw@(RawObj _) -> case decodeLit decodeNode raw of
    Left e -> Left e
    Right (LitObj ps) -> Right (NodeObj ps)
    Right _ -> Left "unexpected"

-- Multi-callback HOF where one callback is eligible and the second is passed to opaque FFI
decodeBoth
  :: forall a b
   . (Raw -> Either String a)
  -> (Raw -> Either String b)
  -> Raw
  -> Raw
  -> Either String (Tuple a b)
decodeBoth f g x y = case f x of
  Left e -> Left e
  Right a -> case opaqueDecode g y of
    Left e -> Left e
    Right b -> Right (Tuple a b)

renderNode :: Node -> String
renderNode = case _ of
  NodeVar r -> "Var(" <> r.name <> "," <> show r.tag <> ")"
  NodeInt n -> "Int(" <> show n <> ")"
  NodeNum x -> "Num(" <> (if isNaN x then "NaN" else if x == 0.0 && 1.0 / x < 0.0 then "-0" else show x) <> ")"
  NodeBool b -> "Bool(" <> show b <> ")"
  NodeArr xs -> "Arr[" <> Array.intercalate "," (map renderNode xs) <> "]"
  NodeObj ps -> "Obj{" <> Array.intercalate "," (map (\\(Tuple k v) -> k <> "=" <> renderNode v) ps) <> "}"

main :: Effect Unit
main = do
  let listRes :: List Int
      listRes = unfoldr stepInt 0
  log $ "unfoldInt:" <> show (Array.fromFoldable listRes)
  let recArr :: Array { tag :: Label, val :: Number, ok :: Boolean }
      recArr = unfoldr stepNumRec 0
  log $ "unfoldRec:" <> Array.intercalate "|" (map (\\r -> show r.tag <> ":" <> (if isNaN r.val then "NaN" else if r.val == 0.0 && 1.0 / r.val < 0.0 then "-0" else show r.val) <> ":" <> show r.ok) recArr)
  log $ "chain:" <> chainedScalarSplit true true 5 <> "," <> chainedScalarSplit false true 5 <> "," <> chainedScalarSplit true false 5

  -- Exercise ThunkSink with earlier closure + later curried wrapper in same do-block
  let checkShadow = shadowedInBranches (Just { key: 2, val: "ok" }) 5 [1, 2, 5, 8]
  let checkShadowFalse = shadowedInBranches (Just { key: 2, val: "ok" }) 5 [1, 3, 5]
  let laterHelper a b = combinePair a b + 1
  log $ "shadow:" <> show (shadowedByParam (_ + 10) true 4) <> "," <> show (shadowedByParam (_ * 3) false 4) <> "," <> show checkShadow <> "," <> show checkShadowFalse <> "," <> show (laterHelper 2 3)

  -- Exercise EitherUnbox on tag-0 NodeVar inside ObjectLiteral and ArrayLiteral + IEEE-754 + multi-cb
  let sample = RawObj
        [ Tuple "head" (RawVar "x")
        , Tuple "tail" (RawArr [ RawVar "xs", RawInt (-7), RawNum (-0.0), RawNum nan, RawNum infinity, RawBool true ])
        ]
  case decodeNode sample of
    Left e -> log $ "decodeErr:" <> e
    Right n -> log $ "decodeOk:" <> renderNode n
  case decodeBoth decodeNode decodeNode (RawVar "a") (RawInt 9) of
    Left e -> log $ "bothErr:" <> e
    Right (Tuple a b) -> log $ "bothOk:" <> renderNode a <> "+" <> renderNode b
`;

  const expected = [
    'unfoldInt:[0,1,2,3,4,5]',
    'unfoldRec:"neg0":-0:true|"nan":NaN:false|"inf":Infinity:true',
    'chain:empty,first:5,second:15',
    'shadow:14,15,true,false,204',
    'decodeOk:Obj{head=Var(x,"v:x"),tail=Arr[Var(xs,"v:xs"),Int(-7),Num(-0),Num(NaN),Num(Infinity),Bool(true)]}',
    'bothOk:Var(a,"v:a")+Int(9)',
  ].join('\n');

  withRegistryProject(
    {
      'src/Helper.purs': helperPurs,
      'src/Helper.js': helperJs,
      'src/Main.purs': mainPurs,
    },
    (dir) => {
      const relOut = compileAndCheck(dir, ['--release'], 'out-rel');
      assert.equal(relOut, expected, 'Release output mismatch');

      const devOut = compileAndCheck(dir, ['--dev'], 'out-dev');
      assert.equal(devOut, expected, '--dev output mismatch');
    },
  );
});

test('JsPass AST unit: ProductDeforest.Ternary, ThunkSink, and EitherUnbox soundness invariants', async () => {
  const [JsAst, CoreFn, ProductDeforest, ThunkSink, EitherUnbox, Emit, DataMaybe, DataTuple, NEA] =
    await Promise.all([
      import(path.join(ROOT, 'output/Purjs.JsAst/index.js')),
      import(path.join(ROOT, 'output/PureScript.Backend.Optimizer.CoreFn/index.js')),
      import(path.join(ROOT, 'output/Purjs.JsPass.ProductDeforest/index.js')),
      import(path.join(ROOT, 'output/Purjs.JsPass.ThunkSink/index.js')),
      import(path.join(ROOT, 'output/Purjs.JsPass.EitherUnbox/index.js')),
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
  const call = (fn, args) => JsAst.JsCall.create(fn)(args.map((a) => JsAst.JsArrayVal.create(a)));
  const prop = (e, k) => JsAst.JsProp.create(e)(k);
  const obj = (entries) =>
    JsAst.JsObject.create(entries.map(([k, e]) => JsAst.JsObjProp.create(k)(e)));
  const add = (a, b) => JsAst.JsBinary.create(JsAst.JsAdd.value)(a)(b);
  const eq = (a, b) => JsAst.JsBinary.create(JsAst.JsEq.value)(a)(b);
  const assign = (name, e) => JsAst.JsExprStmt.create(JsAst.JsAssign.create(v(name))(e));
  const evalFn = (stmts, expr) => {
    const code = `const $runtime = { $Left: class $Left { constructor(v) { this.v = v; } }, fail() { throw new Error("fail"); } };\n${emit(stmts)}\nreturn ${expr};`;
    return new Function(code)();
  };

  // 1. ProductDeforest.Ternary: literal undefined/null alt and dynamic nullish alt must not crash.
  const prodAst = [
    mkConst(
      'scalarUndef',
      JsAst.JsArrow.create([id('ok'), id('x')])([
        mkConst(
          'pair',
          JsAst.JsTernary.create(v('ok'))(JsAst.JsUndefined.value)(
            obj([
              ['_1', v('x')],
              ['_2', add(v('x'), JsAst.JsInt.create(1))],
            ]),
          ),
        ),
        JsAst.JsIf.create(v('ok'))([mkRet(JsAst.JsInt.create(-1))])([]),
        mkRet(add(prop(v('pair'), '_1'), prop(v('pair'), '_2'))),
      ]),
    ),
    mkConst(
      'scalarDynAlt',
      JsAst.JsArrow.create([id('useAlt'), id('alt')])([
        mkConst(
          'rec',
          JsAst.JsTernary.create(v('useAlt'))(v('alt'))(
            obj([
              ['a', JsAst.JsInt.create(10)],
              ['b', JsAst.JsInt.create(20)],
            ]),
          ),
        ),
        JsAst.JsIf.create(
          JsAst.JsBinary.create(JsAst.JsAnd.value)(v('useAlt'))(
            eq(v('alt'), JsAst.JsUndefined.value),
          ),
        )([mkRet(JsAst.JsInt.create(0))])([]),
        mkRet(add(prop(v('rec'), 'a'), prop(v('rec'), 'b'))),
      ]),
    ),
  ];
  const prodRes = evalFn(
    ProductDeforest.run(prodAst),
    '[scalarUndef(true, 5), scalarUndef(false, 5), scalarDynAlt(true, undefined), scalarDynAlt(true, { a: 3, b: 4 }), scalarDynAlt(false, undefined)]',
  );
  assert.deepEqual(prodRes, [-1, 11, 0, 7, 30]);

  // 2. ThunkSink: top-level wrapper shadowed by parameter and outer wrapper shadowed in inner else.
  const thunkAst = [
    mkConst('w$u', JsAst.JsArrow.create([id('a'), id('b')])([mkRet(add(v('a'), v('b')))])),
    mkConst(
      'w',
      JsAst.JsArrow.create([id('a')])([
        mkRet(JsAst.JsArrow.create([id('b')])([mkRet(call(v('w$u'), [v('a'), v('b')]))])),
      ]),
    ),
    mkConst(
      'paramShadow',
      JsAst.JsArrow.create([id('w'), id('c')])([
        JsAst.JsIf.create(v('c'))([mkRet(call(v('w'), [JsAst.JsInt.create(7)]))])([
          mkRet(call(v('w'), [JsAst.JsInt.create(9)])),
        ]),
      ]),
    ),
    mkConst(
      'blockShadow',
      JsAst.JsArrow.create([id('flag')])([
        mkConst(
          'inner',
          JsAst.JsArrow.create([id('x')])([
            JsAst.JsIf.create(v('flag'))([mkRet(JsAst.JsInt.create(0))])([
              mkConst(
                '$50',
                JsAst.JsArrow.create([id('k')])([mkRet(add(v('k'), JsAst.JsInt.create(100)))]),
              ),
              mkRet(call(v('$50'), [v('x')])),
            ]),
          ]),
        ),
        mkConst('$50$u', JsAst.JsArrow.create([id('a'), id('b')])([mkRet(add(v('a'), v('b')))])),
        mkConst(
          '$50',
          JsAst.JsArrow.create([id('a')])([
            mkRet(JsAst.JsArrow.create([id('b')])([mkRet(call(v('$50$u'), [v('a'), v('b')]))])),
          ]),
        ),
        mkRet(
          add(
            call(v('inner'), [JsAst.JsInt.create(5)]),
            call(call(v('$50'), [JsAst.JsInt.create(1)]), [JsAst.JsInt.create(2)]),
          ),
        ),
      ]),
    ),
  ];
  const thunkRes = evalFn(
    ThunkSink.run(thunkAst),
    '[paramShadow((n) => n * 2, true), blockShadow(false)]',
  );
  assert.deepEqual(thunkRes, [14, 108]);

  // 3. EitherUnbox: callback used inside ternary const RHS must stay boxed; retAccum must unbox.
  const leftTag = JsAst.JsComment.create('Left')(JsAst.JsInt.create(0));
  const rightTag = JsAst.JsComment.create('Right')(JsAst.JsInt.create(1));
  const mkLeft = (e) =>
    obj([
      ['tag', leftTag],
      ['_1', e],
    ]);
  const mkRight = (e) =>
    obj([
      ['tag', rightTag],
      ['_1', e],
    ]);
  const eitherAst = [
    mkConst(
      'runLoop',
      JsAst.JsArrow.create([id('dec'), id('x')])([
        mkLet('res', DataMaybe.Just.create(JsAst.JsUndefined.value)),
        mkLet('con', DataMaybe.Just.create(JsAst.JsBool.create(true))),
        JsAst.JsWhile.create(v('con'))([
          assign('con', JsAst.JsBool.create(false)),
          mkConst('$0', call(v('dec'), [v('x')])),
          JsAst.JsIf.create(eq(prop(v('$0'), 'tag'), leftTag))([
            assign('res', mkLeft(prop(v('$0'), '_1'))),
            JsAst.JsContinue.value,
          ])([]),
          assign('res', mkRight(prop(v('$0'), '_1'))),
        ]),
        mkRet(v('res')),
      ]),
    ),
    mkConst(
      'ternaryCb',
      JsAst.JsArrow.create([id('dec'), id('flag'), id('x')])([
        mkConst(
          '$r',
          JsAst.JsTernary.create(v('flag'))(mkLeft(JsAst.JsString.create('bad')))(
            call(v('runLoop'), [v('dec'), v('x')]),
          ),
        ),
        JsAst.JsIf.create(eq(prop(v('$r'), 'tag'), leftTag))([mkRet(v('$r'))])([]),
        JsAst.JsIf.create(eq(prop(v('$r'), 'tag'), rightTag))([
          mkRet(mkRight(prop(v('$r'), '_1'))),
        ])([]),
        JsAst.JsExprStmt.create(JsAst.JsRuntimeCall.create('fail')([])),
      ]),
    ),
    mkConst(
      'caller',
      JsAst.JsArrow.create([id('x')])([
        mkConst(
          '$t',
          call(v('ternaryCb'), [
            JsAst.JsArrow.create([id('n')])([
              mkRet(
                mkRight(
                  obj([
                    ['tag', JsAst.JsInt.create(0)],
                    ['_1', v('n')],
                  ]),
                ),
              ),
            ]),
            JsAst.JsBool.create(false),
            v('x'),
          ]),
        ),
        JsAst.JsIf.create(eq(prop(v('$t'), 'tag'), leftTag))([mkRet(v('$t'))])([]),
        mkRet(mkRight(prop(v('$t'), '_1'))),
      ]),
    ),
  ];
  const eitherOut = EitherUnbox.run(eitherAst);
  const eitherJs = emit(eitherOut);
  assert.match(eitherJs, /const runLoop\$r =/, 'expected runLoop$r companion');
  const eitherRes = evalFn(eitherOut, 'caller(42)');
  assert.deepEqual(eitherRes, { tag: 1, _1: { tag: 0, _1: 42 } });
});
