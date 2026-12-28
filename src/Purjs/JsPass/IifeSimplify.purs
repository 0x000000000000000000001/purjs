-- | IIFE simplification and block flattening:
-- | 1. Expression IIFEs `(() => { if (c) return a; return b; })()` -> `c ? a : b`
-- |    and `(() => { return e; })()` -> `e`.
-- | 2. Statement-position IIFEs (`return (() => { ... })()`, `(() => { ... })()`,
-- |    `const x = (() => { ... return e; })()`, and unary/binary expressions
-- |    wrapping return-free IIFEs in `return`) flattened directly into the
-- |    enclosing block with capture-avoiding alpha-renaming on name collisions.
-- | 3. Single-use non-recursive tail-called local functions
-- |    (`const go = (a, b) => { ... }; return go(x, y);`) inlined directly into
-- |    the enclosing function (eliminating per-call closures on TCO loops).
module Purjs.JsPass.IifeSimplify
  ( run
  , runOpt
  , runFinal
  , runFinalOpt
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..), fromMaybe, isJust)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsIntrinsicOp(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import Purjs.JsPass.AstUtil
  ( declaredInStmts
  , hasReturnInStmts
  , isPureExpr
  , localRefsInExpr
  , localRefsInStmt
  , localRefsInStmts
  , mapArrayOpt
  , mapBlocksBottomUpOpt
  , mapExprsBottomUpOpt
  , mutatedVarsInStmts
  )
import Purjs.JsPass.IifeSimplify.BetaReduce as BetaReduce
import Purjs.JsPass.IifeSimplify.CharFuse (fuseAdjacentCharCodeAt)
import Purjs.JsPass.IifeSimplify.Hoist (tryHoistExprIife)
import Purjs.JsPass.IifeSimplify.InlineLocal (inlineTailLocalCalls)
import Purjs.JsPass.IifeSimplify.MultiReturn
  ( canFlattenConstMultiReturn
  , flattenWhileCondIife
  , rewriteReturnsToAssign
  , stmtsToExpr
  , stripVoidReturn
  )
import Purjs.JsPass.IifeSimplify.ShortCircuit (tryHoistShortCircuitIife)
import Purjs.JsPass.Scope
  ( allDeclaredInStmts
  , renameCollidingDecls
  , renameCollidingInitAndExpr
  )
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

run :: Array JsStmt -> Array JsStmt
run stmts = fromMaybe stmts (runOpt stmts)

runOpt :: Array JsStmt -> Maybe (Array JsStmt)
runOpt = runWithOpt false

-- | Final-stage pass (after constructor deforestation): also flattens
-- | multi-return `const id = (() => { ... })()` IIFEs into `let id; if/else`
-- | chains assigning `id = ...`, eliminating per-iteration arrow closures in loops.
runFinal :: Array JsStmt -> Array JsStmt
runFinal stmts = fromMaybe stmts (runFinalOpt stmts)

runFinalOpt :: Array JsStmt -> Maybe (Array JsStmt)
runFinalOpt = runWithOpt true

runWithOpt :: Boolean -> Array JsStmt -> Maybe (Array JsStmt)
runWithOpt allowMulti stmts =
  let
    m1 = BetaReduce.runOpt stmts
    s1 = fromMaybe stmts m1
    m2 = mapArrayOpt (runTopStmtOpt allowMulti) s1
    s2 = fromMaybe s1 m2
    m3 = mapExprsBottomUpOpt simplifyIifeExprOpt s2
  in
    case m1, m2, m3 of
      Nothing, Nothing, Nothing -> Nothing
      _, _, Just s3 -> Just s3
      _, Just s2', Nothing -> Just s2'
      Just s1', Nothing, Nothing -> Just s1'
  where
  runTopStmtOpt multi stmt =
    let
      mutated = mutatedVarsInStmts [ stmt ]
    in
      case mapBlocksBottomUpOpt false (flattenBlockOpt multi mutated) [ stmt ] of
        Just [ s' ] -> Just s'
        _ -> Nothing

simplifyIifeExprOpt :: JsExpr -> Maybe JsExpr
simplifyIifeExprOpt = case _ of
  JsBinary op a b -> foldBinaryOpt op a b
  JsTernary (JsBool true) t _ -> Just t
  JsTernary (JsBool false) _ f -> Just f
  JsTernary c t (JsTernary (JsUnary JsNot c2) f (JsRuntimeCall "fail" []))
    | c == c2 && isPureExpr c -> Just (JsTernary c t f)
  JsTernary (JsUnary JsNot c) t (JsTernary c2 f (JsRuntimeCall "fail" []))
    | c == c2 && isPureExpr c -> Just (JsTernary c f t)
  JsIntrinsic JsCharToCode [ JsIntrinsic JsStrCharAt [ s, idx ] ] ->
    Just (JsIntrinsic JsStrCharCodeAt [ s, idx ])
  JsCall (JsArrow [] body) [] -> stmtsToExpr body
  _ -> Nothing

foldBinaryOpt :: JsBinaryOp -> JsExpr -> JsExpr -> Maybe JsExpr
foldBinaryOpt op a b = case op of
  JsNotEq | isNothingExpr a && isNothingExpr b -> Just (JsBool false)
  JsEq | isNothingExpr a && isNothingExpr b -> Just (JsBool true)
  JsAdd -> case a, b of
    JsString s1, JsString s2 -> Just (JsString (s1 <> s2))
    JsString s1, JsBinary JsAdd (JsString s2) x -> Just (JsBinary JsAdd (JsString (s1 <> s2)) x)
    JsBinary JsAdd x (JsString s1), JsString s2 -> Just (JsBinary JsAdd x (JsString (s1 <> s2)))
    _, _ -> Nothing
  _ -> Nothing

isNothingExpr :: JsExpr -> Boolean
isNothingExpr = case _ of
  JsVar (Qualified (Just (ModuleName "Data.Maybe")) (JsUserIdent (Ident "Nothing"))) -> true
  _ -> false

flattenBlockOpt :: Boolean -> Set JsIdent -> Array JsStmt -> Maybe (Array JsStmt)
flattenBlockOpt allowMulti mutated stmts =
  let
    mStrip = mapArrayOpt stripExprStmtVoidSeqOpt stmts
    cleaned = fromMaybe stmts mStrip
    initDecls = declaredInStmts cleaned
    stmtRefs = map localRefsInStmt cleaned
    Tuple allRefs suffixRefs = buildSuffixRefs stmtRefs
    initUsed = Set.union initDecls (Set.union (allDeclaredInStmts cleaned) allRefs)
    Tuple chStep res = foldlWithIndex (flattenStep allowMulti mutated stmtRefs suffixRefs)
      (Tuple false { decls: initDecls, used: initUsed, prefixRefs: Set.empty, out: [] })
      cleaned
    out1 = inlineTailLocalCalls res.out
    out2 = fuseAdjacentCharCodeAt mutated out1
  in
    if isJust mStrip || chStep || out2 /= res.out then Just out2
    else Nothing

stripExprStmtVoidSeqOpt :: JsStmt -> Maybe JsStmt
stripExprStmtVoidSeqOpt = case _ of
  JsExprStmt (JsSeq [ e, JsUndefined ]) -> Just (JsExprStmt e)
  _ -> Nothing

buildSuffixRefs :: Array (Set.Set JsIdent) -> Tuple (Set.Set JsIdent) (Array (Set.Set JsIdent))
buildSuffixRefs refs = go (Array.length refs - 1) [] Set.empty
  where
  go ix revAcc cur
    | ix < 0 = Tuple cur (Array.reverse revAcc)
    | otherwise =
        let
          r = case Array.index refs ix of
            Just s -> s
            Nothing -> Set.empty
        in
          go (ix - 1) (Array.snoc revAcc cur) (Set.union r cur)

foldlWithIndex :: forall a b. (Int -> b -> a -> b) -> b -> Array a -> b
foldlWithIndex f z = _.acc <<< foldl (\st el -> { ix: st.ix + 1, acc: f st.ix st.acc el })
  { ix: 0, acc: z }

type FlattenAcc =
  { decls :: Set.Set JsIdent
  , used :: Set.Set JsIdent
  , prefixRefs :: Set.Set JsIdent
  , out :: Array JsStmt
  }

spliceIntoAcc :: Set.Set JsIdent -> FlattenAcc -> Array JsStmt -> FlattenAcc
spliceIntoAcc forbidden acc body =
  let
    renamed = renameCollidingDecls forbidden acc.used body
    newDecls = declaredInStmts renamed
    newRefs = localRefsInStmts renamed
  in
    { decls: Set.union acc.decls newDecls
    , used: Set.union acc.used (Set.union newDecls (Set.union (allDeclaredInStmts renamed) newRefs))
    , prefixRefs: Set.union acc.prefixRefs newRefs
    , out: acc.out <> renamed
    }

spliceInitIntoAcc
  :: Set JsIdent
  -> Set JsIdent
  -> FlattenAcc
  -> Array JsStmt
  -> JsExpr
  -> (JsExpr -> JsStmt)
  -> FlattenAcc
spliceInitIntoAcc extraForb extraUsed acc init retExpr mkFinal =
  let
    res = renameCollidingInitAndExpr (Set.union extraForb acc.decls) (Set.union extraUsed acc.used)
      init
      retExpr
    emitted = Array.snoc res.init (mkFinal res.expr)
  in
    { decls: Set.union acc.decls (declaredInStmts res.init)
    , used: Set.union (Set.union extraUsed acc.used) (allDeclaredInStmts res.init)
    , prefixRefs: Set.union acc.prefixRefs (localRefsInStmts emitted)
    , out: acc.out <> emitted
    }

emitPlain :: Set.Set JsIdent -> FlattenAcc -> JsStmt -> FlattenAcc
emitPlain stmtRef acc stmt =
  acc
    { prefixRefs = Set.union acc.prefixRefs stmtRef
    , out = Array.snoc acc.out stmt
    }

flattenStep
  :: Boolean
  -> Set JsIdent
  -> Array (Set.Set JsIdent)
  -> Array (Set.Set JsIdent)
  -> Int
  -> Tuple Boolean FlattenAcc
  -> JsStmt
  -> Tuple Boolean FlattenAcc
flattenStep allowMulti mutated stmtRefs suffixRefs ix (Tuple ch acc) stmt =
  let
    curRef = case Array.index stmtRefs ix of
      Just s -> s
      Nothing -> Set.empty
    suf = case Array.index suffixRefs ix of
      Just s -> s
      Nothing -> Set.empty
    otherRefs = Set.union acc.prefixRefs suf
    baseForb = Set.union acc.decls otherRefs
    fallback s = hoistRemaining allowMulti mutated baseForb curRef ch acc s 32
  in
    case stmt of
      JsReturn (Just retExpr) ->
        flattenReturnStep allowMulti mutated ch curRef otherRefs baseForb acc stmt retExpr
      JsExprStmt (JsAssign lhs@(JsVar (Qualified Nothing lhsId)) (JsCall (JsArrow [] body) [])) ->
        case rewriteReturnsToAssign lhs body of
          Just rewritten | not (Set.member lhsId (allDeclaredInStmts rewritten)) ->
            Tuple true (spliceIntoAcc (Set.insert lhsId baseForb) acc rewritten)
          _ -> fallback stmt
      JsExprStmt (JsCall (JsArrow [] body) []) ->
        case stripVoidReturn body of
          Just stripped -> Tuple true (spliceIntoAcc baseForb acc stripped)
          Nothing -> fallback stmt
      JsConst bs | [ Tuple id rhs ] <- NonEmptyArray.toArray bs ->
        flattenConstStep allowMulti mutated ch curRef baseForb otherRefs acc stmt id rhs
      JsWhile (JsCall (JsArrow [] condBody) []) loopBody | allowMulti ->
        case flattenWhileCondIife acc.used condBody loopBody of
          Just lowered -> Tuple true (emitPlain (localRefsInStmt lowered) acc lowered)
          Nothing -> Tuple ch (emitPlain curRef acc stmt)
      _ ->
        fallback stmt

hoistRemaining
  :: Boolean
  -> Set JsIdent
  -> Set JsIdent
  -> Set JsIdent
  -> Boolean
  -> FlattenAcc
  -> JsStmt
  -> Int
  -> Tuple Boolean FlattenAcc
hoistRemaining allowMulti mutated baseForb curRef ch acc stmt fuel
  | fuel <= 0 = Tuple ch (emitPlain curRef acc stmt)
  | otherwise =
      let
        hoisted = case tryHoistExprIife allowMulti mutated baseForb acc.used stmt of
          Just res -> Just res
          Nothing -> tryHoistShortCircuitIife baseForb acc.used stmt
      in
        case hoisted of
          Just { prefix, stmt: stmt' } ->
            let
              prefixDecls = declaredInStmts prefix
              prefixRefs = localRefsInStmts prefix
              acc1 =
                { decls: Set.union acc.decls prefixDecls
                , used: Set.union acc.used (Set.union (allDeclaredInStmts prefix) prefixRefs)
                , prefixRefs: Set.union acc.prefixRefs prefixRefs
                , out: acc.out <> prefix
                }
              forb1 = Set.union baseForb prefixDecls
            in
              hoistRemaining allowMulti mutated forb1 (localRefsInStmt stmt') true acc1 stmt'
                (fuel - 1)
          Nothing -> Tuple ch (emitPlain curRef acc stmt)

flattenReturnStep
  :: Boolean
  -> Set JsIdent
  -> Boolean
  -> Set.Set JsIdent
  -> Set.Set JsIdent
  -> Set.Set JsIdent
  -> FlattenAcc
  -> JsStmt
  -> JsExpr
  -> Tuple Boolean FlattenAcc
flattenReturnStep allowMulti mutated ch curRef otherRefs baseForb acc stmt = case _ of
  JsCall (JsArrow [] body) [] ->
    Tuple true (spliceIntoAcc baseForb acc (BetaReduce.ensureReturn body))
  JsBinary op (JsCall (JsArrow [] body) []) rhs
    | Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
    , not (hasReturnInStmts init)
    , isPureExpr rhs ->
        let
          r = localRefsInExpr rhs
        in
          Tuple true
            ( spliceInitIntoAcc (Set.union otherRefs r) r acc init retExpr
                (\e -> JsReturn (Just (JsBinary op e rhs)))
            )
  JsBinary op lhs (JsCall (JsArrow [] body) [])
    | op /= JsAnd && op /= JsOr
    , Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
    , not (hasReturnInStmts init)
    , isPureExpr lhs ->
        let
          r = localRefsInExpr lhs
        in
          Tuple true
            ( spliceInitIntoAcc (Set.union otherRefs r) r acc init retExpr
                (\e -> JsReturn (Just (JsBinary op lhs e)))
            )
  JsUnary op (JsCall (JsArrow [] body) [])
    | Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
    , not (hasReturnInStmts init) ->
        Tuple true
          ( spliceInitIntoAcc otherRefs Set.empty acc init retExpr
              (\e -> JsReturn (Just (JsUnary op e)))
          )
  _ ->
    hoistRemaining allowMulti mutated baseForb curRef ch acc stmt 32

flattenConstStep
  :: Boolean
  -> Set JsIdent
  -> Boolean
  -> Set.Set JsIdent
  -> Set.Set JsIdent
  -> Set.Set JsIdent
  -> FlattenAcc
  -> JsStmt
  -> JsIdent
  -> JsExpr
  -> Tuple Boolean FlattenAcc
flattenConstStep allowMulti mutated ch curRef baseForb otherRefs acc stmt id = case _ of
  JsCall (JsArrow [] body) []
    | Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
    , not (hasReturnInStmts init) ->
        Tuple true
          ( spliceInitIntoAcc (Set.insert id otherRefs) (Set.singleton id) acc init retExpr
              (\e -> JsConst (NonEmptyArray.singleton (Tuple id e)))
          )
    | allowMulti ->
        flattenConstMultiReturn ch curRef baseForb acc stmt id body
  JsBinary op (JsCall (JsArrow [] body) []) rhs
    | Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
    , not (hasReturnInStmts init)
    , isPureExpr rhs ->
        let
          r = Set.insert id (localRefsInExpr rhs)
        in
          Tuple true
            ( spliceInitIntoAcc (Set.union otherRefs r) r acc init retExpr
                (\e -> JsConst (NonEmptyArray.singleton (Tuple id (JsBinary op e rhs))))
            )
  JsBinary op lhs (JsCall (JsArrow [] body) [])
    | op /= JsAnd && op /= JsOr
    , Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
    , not (hasReturnInStmts init)
    , isPureExpr lhs ->
        let
          r = Set.insert id (localRefsInExpr lhs)
        in
          Tuple true
            ( spliceInitIntoAcc (Set.union otherRefs r) r acc init retExpr
                (\e -> JsConst (NonEmptyArray.singleton (Tuple id (JsBinary op lhs e))))
            )
  _ ->
    hoistRemaining allowMulti mutated (Set.insert id baseForb) curRef ch acc stmt 32

flattenConstMultiReturn
  :: Boolean
  -> Set.Set JsIdent
  -> Set.Set JsIdent
  -> FlattenAcc
  -> JsStmt
  -> JsIdent
  -> Array JsStmt
  -> Tuple Boolean FlattenAcc
flattenConstMultiReturn ch curRef baseForb acc stmt id body =
  if not (canFlattenConstMultiReturn id body) then
    Tuple ch (emitPlain curRef acc stmt)
  else
    case rewriteReturnsToAssign (JsVar (Qualified Nothing id)) body of
      Just rewritten ->
        let
          letStmt = JsLet (NonEmptyArray.singleton (Tuple id Nothing))
          accWithLet = acc
            { decls = Set.insert id acc.decls
            , used = Set.insert id acc.used
            , out = Array.snoc acc.out letStmt
            }
        in
          Tuple true (spliceIntoAcc (Set.insert id baseForb) accWithLet rewritten)
      Nothing ->
        Tuple ch (emitPlain curRef acc stmt)
