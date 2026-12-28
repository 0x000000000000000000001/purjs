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
  , runFinal
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..))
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
  , mapBlocksBottomUp
  , mapExprsBottomUp
  , mutatedVarsInStmts
  , substExpr
  )
import Purjs.JsPass.IifeSimplify.BetaReduce as BetaReduce
import Purjs.JsPass.IifeSimplify.CharFuse (fuseAdjacentCharCodeAt)
import Purjs.JsPass.IifeSimplify.Hoist (tryHoistExprIife)
import Purjs.JsPass.IifeSimplify.InlineLocal (inlineTailLocalCalls)
import Purjs.JsPass.IifeSimplify.ShortCircuit (tryHoistShortCircuitIife)
import Purjs.JsPass.IifeSimplify.MultiReturn
  ( canFlattenConstMultiReturn
  , canInlineConstInExpr
  , flattenWhileCondIife
  , rewriteReturnsToAssign
  , stripVoidReturn
  )
import Purjs.JsPass.Scope
  ( allBoundInExpr
  , allDeclaredInStmts
  , renameCollidingDecls
  , renameCollidingInitAndExpr
  )
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

run :: Array JsStmt -> Array JsStmt
run = runWith false

-- | Final-stage pass (after constructor deforestation): also flattens
-- | multi-return `const id = (() => { ... })()` IIFEs into `let id; if/else`
-- | chains assigning `id = ...`, eliminating per-iteration arrow closures in loops.
runFinal :: Array JsStmt -> Array JsStmt
runFinal = runWith true

runWith :: Boolean -> Array JsStmt -> Array JsStmt
runWith allowMulti =
  mapExprsBottomUp simplifyIifeExpr <<< map runTopStmt <<< BetaReduce.run
  where
  runTopStmt stmt =
    let
      mutated = mutatedVarsInStmts [ stmt ]
    in
      case mapBlocksBottomUp false (flattenBlock allowMulti mutated) [ stmt ] of
        [ s' ] -> s'
        _ -> stmt

simplifyIifeExpr :: JsExpr -> JsExpr
simplifyIifeExpr = case _ of
  JsBinary op a b -> foldBinary op a b
  JsTernary (JsBool true) t _ -> t
  JsTernary (JsBool false) _ f -> f
  JsTernary c t (JsTernary (JsUnary JsNot c2) f (JsRuntimeCall "fail" []))
    | c == c2 && isPureExpr c -> JsTernary c t f
  JsTernary (JsUnary JsNot c) t (JsTernary c2 f (JsRuntimeCall "fail" []))
    | c == c2 && isPureExpr c -> JsTernary c f t
  JsIntrinsic JsCharToCode [ JsIntrinsic JsStrCharAt [ s, idx ] ] ->
    JsIntrinsic JsStrCharCodeAt [ s, idx ]
  JsCall (JsArrow [] body) [] ->
    case stmtsToExpr body of
      Just e -> e
      Nothing -> JsCall (JsArrow [] body) []
  other -> other

foldBinary :: JsBinaryOp -> JsExpr -> JsExpr -> JsExpr
foldBinary op a b = case op of
  JsNotEq | isNothingExpr a && isNothingExpr b -> JsBool false
  JsEq | isNothingExpr a && isNothingExpr b -> JsBool true
  JsAdd -> case a, b of
    JsString s1, JsString s2 -> JsString (s1 <> s2)
    JsString s1, JsBinary JsAdd (JsString s2) x -> JsBinary JsAdd (JsString (s1 <> s2)) x
    JsBinary JsAdd x (JsString s1), JsString s2 -> JsBinary JsAdd x (JsString (s1 <> s2))
    _, _ -> JsBinary JsAdd a b
  _ -> JsBinary op a b

isNothingExpr :: JsExpr -> Boolean
isNothingExpr = case _ of
  JsVar (Qualified (Just (ModuleName "Data.Maybe")) (JsUserIdent (Ident "Nothing"))) -> true
  _ -> false

stmtsToExpr :: Array JsStmt -> Maybe JsExpr
stmtsToExpr stmts = case Array.uncons stmts of
  Just { head: JsReturn (Just e), tail: [] } -> Just e
  Just { head: JsExprStmt (JsRuntimeCall "fail" []), tail: [] } ->
    Just (JsRuntimeCall "fail" [])
  Just { head: JsConst bs, tail }
    | [ Tuple id rhs ] <- NonEmptyArray.toArray bs
    , rhsRefs <- localRefsInExpr rhs
    , not (Set.member id rhsRefs)
    , Set.isEmpty (Set.intersection rhsRefs (declaredInStmts tail))
    , canInlineConstInExpr id rhs tail -> do
        inner <- stmtsToExpr tail
        if Set.isEmpty (Set.intersection rhsRefs (allBoundInExpr inner)) then
          Just (substExpr id rhs inner)
        else Nothing
  Just { head: JsIf (JsBool true) t _, tail: [] } -> stmtsToExpr t
  Just { head: JsIf (JsBool true) t _, tail }
    | Array.null t -> stmtsToExpr tail
    | otherwise -> stmtsToExpr t
  Just { head: JsIf (JsBool false) _ [], tail } -> stmtsToExpr tail
  Just { head: JsIf (JsBool false) _ f, tail: [] } -> stmtsToExpr f
  Just { head: JsIf cond t f, tail: [] } | not (Array.null f) -> do
    tExpr <- stmtsToExpr t
    fExpr <- stmtsToExpr f
    Just (JsTernary cond tExpr fExpr)
  Just { head: JsIf cond t [], tail } -> do
    tExpr <- stmtsToExpr t
    fExpr <- stmtsToExpr tail
    Just (JsTernary cond tExpr fExpr)
  _ -> Nothing

flattenBlock :: Boolean -> Set JsIdent -> Array JsStmt -> Array JsStmt
flattenBlock allowMulti mutated stmts =
  let
    cleaned = map stripExprStmtVoidSeq stmts
    initDecls = declaredInStmts cleaned
    initUsed = Set.union initDecls
      (Set.union (allDeclaredInStmts cleaned) (localRefsInStmts cleaned))
    suffixRefs = buildSuffixRefs (map localRefsInStmt cleaned)
    res = foldlWithIndex (flattenStep allowMulti mutated suffixRefs)
      { decls: initDecls, used: initUsed, prefixRefs: Set.empty, out: [] }
      cleaned
  in
    fuseAdjacentCharCodeAt mutated (inlineTailLocalCalls res.out)

stripExprStmtVoidSeq :: JsStmt -> JsStmt
stripExprStmtVoidSeq = case _ of
  JsExprStmt (JsSeq [ e, JsUndefined ]) -> JsExprStmt e
  other -> other

buildSuffixRefs :: Array (Set.Set JsIdent) -> Array (Set.Set JsIdent)
buildSuffixRefs refs = go (Array.length refs - 1) [] Set.empty
  where
  go ix acc cur
    | ix < 0 = acc
    | otherwise =
        let
          r = case Array.index refs ix of
            Just s -> s
            Nothing -> Set.empty
        in
          go (ix - 1) (Array.cons cur acc) (Set.union r cur)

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

emitPlain :: FlattenAcc -> JsStmt -> FlattenAcc
emitPlain acc stmt =
  acc
    { prefixRefs = Set.union acc.prefixRefs (localRefsInStmt stmt)
    , out = Array.snoc acc.out stmt
    }

flattenStep
  :: Boolean -> Set JsIdent -> Array (Set.Set JsIdent) -> Int -> FlattenAcc -> JsStmt -> FlattenAcc
flattenStep allowMulti mutated suffixRefs ix acc stmt =
  let
    suf = case Array.index suffixRefs ix of
      Just s -> s
      Nothing -> Set.empty
    otherRefs = Set.union acc.prefixRefs suf
    baseForb = Set.union acc.decls otherRefs
    fallback s = hoistRemaining allowMulti mutated baseForb acc s 32
  in
    case stmt of
      JsReturn (Just retExpr) ->
        flattenReturnStep allowMulti mutated otherRefs baseForb acc stmt retExpr
      JsExprStmt (JsAssign lhs@(JsVar (Qualified Nothing lhsId)) (JsCall (JsArrow [] body) [])) ->
        case rewriteReturnsToAssign lhs body of
          Just rewritten | not (Set.member lhsId (allDeclaredInStmts rewritten)) ->
            spliceIntoAcc (Set.insert lhsId baseForb) acc rewritten
          _ -> fallback stmt
      JsExprStmt (JsCall (JsArrow [] body) []) ->
        case stripVoidReturn body of
          Just stripped -> spliceIntoAcc baseForb acc stripped
          Nothing -> emitPlain acc stmt
      JsConst bs | [ Tuple id rhs ] <- NonEmptyArray.toArray bs ->
        flattenConstStep allowMulti mutated baseForb otherRefs acc stmt id rhs
      JsWhile (JsCall (JsArrow [] condBody) []) loopBody | allowMulti ->
        case flattenWhileCondIife acc.used condBody loopBody of
          Just lowered -> emitPlain acc lowered
          Nothing -> emitPlain acc stmt
      _ ->
        fallback stmt

hoistRemaining :: Boolean -> Set JsIdent -> Set JsIdent -> FlattenAcc -> JsStmt -> Int -> FlattenAcc
hoistRemaining allowMulti mutated baseForb acc stmt fuel
  | fuel <= 0 = emitPlain acc stmt
  | otherwise =
      let
        hoisted = case tryHoistExprIife allowMulti mutated baseForb acc.used stmt of
          Just res -> Just res
          Nothing -> tryHoistShortCircuitIife baseForb acc.used stmt
      in
        case hoisted of
          Just { prefix, stmt: stmt' } ->
            let
              acc1 =
                { decls: Set.union acc.decls (declaredInStmts prefix)
                , used: Set.union acc.used
                    (Set.union (allDeclaredInStmts prefix) (localRefsInStmts prefix))
                , prefixRefs: Set.union acc.prefixRefs (localRefsInStmts prefix)
                , out: acc.out <> prefix
                }
              forb1 = Set.union baseForb (declaredInStmts prefix)
            in
              hoistRemaining allowMulti mutated forb1 acc1 stmt' (fuel - 1)
          Nothing -> emitPlain acc stmt

flattenReturnStep
  :: Boolean
  -> Set JsIdent
  -> Set.Set JsIdent
  -> Set.Set JsIdent
  -> FlattenAcc
  -> JsStmt
  -> JsExpr
  -> FlattenAcc
flattenReturnStep allowMulti mutated otherRefs baseForb acc stmt = case _ of
  JsCall (JsArrow [] body) [] ->
    spliceIntoAcc baseForb acc (BetaReduce.ensureReturn body)
  JsBinary op (JsCall (JsArrow [] body) []) rhs
    | Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
    , not (hasReturnInStmts init)
    , isPureExpr rhs ->
        let
          r = localRefsInExpr rhs
        in
          spliceInitIntoAcc (Set.union otherRefs r) r acc init retExpr
            (\e -> JsReturn (Just (JsBinary op e rhs)))
  JsBinary op lhs (JsCall (JsArrow [] body) [])
    | op /= JsAnd && op /= JsOr
    , Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
    , not (hasReturnInStmts init)
    , isPureExpr lhs ->
        let
          r = localRefsInExpr lhs
        in
          spliceInitIntoAcc (Set.union otherRefs r) r acc init retExpr
            (\e -> JsReturn (Just (JsBinary op lhs e)))
  JsUnary op (JsCall (JsArrow [] body) [])
    | Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
    , not (hasReturnInStmts init) ->
        spliceInitIntoAcc otherRefs Set.empty acc init retExpr
          (\e -> JsReturn (Just (JsUnary op e)))
  _ ->
    hoistRemaining allowMulti mutated baseForb acc stmt 32

flattenConstStep
  :: Boolean
  -> Set JsIdent
  -> Set.Set JsIdent
  -> Set.Set JsIdent
  -> FlattenAcc
  -> JsStmt
  -> JsIdent
  -> JsExpr
  -> FlattenAcc
flattenConstStep allowMulti mutated baseForb otherRefs acc stmt id = case _ of
  JsCall (JsArrow [] body) []
    | Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
    , not (hasReturnInStmts init) ->
        spliceInitIntoAcc (Set.insert id otherRefs) (Set.singleton id) acc init retExpr
          (\e -> JsConst (NonEmptyArray.singleton (Tuple id e)))
    | allowMulti ->
        flattenConstMultiReturn baseForb acc stmt id body
  JsBinary op (JsCall (JsArrow [] body) []) rhs
    | Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
    , not (hasReturnInStmts init)
    , isPureExpr rhs ->
        let
          r = Set.insert id (localRefsInExpr rhs)
        in
          spliceInitIntoAcc (Set.union otherRefs r) r acc init retExpr
            (\e -> JsConst (NonEmptyArray.singleton (Tuple id (JsBinary op e rhs))))
  JsBinary op lhs (JsCall (JsArrow [] body) [])
    | op /= JsAnd && op /= JsOr
    , Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
    , not (hasReturnInStmts init)
    , isPureExpr lhs ->
        let
          r = Set.insert id (localRefsInExpr lhs)
        in
          spliceInitIntoAcc (Set.union otherRefs r) r acc init retExpr
            (\e -> JsConst (NonEmptyArray.singleton (Tuple id (JsBinary op lhs e))))
  _ ->
    hoistRemaining allowMulti mutated (Set.insert id baseForb) acc stmt 32

flattenConstMultiReturn
  :: Set.Set JsIdent -> FlattenAcc -> JsStmt -> JsIdent -> Array JsStmt -> FlattenAcc
flattenConstMultiReturn baseForb acc stmt id body =
  if not (canFlattenConstMultiReturn id body) then
    emitPlain acc stmt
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
          spliceIntoAcc (Set.insert id baseForb) accWithLet rewritten
      Nothing ->
        emitPlain acc stmt
