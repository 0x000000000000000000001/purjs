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
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , declaredInStmts
  , hasReturnInStmts
  , isPureExpr
  , isSimpleAtom
  , localRefsInExpr
  , localRefsInStmt
  , localRefsInStmts
  , mapBlocksBottomUp
  , mapExprsBottomUp
  , substExpr
  )
import Purjs.JsPass.IifeSimplify.BetaReduce as BetaReduce
import Purjs.JsPass.IifeSimplify.InlineLocal (inlineTailLocalCalls)
import Purjs.JsPass.IifeSimplify.MultiReturn
  ( canFlattenConstMultiReturn
  , flattenWhileCondIife
  , rewriteReturnsToAssign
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
  mapExprsBottomUp simplifyIifeExpr <<< mapBlocksBottomUp false (flattenBlock allowMulti) <<<
    BetaReduce.run

simplifyIifeExpr :: JsExpr -> JsExpr
simplifyIifeExpr = case _ of
  JsBinary op a b -> foldBinary op a b
  JsTernary (JsBool true) t _ -> t
  JsTernary (JsBool false) _ f -> f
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
  Just { head: JsConst bs, tail }
    | [ Tuple id rhs ] <- NonEmptyArray.toArray bs
    , rhsRefs <- localRefsInExpr rhs
    , not (Set.member id rhsRefs)
    , Set.isEmpty (Set.intersection rhsRefs (declaredInStmts tail))
    , isSimpleAtom rhs || (countLocalRefsStmts id tail == 1 && isPureExpr rhs) -> do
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

flattenBlock :: Boolean -> Array JsStmt -> Array JsStmt
flattenBlock allowMulti stmts
  | not (hasFlattenableIife allowMulti stmts) = fuseAdjacentCharCodeAt (inlineTailLocalCalls stmts)
  | otherwise =
      let
        initDecls = declaredInStmts stmts
        initUsed = Set.union initDecls
          (Set.union (allDeclaredInStmts stmts) (localRefsInStmts stmts))
        suffixRefs = buildSuffixRefs (map localRefsInStmt stmts)
        res = foldlWithIndex (flattenStep allowMulti suffixRefs)
          { decls: initDecls, used: initUsed, prefixRefs: Set.empty, out: [] }
          stmts
      in
        fuseAdjacentCharCodeAt (inlineTailLocalCalls res.out)

-- | Fuse adjacent verified `Data.String.CodeUnits.charAt` and
-- | `Data.Enum.toCharCode` (`const t = s.charAt(i); const c = t.charCodeAt(0);`
-- | or `return t.charCodeAt(0);`) into `s.charCodeAt(i)` when `t` is dead afterward.
fuseAdjacentCharCodeAt :: Array JsStmt -> Array JsStmt
fuseAdjacentCharCodeAt stmts = go 0 []
  where
  len = Array.length stmts

  go ix acc
    | ix >= len = acc
    | otherwise = case tryFuse ix of
        Just fused -> go (ix + 2) (Array.snoc acc fused)
        Nothing -> case Array.index stmts ix of
          Just s -> go (ix + 1) (Array.snoc acc s)
          Nothing -> acc

  tryFuse ix = case Array.index stmts ix of
    Just (JsConst bs1)
      | [ Tuple tmpId (JsIntrinsic JsStrCharAt [ s, idx ]) ] <- NonEmptyArray.toArray bs1
      , countLocalRefsStmts tmpId (Array.drop (ix + 2) stmts) == 0 ->
          case Array.index stmts (ix + 1) of
            Just (JsConst bs2)
              | [ Tuple dstId e ] <- NonEmptyArray.toArray bs2
              , dstId /= tmpId
              , isCharCodeAt0 tmpId e
              , not (Set.member dstId (Set.union (localRefsInExpr s) (localRefsInExpr idx))) ->
                  Just (JsConst (NonEmptyArray.singleton (Tuple dstId (mkCharCodeAt s idx))))
            Just (JsReturn (Just e)) | isCharCodeAt0 tmpId e ->
              Just (JsReturn (Just (mkCharCodeAt s idx)))
            _ -> Nothing
    _ -> Nothing

  isCharCodeAt0 tmpId = case _ of
    JsIntrinsic JsCharToCode [ JsVar (Qualified Nothing id) ] -> id == tmpId
    _ -> false

  mkCharCodeAt s idx = JsIntrinsic JsStrCharCodeAt [ s, idx ]

hasFlattenableIife :: Boolean -> Array JsStmt -> Boolean
hasFlattenableIife allowMulti = Array.any case _ of
  JsReturn (Just e) -> hasDirectIife e
  JsExprStmt (JsAssign (JsVar (Qualified Nothing _)) (JsCall (JsArrow [] _) [])) -> true
  JsExprStmt (JsCall (JsArrow [] _) []) -> true
  JsConst bs | [ Tuple _ rhs ] <- NonEmptyArray.toArray bs -> hasDirectIife rhs
  JsWhile (JsCall (JsArrow [] _) []) _ -> allowMulti
  _ -> false
  where
  hasDirectIife = case _ of
    JsCall (JsArrow [] _) [] -> true
    JsBinary _ (JsCall (JsArrow [] _) []) _ -> true
    JsBinary _ _ (JsCall (JsArrow [] _) []) -> true
    JsUnary _ (JsCall (JsArrow [] _) []) -> true
    _ -> false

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

flattenStep :: Boolean -> Array (Set.Set JsIdent) -> Int -> FlattenAcc -> JsStmt -> FlattenAcc
flattenStep allowMulti suffixRefs ix acc stmt =
  let
    suf = case Array.index suffixRefs ix of
      Just s -> s
      Nothing -> Set.empty
    otherRefs = Set.union acc.prefixRefs suf
    baseForb = Set.union acc.decls otherRefs
  in
    case stmt of
      JsReturn (Just retExpr) ->
        flattenReturnStep otherRefs baseForb acc stmt retExpr
      JsExprStmt (JsAssign lhs@(JsVar (Qualified Nothing lhsId)) (JsCall (JsArrow [] body) [])) ->
        case rewriteReturnsToAssign lhs body of
          Just rewritten | not (Set.member lhsId (allDeclaredInStmts rewritten)) ->
            spliceIntoAcc (Set.insert lhsId baseForb) acc rewritten
          _ -> emitPlain acc stmt
      JsExprStmt (JsCall (JsArrow [] body) []) ->
        case stripVoidReturn body of
          Just stripped -> spliceIntoAcc baseForb acc stripped
          Nothing -> emitPlain acc stmt
      JsConst bs | [ Tuple id rhs ] <- NonEmptyArray.toArray bs ->
        flattenConstStep allowMulti baseForb otherRefs acc stmt id rhs
      JsWhile (JsCall (JsArrow [] condBody) []) loopBody | allowMulti ->
        case flattenWhileCondIife acc.used condBody loopBody of
          Just lowered -> emitPlain acc lowered
          Nothing -> emitPlain acc stmt
      _ ->
        emitPlain acc stmt

flattenReturnStep
  :: Set.Set JsIdent -> Set.Set JsIdent -> FlattenAcc -> JsStmt -> JsExpr -> FlattenAcc
flattenReturnStep otherRefs baseForb acc stmt = case _ of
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
    emitPlain acc stmt

flattenConstStep
  :: Boolean
  -> Set.Set JsIdent
  -> Set.Set JsIdent
  -> FlattenAcc
  -> JsStmt
  -> JsIdent
  -> JsExpr
  -> FlattenAcc
flattenConstStep allowMulti baseForb otherRefs acc stmt id = case _ of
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
    emitPlain acc stmt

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

-- | Strip an optional trailing return from a statement-position IIFE body if
-- | there are no early returns anywhere before the final statement.
stripVoidReturn :: Array JsStmt -> Maybe (Array JsStmt)
stripVoidReturn body = case Array.unsnoc body of
  Nothing -> Just []
  Just { init } | hasReturnInStmts init -> Nothing
  Just { init, last: JsReturn Nothing } -> Just init
  Just { init, last: JsReturn (Just JsUndefined) } -> Just init
  Just { init, last: JsReturn (Just e) } ->
    Just (if isPureExpr e then init else Array.snoc init (JsExprStmt e))
  Just { last } -> if hasReturnInStmts [ last ] then Nothing else Just body
