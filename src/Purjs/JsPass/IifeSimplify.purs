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
  , JsStmt(..)
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , declaredInStmts
  , endsWithControlTransfer
  , hasReturnInStmts
  , isPureExpr
  , isSimpleAtom
  , localRefsInExpr
  , localRefsInStmt
  , localRefsInStmts
  , mapBlocksBottomUp
  , mapExprsBottomUp
  , substExpr
  , substStmts
  )
import Purjs.JsPass.IifeSimplify.BetaReduce as BetaReduce
import Purjs.JsPass.Scope
  ( allBoundInExpr
  , allDeclaredInStmts
  , pickFresh
  , renameCollidingDecls
  , renameCollidingInitAndExpr
  )
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

run :: Array JsStmt -> Array JsStmt
run = mapExprsBottomUp simplifyIifeExpr <<< mapBlocksBottomUp false flattenBlock <<< BetaReduce.run

simplifyIifeExpr :: JsExpr -> JsExpr
simplifyIifeExpr = case _ of
  JsBinary op a b -> foldBinary op a b
  JsTernary (JsBool true) t _ -> t
  JsTernary (JsBool false) _ f -> f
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
  Just { head: JsIf (JsBool true) t _, tail } ->
    case stmtsToExpr t of
      Just e -> Just e
      Nothing -> stmtsToExpr tail
  Just { head: JsIf (JsBool false) _ [], tail } -> stmtsToExpr tail
  Just { head: JsIf (JsBool false) _ f, tail: [] } -> stmtsToExpr f
  Just { head: JsIf cond [ JsReturn (Just t) ] [ JsReturn (Just f) ], tail: [] } ->
    Just (JsTernary cond t f)
  Just { head: JsIf cond [ JsReturn (Just t) ] [], tail } -> do
    f <- stmtsToExpr tail
    Just (JsTernary cond t f)
  _ -> Nothing

flattenBlock :: Array JsStmt -> Array JsStmt
flattenBlock stmts
  | not (hasFlattenableIife stmts) = inlineTailLocalCalls stmts
  | otherwise =
      let
        initDecls = declaredInStmts stmts
        initUsed = Set.union initDecls
          (Set.union (allDeclaredInStmts stmts) (localRefsInStmts stmts))
        suffixRefs = buildSuffixRefs (map localRefsInStmt stmts)
        res = foldlWithIndex (flattenStep suffixRefs)
          { decls: initDecls, used: initUsed, prefixRefs: Set.empty, out: [] }
          stmts
      in
        inlineTailLocalCalls res.out

hasFlattenableIife :: Array JsStmt -> Boolean
hasFlattenableIife = Array.any case _ of
  JsReturn (Just e) -> hasDirectIife e
  JsExprStmt (JsAssign (JsVar (Qualified Nothing _)) (JsCall (JsArrow [] _) [])) -> true
  JsExprStmt (JsCall (JsArrow [] _) []) -> true
  JsConst bs | [ Tuple _ rhs ] <- NonEmptyArray.toArray bs -> hasDirectIife rhs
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

flattenStep :: Array (Set.Set JsIdent) -> Int -> FlattenAcc -> JsStmt -> FlattenAcc
flattenStep suffixRefs ix acc stmt =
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
        flattenConstStep otherRefs acc stmt id rhs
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

flattenConstStep :: Set.Set JsIdent -> FlattenAcc -> JsStmt -> JsIdent -> JsExpr -> FlattenAcc
flattenConstStep otherRefs acc stmt id = case _ of
  JsCall (JsArrow [] body) []
    | Just { init, last: JsReturn (Just retExpr) } <- Array.unsnoc body
    , not (hasReturnInStmts init) ->
        spliceInitIntoAcc (Set.insert id otherRefs) (Set.singleton id) acc init retExpr
          (\e -> JsConst (NonEmptyArray.singleton (Tuple id e)))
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

-- | Inline `const fn = (p1, ...) => { <non-recursive body> }; return fn(a1, ...);`
-- | when `fn` is defined immediately before its sole tail call (typical result
-- | after TCO converts a local `go` into a `while (true)` loop).
inlineTailLocalCalls :: Array JsStmt -> Array JsStmt
inlineTailLocalCalls stmts =
  let
    n = Array.length stmts
  in
    if n < 2 then stmts
    else case Array.index stmts (n - 2), Array.index stmts (n - 1) of
      Just (JsConst bs), Just (JsReturn (Just (JsCall (JsVar (Qualified Nothing callId)) args)))
        | [ Tuple fnId (JsArrow params body) ] <- NonEmptyArray.toArray bs
        , fnId == callId
        , countLocalRefsStmts fnId body == 0
        , Just argExprs <- BetaReduce.extractPlainArgs args
        , Array.length params == Array.length argExprs ->
            let
              prefix = Array.take (n - 2) stmts
              argRefs = foldl (\s e -> Set.union s (localRefsInExpr e)) Set.empty argExprs
            in
              if countLocalRefsStmts fnId prefix > 0 || Set.member fnId argRefs then stmts
              else
                let
                  outerDecls = Set.unions
                    [ declaredInStmts prefix, localRefsInStmts prefix, argRefs ]
                  outerUsed = Set.unions
                    [ outerDecls
                    , allDeclaredInStmts prefix
                    , localRefsInStmts prefix
                    , allDeclaredInStmts body
                    , localRefsInStmts body
                    , Set.fromFoldable params
                    ]
                in
                  prefix <> bindTailParams outerDecls outerUsed params argExprs
                    (BetaReduce.ensureReturn body)
      _, _ -> stmts

bindTailParams
  :: Set JsIdent -> Set JsIdent -> Array JsIdent -> Array JsExpr -> Array JsStmt -> Array JsStmt
bindTailParams decls0 used0 params argExprs body0 =
  let
    step acc (Tuple p arg) =
      let
        Tuple p' body' =
          if not (Set.member p acc.decls) then Tuple p acc.body
          else
            let
              fresh = pickFresh acc.used (identToString p <> "$i")
            in
              Tuple fresh (substStmts p (JsVar (Qualified Nothing fresh)) acc.body)
      in
        { decls: Set.insert p' acc.decls
        , used: Set.insert p' acc.used
        , binds: Array.snoc acc.binds (JsConst (NonEmptyArray.singleton (Tuple p' arg)))
        , body: body'
        }
    paramRes = foldl step { decls: decls0, used: used0, binds: [], body: body0 }
      (Array.zip params argExprs)
  in
    paramRes.binds <> renameCollidingDecls paramRes.decls paramRes.used paramRes.body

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

-- | Rewrite structured tail returns in an IIFE body into assignments `lhs = expr`.
-- | Early `if (c) { ... return a; }` followed by `tail` is rewritten into
-- | `if (c) { ... lhs = a; } else { <tail> }` only when the `then` branch
-- | terminates unconditionally, preserving exact control flow.
rewriteReturnsToAssign :: JsExpr -> Array JsStmt -> Maybe (Array JsStmt)
rewriteReturnsToAssign lhs stmts = case Array.uncons stmts of
  Nothing -> Nothing
  Just { head, tail } -> case head of
    JsReturn (Just e) | Array.null tail ->
      Just [ JsExprStmt (JsAssign lhs e) ]
    JsExprStmt (JsRuntimeCall "fail" []) | Array.null tail ->
      Just [ head ]
    JsIf c t f
      | Array.null f && not (Array.null tail) && endsWithControlTransfer t -> do
          t' <- rewriteReturnsToAssign lhs t
          tail' <- rewriteReturnsToAssign lhs tail
          Just [ JsIf c t' tail' ]
      | not (Array.null f) && Array.null tail -> do
          t' <- rewriteReturnsToAssign lhs t
          f' <- rewriteReturnsToAssign lhs f
          Just [ JsIf c t' f' ]
      | not (hasReturnInStmts [ head ]) -> do
          tail' <- rewriteReturnsToAssign lhs tail
          Just (Array.cons head tail')
      | otherwise -> Nothing
    _
      | not (hasReturnInStmts [ head ]) && not (Array.null tail) -> do
          tail' <- rewriteReturnsToAssign lhs tail
          Just (Array.cons head tail')
      | otherwise -> Nothing
