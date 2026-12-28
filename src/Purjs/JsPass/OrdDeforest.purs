-- | Primitive Ord deforestation and constant comparator hoisting:
-- | 1. Rewrites standalone `Data_Ord.ord<Prim>Impl(LT)(EQ)(GT)` into the
-- |    pre-allocated constant `Data_Ord.ord<Prim>.compare` (avoiding per-call
-- |    closure allocation in loops and `sortBy` calls).
-- | 2. Deforests `const $c = ord<Prim>Impl(LT)(EQ)(GT)(a)(b)` (or
-- |    `ord<Prim>.compare(a)(b)`) followed by tag checks on `$c === 0/1/2` into
-- |    exact IEEE-754-safe `if (a < b) { LT } else if (a === b) { EQ } else { GT }`
-- |    (preserving `Data.Ord/foreign.js` NaN and `-0.0` behavior across Int,
-- |    Number, String, Char, and Boolean).
module Purjs.JsPass.OrdDeforest
  ( run
  , runOpt
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsStmt(..)
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( cannotFallThrough
  , countLocalRefsStmts
  , isSimpleAtom
  , localRefsInExpr
  , localRefsInStmts
  , mapArrayOpt
  , mapBlocksBottomUpOpt
  , mapExprsBottomUpOpt
  , mutatedVarsInStmts
  )
import Purjs.JsPass.OrdDeforest.Iife
  ( collapseOrdTernary
  , extractOrdTag
  , isOrdCtor
  , matchInlineOrdTernary
  , matchOrdTagTernary
  , replaceOrdIifeInStmts
  )
import Purjs.JsPass.Scope (allBoundInExpr, allBoundInStmts, pickFresh)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

run :: Array JsStmt -> Array JsStmt
run stmts = fromMaybe stmts (runOpt stmts)

runOpt :: Array JsStmt -> Maybe (Array JsStmt)
runOpt stmts = mapArrayOpt (runTopStmtOpt (topLevelLets stmts)) stmts
  where
  runTopStmtOpt topMut stmt =
    let
      mutated = Set.union topMut (mutatedVarsInStmts [ stmt ])
      m1 = mapBlocksBottomUpOpt false (rewriteBlockOpt mutated) [ stmt ]
      s1 = fromMaybe [ stmt ] m1
      m2 = mapExprsBottomUpOpt hoistStandaloneOrdOpt s1
    in
      case m1, m2 of
        Nothing, Nothing -> Nothing
        _, Just [ s' ] -> Just s'
        Just [ s' ], Nothing -> Just s'
        _, _ -> Nothing

topLevelLets :: Array JsStmt -> Set JsIdent
topLevelLets = foldl step Set.empty
  where
  step acc = case _ of
    JsLet bs -> foldl (\s (Tuple id _) -> Set.insert id s) acc bs
    _ -> acc

data PrimOrdKind = PrimInt | PrimNumber | PrimString | PrimChar | PrimBoolean

derive instance Eq PrimOrdKind

ordDictName :: PrimOrdKind -> String
ordDictName = case _ of
  PrimInt -> "ordInt"
  PrimNumber -> "ordNumber"
  PrimString -> "ordString"
  PrimChar -> "ordChar"
  PrimBoolean -> "ordBoolean"

matchOrdImplFn :: JsExpr -> Maybe PrimOrdKind
matchOrdImplFn = case _ of
  JsVar (Qualified (Just (ModuleName "Data.Ord")) (JsUserIdent (Ident name))) -> case name of
    "ordIntImpl" -> Just PrimInt
    "ordNumberImpl" -> Just PrimNumber
    "ordStringImpl" -> Just PrimString
    "ordCharImpl" -> Just PrimChar
    "ordBooleanImpl" -> Just PrimBoolean
    _ -> Nothing
  _ -> Nothing

matchOrdDictCompare :: JsExpr -> Maybe PrimOrdKind
matchOrdDictCompare = case _ of
  JsProp (JsVar (Qualified (Just (ModuleName "Data.Ord")) (JsUserIdent (Ident name)))) "compare" ->
    case name of
      "ordInt" -> Just PrimInt
      "ordNumber" -> Just PrimNumber
      "ordString" -> Just PrimString
      "ordChar" -> Just PrimChar
      "ordBoolean" -> Just PrimBoolean
      _ -> Nothing
  _ -> Nothing

matchOrdImpl3 :: JsExpr -> Maybe PrimOrdKind
matchOrdImpl3 = case _ of
  JsCall (JsCall (JsCall fn [ JsArrayVal lt ]) [ JsArrayVal eq_ ]) [ JsArrayVal gt ]
    | isOrdCtor "LT" lt && isOrdCtor "EQ" eq_ && isOrdCtor "GT" gt -> matchOrdImplFn fn
  _ -> Nothing

matchPrimCompare2 :: JsExpr -> Maybe { kind :: PrimOrdKind, lhs :: JsExpr, rhs :: JsExpr }
matchPrimCompare2 = case _ of
  JsCall (JsCall base [ JsArrayVal lhs ]) [ JsArrayVal rhs ] -> case matchOrdImpl3 base of
    Just kind -> Just { kind, lhs, rhs }
    Nothing -> (\kind -> { kind, lhs, rhs }) <$> matchOrdDictCompare base
  expr -> (\{ lhs, rhs } -> { kind: PrimNumber, lhs, rhs }) <$> matchInlineOrdTernary expr

hoistStandaloneOrdOpt :: JsExpr -> Maybe JsExpr
hoistStandaloneOrdOpt expr = case expr of
  JsBinary JsEq lhs rhs | Just cmp <- matchPrimCompare2 lhs, Just tag <- extractOrdTag rhs ->
    case tag of
      0 -> Just (JsBinary JsLt cmp.lhs cmp.rhs)
      2 -> Just (JsBinary JsEq cmp.lhs cmp.rhs)
      1 | cmp.kind /= PrimNumber -> Just (JsBinary JsGt cmp.lhs cmp.rhs)
      _ -> Nothing
  _ -> case matchOrdImpl3 expr of
    Just kind -> Just
      ( JsProp
          ( JsVar
              (Qualified (Just (ModuleName "Data.Ord")) (JsUserIdent (Ident (ordDictName kind))))
          )
          "compare"
      )
    Nothing ->
      let
        collapsed = collapseOrdTernary expr
      in
        if collapsed == expr then Nothing else Just collapsed

rewriteBlock :: Set JsIdent -> Array JsStmt -> Array JsStmt
rewriteBlock mutated stmts = fromMaybe stmts (rewriteBlockOpt mutated stmts)

rewriteBlockOpt :: Set JsIdent -> Array JsStmt -> Maybe (Array JsStmt)
rewriteBlockOpt mutated stmts = scan 0
  where
  len = Array.length stmts

  scan ix
    | ix >= len = Nothing
    | otherwise = case tryDeforestAt stmts len ix of
        Just { nextIx, emitted } -> Just (go nextIx (Array.slice 0 ix stmts <> emitted))
        Nothing -> case tryDeforestIifeAt mutated stmts ix of
          Just { prefix, rest } ->
            Just (Array.slice 0 ix stmts <> prefix <> rewriteBlock mutated rest)
          Nothing -> scan (ix + 1)

  go ix acc
    | ix >= len = acc
    | otherwise = case tryDeforestAt stmts len ix of
        Just { nextIx, emitted } -> go nextIx (acc <> emitted)
        Nothing -> case tryDeforestIifeAt mutated stmts ix of
          Just { prefix, rest } -> acc <> prefix <> rewriteBlock mutated rest
          Nothing -> case Array.index stmts ix of
            Just s -> go (ix + 1) (Array.snoc acc s)
            Nothing -> acc

tryDeforestAt :: Array JsStmt -> Int -> Int -> Maybe { nextIx :: Int, emitted :: Array JsStmt }
tryDeforestAt stmts len ix = do
  stmt0 <- Array.index stmts ix
  Tuple cmpId cmp <- matchCmpBind stmt0
  stmt1 <- Array.index stmts (ix + 1)
  Tuple tag1 body1 <- matchOrdTagIf cmpId stmt1
  stmt2 <- Array.index stmts (ix + 2)
  Tuple tag2 body2 <- matchOrdTagIf cmpId stmt2
  let used = Set.union (allBoundInStmts stmts) (localRefsInStmts stmts)
  if tag1 == tag2 then Nothing
  else
    case Array.index stmts (ix + 3) >>= matchOrdTagIf cmpId of
      Just (Tuple tag3 body3)
        | tag3 /= tag1 && tag3 /= tag2 -> do
            let
              after3 = ix + 4
              hasFail = case Array.index stmts after3 of
                Just (JsExprStmt (JsRuntimeCall "fail" [])) -> true
                _ -> false
              dropFail =
                hasFail && cannotFallThrough body1 && cannotFallThrough body2
                  && cannotFallThrough body3
              nextIx = if dropFail then after3 + 1 else after3
            if countLocalRefsStmts cmpId (Array.drop nextIx stmts) > 0 then Nothing
            else do
              bodies <- assign3 tag1 body1 tag2 body2 tag3 body3
              Just { nextIx, emitted: emitOrdIfElse used cmpId cmp bodies }
      _ -> do
        let restStmts = Array.drop (ix + 3) stmts
        if
          Array.null restStmts
            || not (cannotFallThrough body1 && cannotFallThrough body2)
            || countLocalRefsStmts cmpId restStmts > 0 then Nothing
        else do
          bodies <- assign3 tag1 body1 tag2 body2 (3 - tag1 - tag2) restStmts
          Just { nextIx: len, emitted: emitOrdIfElse used cmpId cmp bodies }

matchCmpBind
  :: JsStmt -> Maybe (Tuple JsIdent { kind :: PrimOrdKind, lhs :: JsExpr, rhs :: JsExpr })
matchCmpBind = case _ of
  JsConst bs | [ Tuple id rhs ] <- NonEmptyArray.toArray bs -> do
    cmp <- matchPrimCompare2 rhs
    Just (Tuple id cmp)
  _ -> Nothing

matchOrdTagIf :: JsIdent -> JsStmt -> Maybe (Tuple Int (Array JsStmt))
matchOrdTagIf target = case _ of
  JsIf (JsBinary JsEq (JsVar (Qualified Nothing id)) tagExpr) body []
    | id == target -> do
        tag <- extractOrdTag tagExpr
        Just (Tuple tag body)
  _ -> Nothing

type OrdBodies =
  { lt :: Array JsStmt
  , gt :: Array JsStmt
  , eq :: Array JsStmt
  }

assign3 :: Int -> Array JsStmt -> Int -> Array JsStmt -> Int -> Array JsStmt -> Maybe OrdBodies
assign3 t1 b1 t2 b2 t3 b3 =
  let
    findTag t =
      if t == t1 then Just b1
      else if t == t2 then Just b2
      else if t == t3 then Just b3
      else Nothing
  in
    do
      lt <- findTag 0
      gt <- findTag 1
      eq_ <- findTag 2
      Just { lt, gt, eq: eq_ }

-- | Emit exact `Data.Ord/foreign.js` ordering (`x < y ? LT : x === y ? EQ : GT`),
-- | collapsing identical adjacent arms (`LT == EQ` -> `<=`, `EQ == GT` -> `<`)
-- | which preserves exact IEEE-754 NaN and `-0.0` semantics across all primitive types.
emitOrdIfElse
  :: Set JsIdent
  -> JsIdent
  -> { kind :: PrimOrdKind, lhs :: JsExpr, rhs :: JsExpr }
  -> OrdBodies
  -> Array JsStmt
emitOrdIfElse used cmpId cmp bodies =
  let
    bound = bindOrdOperands used cmpId false Set.empty cmp.lhs cmp.rhs
  in
    bound.stmts <> emitOrdBranch bound.lhs bound.rhs bodies

emitOrdBranch :: JsExpr -> JsExpr -> OrdBodies -> Array JsStmt
emitOrdBranch lhs rhs bodies
  | bodies.lt == bodies.eq = case bodies.lt, bodies.gt of
      [ JsReturn (Just eL) ], [ JsReturn (Just eG) ] ->
        [ JsReturn (Just (JsTernary (JsBinary JsLte lhs rhs) eL eG)) ]
      _, _ -> [ JsIf (JsBinary JsLte lhs rhs) bodies.lt bodies.gt ]
  | bodies.eq == bodies.gt = case bodies.lt, bodies.gt of
      [ JsReturn (Just eL) ], [ JsReturn (Just eG) ] ->
        [ JsReturn (Just (JsTernary (JsBinary JsLt lhs rhs) eL eG)) ]
      _, _ -> [ JsIf (JsBinary JsLt lhs rhs) bodies.lt bodies.gt ]
  | otherwise =
      [ JsIf (JsBinary JsLt lhs rhs) bodies.lt [ JsIf (JsBinary JsEq lhs rhs) bodies.eq bodies.gt ]
      ]

emitOrdExpr :: JsExpr -> JsExpr -> OrdBodies -> JsExpr
emitOrdExpr lhs rhs bodies
  | bodies.lt == bodies.eq
  , [ JsReturn (Just eL) ] <- bodies.lt
  , [ JsReturn (Just eG) ] <- bodies.gt =
      JsTernary (JsBinary JsLte lhs rhs) eL eG
  | bodies.eq == bodies.gt
  , [ JsReturn (Just eL) ] <- bodies.lt
  , [ JsReturn (Just eG) ] <- bodies.gt =
      JsTernary (JsBinary JsLt lhs rhs) eL eG
  | [ JsReturn (Just eL) ] <- bodies.lt
  , [ JsReturn (Just eE) ] <- bodies.eq
  , [ JsReturn (Just eG) ] <- bodies.gt =
      JsTernary (JsBinary JsLt lhs rhs) eL (JsTernary (JsBinary JsEq lhs rhs) eE eG)
  | otherwise = JsCall (JsArrow [] (emitOrdBranch lhs rhs bodies)) []

bindOrdOperands
  :: Set JsIdent
  -> JsIdent
  -> Boolean
  -> Set JsIdent
  -> JsExpr
  -> JsExpr
  -> { stmts :: Array JsStmt, lhs :: JsExpr, rhs :: JsExpr }
bindOrdOperands used0 cmpId forceMut unsafeIds lhs rhs =
  let
    base = identToString cmpId
    canInline e =
      isSimpleAtom e
        && (not forceMut || Set.isEmpty (Set.intersection (localRefsInExpr e) unsafeIds))
    mk used suf e =
      if canInline e then { used, stmts: [], expr: e }
      else
        let
          id = pickFresh used (base <> suf)
        in
          { used: Set.insert id used
          , stmts: [ JsConst (NonEmptyArray.singleton (Tuple id e)) ]
          , expr: JsVar (Qualified Nothing id)
          }
    l = mk used0 "$l" lhs
    r = mk l.used "$r" rhs
  in
    { stmts: l.stmts <> r.stmts, lhs: l.expr, rhs: r.expr }

-- | Deforest `const $c = ord<Prim>.compare(a)(b)` consumed by an expression
-- | IIFE `(() => { if ($c === 0) ... })()` in the remainder of the block
-- | (the standard shape of non-tail `Data.Ord.min`, `max`, `clamp`, and
-- | expression-position `case compare x y of`).
tryDeforestIifeAt
  :: Set JsIdent -> Array JsStmt -> Int -> Maybe { prefix :: Array JsStmt, rest :: Array JsStmt }
tryDeforestIifeAt mutated stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple cmpId cmp <- matchCmpBind stmt0
  let
    rest = Array.drop (ix + 1) stmts
    unsafeIds = Set.union (allBoundInStmts rest) mutated
    used = Set.unions
      [ allBoundInStmts stmts
      , localRefsInStmts stmts
      , allBoundInExpr cmp.lhs
      , allBoundInExpr cmp.rhs
      ]
    bound = bindOrdOperands used cmpId true unsafeIds cmp.lhs cmp.rhs
    matchIife body = emitOrdExpr bound.lhs bound.rhs <$> matchOrdIifeBody cmpId body
    matchTern e =
      ( \r -> emitOrdExpr bound.lhs bound.rhs
          { lt: [ JsReturn (Just r.lt) ]
          , gt: [ JsReturn (Just r.gt) ]
          , eq: [ JsReturn (Just r.eq) ]
          }
      ) <$> matchOrdTagTernary cmpId e
    rewritten = replaceOrdIifeInStmts matchIife matchTern rest
  if rewritten.count == 1 && countLocalRefsStmts cmpId rewritten.stmts == 0 then
    Just { prefix: bound.stmts, rest: rewritten.stmts }
  else Nothing

matchOrdIifeBody :: JsIdent -> Array JsStmt -> Maybe OrdBodies
matchOrdIifeBody cmpId body = case matchThreeIfs of
  Just b -> Just b
  Nothing -> matchTwoIfsWithTail
  where
  matchThreeIfs = case body of
    [ s1, s2, s3 ] -> do
      Tuple t1 b1 <- matchOrdTagIf cmpId s1
      Tuple t2 b2 <- matchOrdTagIf cmpId s2
      Tuple t3 b3 <- matchOrdTagIf cmpId s3
      if t1 == t2 || t1 == t3 || t2 == t3 then Nothing
      else assignIfNoRef cmpId t1 b1 t2 b2 t3 b3
    [ s1, s2, s3, JsExprStmt (JsRuntimeCall "fail" []) ] -> do
      Tuple t1 b1 <- matchOrdTagIf cmpId s1
      Tuple t2 b2 <- matchOrdTagIf cmpId s2
      Tuple t3 b3 <- matchOrdTagIf cmpId s3
      if
        t1 == t2 || t1 == t3 || t2 == t3
          || not (cannotFallThrough b1 && cannotFallThrough b2 && cannotFallThrough b3) then
        Nothing
      else assignIfNoRef cmpId t1 b1 t2 b2 t3 b3
    _ -> Nothing

  matchTwoIfsWithTail = case Array.index body 0, Array.index body 1 of
    Just s1, Just s2 -> do
      Tuple t1 b1 <- matchOrdTagIf cmpId s1
      Tuple t2 b2 <- matchOrdTagIf cmpId s2
      let tailBody = Array.drop 2 body
      if
        t1 == t2 || Array.null tailBody
          || not (cannotFallThrough b1 && cannotFallThrough b2) then
        Nothing
      else assignIfNoRef cmpId t1 b1 t2 b2 (3 - t1 - t2) tailBody
    _, _ -> Nothing

assignIfNoRef
  :: JsIdent -> Int -> Array JsStmt -> Int -> Array JsStmt -> Int -> Array JsStmt -> Maybe OrdBodies
assignIfNoRef cmpId t1 b1 t2 b2 t3 b3
  | countLocalRefsStmts cmpId b1 + countLocalRefsStmts cmpId b2 + countLocalRefsStmts cmpId b3 > 0 =
      Nothing
  | otherwise = assign3 t1 b1 t2 b2 t3 b3
