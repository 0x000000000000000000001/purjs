-- | Scalar splitting for `let m; if (c) { ... m = <ctor/ternary>; } else { ... m = <ctor/ternary>; }`
-- | 1-nullary + 1-payload sum types (e.g. `Maybe Char` from `peekChar` in parser
-- | loops), eliminating per-character `{ _1: char }` heap allocations.
module Purjs.JsPass.MaybeDeforest.LetSplit
  ( tryLetBranchSplit
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Foldable (all, foldl)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsExpr(..)
  , JsIdent
  , JsStmt(..)
  , JsUnaryOp(..)
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsExpr
  , countLocalRefsStmts
  , isPureExpr
  , mutatedVarsInStmts
  )
import Purjs.JsPass.MaybeDeforest.CtorMatch (CtorApp, extractCtorApp)
import Purjs.JsPass.MaybeDeforest.Fields (countFieldReads)
import Purjs.JsPass.MaybeDeforest.ScalarSplit (onlyTagAndField1, rewriteTagAndField1)
import Purjs.JsPass.Scope (allBoundInStmts, pickFresh)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type TagPair =
  { payloadTag :: Int
  , nullaryTag :: Int
  }

tryLetBranchSplit
  :: Set JsIdent
  -> (Array JsStmt -> Array JsStmt)
  -> Array JsStmt
  -> Int
  -> Maybe { nextIx :: Int, emitted :: Array JsStmt }
tryLetBranchSplit used rw stmts ix = do
  stmt0 <- Array.index stmts ix
  stmt1 <- Array.index stmts (ix + 1)
  tmpId <- case stmt0 of
    JsLet bs | [ Tuple id Nothing ] <- NEA.toArray bs -> Just id
    _ -> Nothing
  Tuple cond (Tuple tStmts fStmts) <- case stmt1 of
    JsIf c t f | not (Array.null f) -> Just (Tuple c (Tuple t f))
    _ -> Nothing
  let rest = Array.drop (ix + 2) stmts
  if
    countLocalRefsExpr tmpId cond > 0
      || Set.member tmpId (allBoundInStmts rest)
      || Set.member tmpId (mutatedVarsInStmts rest) then
    Nothing
  else do
    tPair <- collectAssignPair tmpId tStmts
    fPair <- collectAssignPair tmpId fStmts
    pair <- mergeTagPair tPair fPair
    if not (onlyTagAndField1 tmpId pair.payloadTag pair.nullaryTag rest) then Nothing
    else do
      let
        okId = pickFresh used (identToString tmpId <> "$ok")
        okVar = JsVar (Qualified Nothing okId)
        vId = pickFresh (Set.insert okId used) (identToString tmpId <> "$v")
        vVar = JsVar (Qualified Nothing vId)
        needsVal = countFieldReads tmpId rest /= Map.empty || hasImpurePayload tmpId tStmts ||
          hasImpurePayload tmpId fStmts
        letDecl =
          if needsVal then JsLet (NEA.cons' (Tuple okId Nothing) [ Tuple vId Nothing ])
          else JsLet (NEA.singleton (Tuple okId Nothing))
        t' = rewriteBranchAssigns tmpId pair okVar (if needsVal then Just vVar else Nothing) tStmts
        f' = rewriteBranchAssigns tmpId pair okVar (if needsVal then Just vVar else Nothing) fStmts
        rest' = rewriteTagAndField1 tmpId pair.payloadTag pair.nullaryTag okVar
          (if needsVal then vVar else JsUndefined)
          rest
      Just
        { nextIx: ix + 2 + Array.length rest
        , emitted: [ letDecl, JsIf cond t' f' ] <> rw rest'
        }

data AssignShape
  = ShapeBoth TagPair
  | ShapeSingle CtorApp

collectAssignPair :: JsIdent -> Array JsStmt -> Maybe AssignShape
collectAssignPair target stmts = do
  shapes <- go stmts
  foldShapes shapes
  where
  go = foldl
    ( \acc s -> do
        a <- acc
        b <- goStmt s
        Just (a <> b)
    )
    (Just [])

  goStmt = case _ of
    JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs) | id == target ->
      if countLocalRefsExpr target rhs > 0 then Nothing
      else classifyRhs rhs
    JsIf c t f
      | countLocalRefsExpr target c == 0 -> do
          a <- go t
          b <- go f
          Just (a <> b)
    s | countLocalRefsStmts target [ s ] == 0 -> Just []
    _ -> Nothing

  classifyRhs = case _ of
    JsTernary _ t f -> do
      ct <- extractCtorApp t
      cf <- extractCtorApp f
      pair <- pairFromCtors ct cf
      Just [ ShapeBoth pair ]
    rhs -> do
      c <- extractCtorApp rhs
      if Array.length c.fields <= 1 then Just [ ShapeSingle c ] else Nothing

pairFromCtors :: CtorApp -> CtorApp -> Maybe TagPair
pairFromCtors c1 c2
  | c1.tag == c2.tag = Nothing
  | Array.length c1.fields == 1 && Array.null c2.fields =
      Just { payloadTag: c1.tag, nullaryTag: c2.tag }
  | Array.null c1.fields && Array.length c2.fields == 1 =
      Just { payloadTag: c2.tag, nullaryTag: c1.tag }
  | otherwise = Nothing

foldShapes :: Array AssignShape -> Maybe AssignShape
foldShapes arr = case Array.uncons arr of
  Nothing -> Nothing
  Just { head, tail } -> foldl (\acc s -> acc >>= (\a -> combineShapes a s)) (Just head) tail

combineShapes :: AssignShape -> AssignShape -> Maybe AssignShape
combineShapes a b = case a, b of
  ShapeBoth p1, ShapeBoth p2 | p1 == p2 -> Just (ShapeBoth p1)
  ShapeBoth p, ShapeSingle c | matchesPair p c -> Just (ShapeBoth p)
  ShapeSingle c, ShapeBoth p | matchesPair p c -> Just (ShapeBoth p)
  ShapeSingle c1, ShapeSingle c2
    | c1.tag == c2.tag && Array.length c1.fields == Array.length c2.fields -> Just (ShapeSingle c1)
    | Just p <- pairFromCtors c1 c2 -> Just (ShapeBoth p)
  _, _ -> Nothing

mergeTagPair :: AssignShape -> AssignShape -> Maybe TagPair
mergeTagPair a b = case combineShapes a b of
  Just (ShapeBoth p) -> Just p
  _ -> Nothing

matchesPair :: TagPair -> CtorApp -> Boolean
matchesPair p c =
  (c.tag == p.payloadTag && Array.length c.fields == 1)
    || (c.tag == p.nullaryTag && Array.null c.fields)

hasImpurePayload :: JsIdent -> Array JsStmt -> Boolean
hasImpurePayload target = not <<< all checkStmt
  where
  checkStmt = case _ of
    JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs) | id == target -> checkRhs rhs
    JsIf _ t f -> all checkStmt t && all checkStmt f
    _ -> true

  checkRhs = case _ of
    JsTernary _ t f -> checkRhs t && checkRhs f
    rhs -> case extractCtorApp rhs of
      Just c -> all isPureExpr c.fields
      Nothing -> false

rewriteBranchAssigns
  :: JsIdent -> TagPair -> JsExpr -> Maybe JsExpr -> Array JsStmt -> Array JsStmt
rewriteBranchAssigns target pair okVar mbValVar = Array.concatMap rwStmt
  where
  rwStmt = case _ of
    JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs) | id == target ->
      emitAssign rhs
    JsIf c t f ->
      [ JsIf c
          (rewriteBranchAssigns target pair okVar mbValVar t)
          (rewriteBranchAssigns target pair okVar mbValVar f)
      ]
    other -> [ other ]

  emitAssign = case _ of
    JsTernary cond t f
      | Just ct <- extractCtorApp t
      , Just cf <- extractCtorApp f ->
          case ct.fields, cf.fields of
            [ fe ], [] ->
              emitCondAssign cond fe
            [], [ fe ] ->
              emitCondAssign (JsUnary JsNot cond) fe
            _, _ -> [ JsExprStmt (JsAssign okVar (JsBool false)) ]
    rhs | Just c <- extractCtorApp rhs ->
      if c.tag == pair.payloadTag then
        case c.fields, mbValVar of
          [ fe ], Just vVar ->
            [ JsExprStmt (JsAssign okVar (JsBool true)), JsExprStmt (JsAssign vVar fe) ]
          _, _ -> [ JsExprStmt (JsAssign okVar (JsBool true)) ]
      else
        [ JsExprStmt (JsAssign okVar (JsBool false)) ]
    _ -> []

  emitCondAssign cond fe = case mbValVar of
    Just vVar ->
      [ JsExprStmt (JsAssign okVar cond)
      , JsIf okVar [ JsExprStmt (JsAssign vVar fe) ] []
      ]
    Nothing ->
      [ JsExprStmt (JsAssign okVar cond) ]
