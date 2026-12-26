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
import Data.Maybe (Maybe(..), fromMaybe)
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
  ( countLocalRefsStmts
  , isSimpleAtom
  , mapBlocksBottomUpOpt
  , mapExprsBottomUpOpt
  )
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

run :: Array JsStmt -> Array JsStmt
run stmts = fromMaybe stmts (runOpt stmts)

runOpt :: Array JsStmt -> Maybe (Array JsStmt)
runOpt stmts =
  case mapBlocksBottomUpOpt false rewriteBlockOpt stmts of
    Nothing -> mapExprsBottomUpOpt hoistStandaloneOrdOpt stmts
    Just s1 -> Just (fromMaybe s1 (mapExprsBottomUpOpt hoistStandaloneOrdOpt s1))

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

isOrderingCtor :: String -> JsExpr -> Boolean
isOrderingCtor ctor = case _ of
  JsVar (Qualified (Just (ModuleName "Data.Ordering")) (JsUserIdent (Ident name))) -> name == ctor
  _ -> false

-- | Match `Data_Ord.ord<Prim>Impl(LT)(EQ)(GT)`.
matchOrdImpl3 :: JsExpr -> Maybe PrimOrdKind
matchOrdImpl3 = case _ of
  JsCall
    ( JsCall
        (JsCall fn [ JsArrayVal lt ])
        [ JsArrayVal eq_ ]
    )
    [ JsArrayVal gt ]
    | isOrderingCtor "LT" lt
    , isOrderingCtor "EQ" eq_
    , isOrderingCtor "GT" gt ->
        matchOrdImplFn fn
  _ -> Nothing

-- | Match `ord<Prim>Impl(LT)(EQ)(GT)(a)(b)` or `ord<Prim>.compare(a)(b)`.
matchPrimCompare2 :: JsExpr -> Maybe { kind :: PrimOrdKind, lhs :: JsExpr, rhs :: JsExpr }
matchPrimCompare2 = case _ of
  JsCall (JsCall base [ JsArrayVal lhs ]) [ JsArrayVal rhs ] ->
    case matchOrdImpl3 base of
      Just kind -> Just { kind, lhs, rhs }
      Nothing -> case matchOrdDictCompare base of
        Just kind -> Just { kind, lhs, rhs }
        Nothing -> Nothing
  _ -> Nothing

-- | Replace any remaining standalone `ord<Prim>Impl(LT)(EQ)(GT)` with `ord<Prim>.compare`
-- | and direct `ord<Prim>Impl(LT)(EQ)(GT)(a)(b) === 0/1/2` comparisons.
hoistStandaloneOrdOpt :: JsExpr -> Maybe JsExpr
hoistStandaloneOrdOpt expr = case expr of
  JsBinary JsEq lhs rhs
    | Just cmp <- matchPrimCompare2 lhs
    , Just tag <- extractOrdTag rhs ->
        case tag of
          0 -> Just (JsBinary JsLt cmp.lhs cmp.rhs)
          2 -> Just (JsBinary JsEq cmp.lhs cmp.rhs)
          1 | cmp.kind /= PrimNumber -> Just (JsBinary JsGt cmp.lhs cmp.rhs)
          _ -> Nothing
  _ -> case matchOrdImpl3 expr of
    Just kind ->
      Just
        ( JsProp
            ( JsVar
                (Qualified (Just (ModuleName "Data.Ord")) (JsUserIdent (Ident (ordDictName kind))))
            )
            "compare"
        )
    Nothing -> Nothing

extractOrdTag :: JsExpr -> Maybe Int
extractOrdTag = case _ of
  JsInt n | n >= 0 && n <= 2 -> Just n
  JsComment _ (JsInt n) | n >= 0 && n <= 2 -> Just n
  _ -> Nothing

rewriteBlockOpt :: Array JsStmt -> Maybe (Array JsStmt)
rewriteBlockOpt stmts = scan 0
  where
  len = Array.length stmts

  scan ix
    | ix >= len = Nothing
    | otherwise = case tryDeforestAt ix of
        Just { nextIx, emitted } -> Just (go nextIx (Array.slice 0 ix stmts <> emitted))
        Nothing -> scan (ix + 1)

  go ix acc
    | ix >= len = acc
    | otherwise = case tryDeforestAt ix of
        Just { nextIx, emitted } -> go nextIx (acc <> emitted)
        Nothing -> case Array.index stmts ix of
          Just s -> go (ix + 1) (Array.snoc acc s)
          Nothing -> acc

  tryDeforestAt ix = do
    stmt0 <- Array.index stmts ix
    Tuple cmpId cmp <- matchCmpBind stmt0
    stmt1 <- Array.index stmts (ix + 1)
    Tuple tag1 body1 <- matchOrdTagIf cmpId stmt1
    stmt2 <- Array.index stmts (ix + 2)
    Tuple tag2 body2 <- matchOrdTagIf cmpId stmt2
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
                nextIx = if hasFail then after3 + 1 else after3
                restStmts = Array.drop nextIx stmts
              if countLocalRefsStmts cmpId restStmts > 0 then Nothing
              else do
                bodies <- assign3 tag1 body1 tag2 body2 tag3 body3
                Just { nextIx, emitted: emitOrdIfElse cmpId cmp bodies }
        _ -> do
          -- 2 explicit `if`s and the rest of the block is the 3rd tag's branch.
          let
            restStmts = Array.drop (ix + 3) stmts
            missingTag = 3 - tag1 - tag2
          if Array.null restStmts || countLocalRefsStmts cmpId restStmts > 0 then Nothing
          else do
            bodies <- assign3 tag1 body1 tag2 body2 missingTag restStmts
            Just { nextIx: len, emitted: emitOrdIfElse cmpId cmp bodies }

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
-- | binding non-atomic operands once so side effects and NaN semantics are exact.
emitOrdIfElse
  :: JsIdent
  -> { kind :: PrimOrdKind, lhs :: JsExpr, rhs :: JsExpr }
  -> OrdBodies
  -> Array JsStmt
emitOrdIfElse cmpId cmp bodies =
  let
    base = identToString cmpId
    lhsBind =
      if isSimpleAtom cmp.lhs then { stmts: [], expr: cmp.lhs }
      else
        let
          id = JsGenIdent (base <> "$l")
        in
          { stmts: [ JsConst (NonEmptyArray.singleton (Tuple id cmp.lhs)) ]
          , expr: JsVar (Qualified Nothing id)
          }
    rhsBind =
      if isSimpleAtom cmp.rhs then { stmts: [], expr: cmp.rhs }
      else
        let
          id = JsGenIdent (base <> "$r")
        in
          { stmts: [ JsConst (NonEmptyArray.singleton (Tuple id cmp.rhs)) ]
          , expr: JsVar (Qualified Nothing id)
          }
    condLt = JsBinary JsLt lhsBind.expr rhsBind.expr
    condEq = JsBinary JsEq lhsBind.expr rhsBind.expr
    branch = JsIf condLt bodies.lt [ JsIf condEq bodies.eq bodies.gt ]
  in
    lhsBind.stmts <> rhsBind.stmts <> [ branch ]
