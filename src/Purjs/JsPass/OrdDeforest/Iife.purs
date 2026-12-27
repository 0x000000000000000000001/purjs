-- | Expression-position Ord IIFE deforestation helper for `Purjs.JsPass.OrdDeforest`.
-- | Rewrites single-use `(() => { if ($c === 0) ... })()` consumers of primitive
-- | `ord<Prim>.compare(a)(b)` into direct IEEE-754-safe ternary/branch expressions
-- | (e.g. `Data.Ord.min`, `max`, `clamp`, and non-tail `case compare x y of`).
module Purjs.JsPass.OrdDeforest.Iife
  ( replaceOrdIifeInStmts
  , matchInlineOrdTernary
  , collapseOrdTernary
  , matchOrdTagTernary
  , isOrdCtor
  , extractOrdTag
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsObjElem(..)
  , JsStmt(..)
  )
import Purjs.JsPass.AstUtil (countLocalRefsExpr, isSimpleAtom)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

isOrdCtor :: String -> JsExpr -> Boolean
isOrdCtor ctor = case _ of
  JsVar (Qualified (Just (ModuleName "Data.Ordering")) (JsUserIdent (Ident name))) -> name == ctor
  _ -> false

-- | Match an already-inlined primitive compare ternary:
-- | `a < b ? LT : a === b ? EQ : GT` (preserving exact IEEE-754 semantics).
matchInlineOrdTernary :: JsExpr -> Maybe { lhs :: JsExpr, rhs :: JsExpr }
matchInlineOrdTernary = case _ of
  JsTernary (JsBinary JsLt a b) lt (JsTernary (JsBinary JsEq a2 b2) eq_ gt)
    | a == a2 && b == b2
    , isOrdCtor "LT" lt && isOrdCtor "EQ" eq_ && isOrdCtor "GT" gt ->
        Just { lhs: a, rhs: b }
  _ -> Nothing

-- | Collapse redundant adjacent arms in `a < b ? t : a === b ? e : f`:
-- | - `e == f` -> `a < b ? t : e` (exact IEEE-754 including NaN and -0.0)
-- | - `t == e` -> `a <= b ? t : f` (exact IEEE-754 including NaN and -0.0)
collapseOrdTernary :: JsExpr -> JsExpr
collapseOrdTernary = case _ of
  JsTernary (JsBinary JsLt a b) t (JsTernary (JsBinary JsEq a2 b2) e f)
    | a == a2 && b == b2 && isSimpleAtom a && isSimpleAtom b ->
        if e == f then JsTernary (JsBinary JsLt a b) t e
        else if t == e then JsTernary (JsBinary JsLte a b) t f
        else JsTernary (JsBinary JsLt a b) t (JsTernary (JsBinary JsEq a2 b2) e f)
  other -> other

-- | Match a 3-way tag ternary consumer of `cmpId`:
-- | `cmpId === t1 ? e1 : cmpId === t2 ? e2 : (cmpId === t3 ? e3 : $runtime.fail())`
-- | or `cmpId === t1 ? e1 : cmpId === t2 ? e2 : e3`.
matchOrdTagTernary
  :: JsIdent -> JsExpr -> Maybe { lt :: JsExpr, gt :: JsExpr, eq :: JsExpr }
matchOrdTagTernary cmpId = case _ of
  JsTernary g1 e1 (JsTernary g2 e2 rest)
    | Just t1 <- matchTagEq cmpId g1
    , Just t2 <- matchTagEq cmpId g2
    , t1 /= t2 -> do
        Tuple t3 e3 <- case rest of
          JsTernary g3 e3 (JsRuntimeCall "fail" [])
            | Just t3 <- matchTagEq cmpId g3, t3 /= t1 && t3 /= t2 -> Just (Tuple t3 e3)
          _ -> Just (Tuple (3 - t1 - t2) rest)
        if
          countLocalRefsExpr cmpId e1 + countLocalRefsExpr cmpId e2 + countLocalRefsExpr cmpId e3 >
            0 then
          Nothing
        else
          let
            pick t =
              if t == t1 then Just e1
              else if t == t2 then Just e2
              else if t == t3 then Just e3
              else Nothing
          in
            do
              lt <- pick 0
              gt <- pick 1
              eq_ <- pick 2
              Just { lt, gt, eq: eq_ }
  _ -> Nothing

matchTagEq :: JsIdent -> JsExpr -> Maybe Int
matchTagEq cmpId = case _ of
  JsBinary JsEq (JsVar (Qualified Nothing id)) tagExpr | id == cmpId -> extractOrdTag tagExpr
  _ -> Nothing

extractOrdTag :: JsExpr -> Maybe Int
extractOrdTag = case _ of
  JsInt n | n >= 0 && n <= 2 -> Just n
  JsComment _ (JsInt n) | n >= 0 && n <= 2 -> Just n
  _ -> Nothing

type ReplaceResult a = { count :: Int, value :: a }

replaceOrdIifeInStmts
  :: (Array JsStmt -> Maybe JsExpr)
  -> (JsExpr -> Maybe JsExpr)
  -> Array JsStmt
  -> { count :: Int, stmts :: Array JsStmt }
replaceOrdIifeInStmts matchIife matchTern =
  foldl step { count: 0, stmts: [] }
  where
  step acc stmt =
    let
      r = rwStmt matchIife matchTern stmt
    in
      { count: acc.count + r.count, stmts: Array.snoc acc.stmts r.value }

rwStmt
  :: (Array JsStmt -> Maybe JsExpr)
  -> (JsExpr -> Maybe JsExpr)
  -> JsStmt
  -> ReplaceResult JsStmt
rwStmt matchIife matchTern = case _ of
  JsConst bs ->
    let
      r = rwBinds matchIife matchTern (NonEmptyArray.toArray bs)
    in
      { count: r.count
      , value: case NonEmptyArray.fromArray r.value of
          Just ne -> JsConst ne
          Nothing -> JsConst bs
      }
  JsLet bs ->
    let
      r = rwLetBinds matchIife matchTern (NonEmptyArray.toArray bs)
    in
      { count: r.count
      , value: case NonEmptyArray.fromArray r.value of
          Just ne -> JsLet ne
          Nothing -> JsLet bs
      }
  JsExprStmt e ->
    let
      r = rwExpr matchIife matchTern e
    in
      { count: r.count, value: JsExprStmt r.value }
  JsReturn (Just e) ->
    let
      r = rwExpr matchIife matchTern e
    in
      { count: r.count, value: JsReturn (Just r.value) }
  JsIf c t f ->
    let
      rc = rwExpr matchIife matchTern c
    in
      { count: rc.count, value: JsIf rc.value t f }
  JsFor r ->
    let
      ri = rwExpr matchIife matchTern r.initExpr
      re = case r.endIdent of
        Nothing -> { count: 0, value: Nothing }
        Just (Tuple id e) -> mapRes (Just <<< Tuple id) (rwExpr matchIife matchTern e)
    in
      { count: ri.count + re.count
      , value: JsFor r { initExpr = ri.value, endIdent = re.value }
      }
  other -> { count: 0, value: other }

rwLetBinds
  :: (Array JsStmt -> Maybe JsExpr)
  -> (JsExpr -> Maybe JsExpr)
  -> Array (Tuple JsIdent (Maybe JsExpr))
  -> ReplaceResult (Array (Tuple JsIdent (Maybe JsExpr)))
rwLetBinds matchIife matchTern = foldl
  ( \acc (Tuple id mb) -> case mb of
      Nothing -> acc { value = Array.snoc acc.value (Tuple id Nothing) }
      Just e ->
        let
          r = rwExpr matchIife matchTern e
        in
          { count: acc.count + r.count, value: Array.snoc acc.value (Tuple id (Just r.value)) }
  )
  { count: 0, value: [] }

rwBinds
  :: (Array JsStmt -> Maybe JsExpr)
  -> (JsExpr -> Maybe JsExpr)
  -> Array (Tuple JsIdent JsExpr)
  -> ReplaceResult (Array (Tuple JsIdent JsExpr))
rwBinds matchIife matchTern = foldl
  ( \acc (Tuple id e) ->
      let
        r = rwExpr matchIife matchTern e
      in
        { count: acc.count + r.count, value: Array.snoc acc.value (Tuple id r.value) }
  )
  { count: 0, value: [] }

rwExpr
  :: (Array JsStmt -> Maybe JsExpr)
  -> (JsExpr -> Maybe JsExpr)
  -> JsExpr
  -> ReplaceResult JsExpr
rwExpr matchIife matchTern expr = case expr of
  JsCall (JsArrow [] body) []
    | Just replacement <- matchIife body ->
        { count: 1, value: replacement }
  JsTernary _ _ _
    | Just replacement <- matchTern expr ->
        { count: 1, value: replacement }
  JsBinary op a b -> rwPair (\x y -> JsBinary op x y) a b
  JsUnary op a -> rwOne (JsUnary op) a
  JsTernary c t f ->
    let
      rc = rwExpr matchIife matchTern c
      rt = rwExpr matchIife matchTern t
      rf = rwExpr matchIife matchTern f
    in
      { count: rc.count + rt.count + rf.count, value: JsTernary rc.value rt.value rf.value }
  JsCall fn args ->
    let
      rf = rwExpr matchIife matchTern fn
      ra = rwArr matchIife matchTern args
    in
      { count: rf.count + ra.count, value: JsCall rf.value ra.value }
  JsRuntimeCall h args -> mapRes (JsRuntimeCall h) (rwExprs matchIife matchTern args)
  JsIntrinsic op args -> mapRes (JsIntrinsic op) (rwExprs matchIife matchTern args)
  JsArray args -> mapRes JsArray (rwArr matchIife matchTern args)
  JsObject props -> mapRes JsObject (rwObj matchIife matchTern props)
  JsAssign a b -> rwPair JsAssign a b
  JsProp e p -> rwOne (\x -> JsProp x p) e
  JsIndex a b -> rwPair JsIndex a b
  JsSeq es -> mapRes JsSeq (rwExprs matchIife matchTern es)
  JsPure e -> rwOne JsPure e
  JsComment l e -> rwOne (JsComment l) e
  _ -> { count: 0, value: expr }
  where
  rwOne f a = mapRes f (rwExpr matchIife matchTern a)
  rwPair f a b =
    let
      ra = rwExpr matchIife matchTern a
      rb = rwExpr matchIife matchTern b
    in
      { count: ra.count + rb.count, value: f ra.value rb.value }

mapRes :: forall a b. (a -> b) -> ReplaceResult a -> ReplaceResult b
mapRes f r = { count: r.count, value: f r.value }

rwArr
  :: (Array JsStmt -> Maybe JsExpr)
  -> (JsExpr -> Maybe JsExpr)
  -> Array JsArrayElem
  -> ReplaceResult (Array JsArrayElem)
rwArr matchIife matchTern = foldl
  ( \acc el -> case el of
      JsArrayVal e -> step acc JsArrayVal (rwExpr matchIife matchTern e)
      JsArraySpread e -> step acc JsArraySpread (rwExpr matchIife matchTern e)
  )
  { count: 0, value: [] }
  where
  step acc wrap r = { count: acc.count + r.count, value: Array.snoc acc.value (wrap r.value) }

rwObj
  :: (Array JsStmt -> Maybe JsExpr)
  -> (JsExpr -> Maybe JsExpr)
  -> Array JsObjElem
  -> ReplaceResult (Array JsObjElem)
rwObj matchIife matchTern = foldl
  ( \acc el -> case el of
      JsObjProp k e -> step acc (JsObjProp k) (rwExpr matchIife matchTern e)
      JsObjSpread e -> step acc JsObjSpread (rwExpr matchIife matchTern e)
  )
  { count: 0, value: [] }
  where
  step acc wrap r = { count: acc.count + r.count, value: Array.snoc acc.value (wrap r.value) }

rwExprs
  :: (Array JsStmt -> Maybe JsExpr)
  -> (JsExpr -> Maybe JsExpr)
  -> Array JsExpr
  -> ReplaceResult (Array JsExpr)
rwExprs matchIife matchTern = foldl
  ( \acc e ->
      let
        r = rwExpr matchIife matchTern e
      in
        { count: acc.count + r.count, value: Array.snoc acc.value r.value }
  )
  { count: 0, value: [] }
