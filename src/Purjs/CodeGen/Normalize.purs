-- | Normalize a TAST `NeutralExpr` before TCO analysis and JS codegen:
-- | 1. Expand closed-row `Update`, `Record.Unsafe.Union.unsafeUnionFn`, and
-- |    contract-verified `Record.Builder.copyRecord` into fixed-shape sorted
-- |    `LitRecord` literals (preserving V8 Hidden Classes and allowing chained
-- |    `Record.Builder` operations to fold into a single flat object literal).
-- | 2. Erase `Typed` and `TypeApp` wrappers so `inlineApp` and TCO analysis
-- |    always see the true call spine and lambda arities.
-- | 3. Flatten nested `Abs` and `App` spines exposed by type erasure.
module Purjs.CodeGen.Normalize
  ( normalizeExpr
  , normalizeGroup
  ) where

import Prelude

import Control.Alternative (guard, (<|>))
import Data.Array as Array
import Data.Array.NonEmpty (NonEmptyArray)
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Traversable (mapAccumL)
import Data.Tuple (Tuple(..), fst, snd)
import Purjs.CodeGen.Normalize.EffectDesugar as EffectDesugar
import Purjs.CodeGen.TailBool as TailBool
import PureScript.Backend.Optimizer.Convert (BackendBindingGroup)
import PureScript.Backend.Optimizer.CoreFn
  ( ExprType(ADT, Record, Row)
  , Ident(..)
  , Literal(..)
  , ModuleName(..)
  , Prop(..)
  , Qualified(..)
  )
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax
  ( BackendAccessor(..)
  , BackendSyntax(..)
  , Level(..)
  )

normalizeGroup
  :: ModuleName
  -> Boolean
  -> Set ModuleName
  -> BackendBindingGroup Ident NeutralExpr
  -> BackendBindingGroup Ident NeutralExpr
normalizeGroup modName devMode verifiedContracts g =
  TailBool.desugarGroup modName
    (g { bindings = map (map (normalizeExpr devMode verifiedContracts)) g.bindings })

normalizeExpr :: Boolean -> Set ModuleName -> NeutralExpr -> NeutralExpr
normalizeExpr devMode verifiedContracts root =
  if devMode then goDev root
  else
    let
      Tuple lvl1 expr1 = go (Set.member (ModuleName "Record.Builder") verifiedContracts) Map.empty
        (maxExprLevel root + 1)
        root
    in
      snd (EffectDesugar.desugarEffects lvl1 expr1)

goDev :: NeutralExpr -> NeutralExpr
goDev (NeutralExpr expr) = case expr of
  Typed _ inner -> goDev inner
  TypeApp inner _ -> goDev inner
  Abs args1 body -> case goDev body of
    NeutralExpr (Abs args2 inner) -> NeutralExpr (Abs (args1 <> args2) inner)
    body' -> NeutralExpr (Abs args1 body')
  App fn args1 ->
    let
      fn' = goDev fn
      args1' = map goDev args1
    in
      case fn' of
        NeutralExpr (App fn0 args0) -> NeutralExpr (App fn0 (args0 <> args1'))
        _ -> NeutralExpr (App fn' args1')
  _ -> NeutralExpr (map goDev expr)

go :: Boolean -> Map Level ExprType -> Int -> NeutralExpr -> Tuple Int NeutralExpr
go hasRB envTys nextLvl (NeutralExpr expr) = case expr of
  Typed ty inner ->
    case
      expandClosedUpdate hasRB envTys nextLvl ty inner
        <|> expandTypedCopyRecord hasRB envTys nextLvl ty inner
      of
      Just res -> res
      Nothing -> go hasRB envTys nextLvl inner
  TypeApp inner _ ->
    go hasRB envTys nextLvl inner
  Update base props
    | Just ty <- extractExprType envTys base
    , Just res <- expandClosedUpdateFields hasRB envTys nextLvl ty base props ->
        res
  Let ident lvl val body ->
    let
      envTys' = case extractExprType envTys val of
        Just ty -> Map.insert lvl ty envTys
        Nothing -> envTys
      Tuple lvl1 val' = go hasRB envTys nextLvl val
      Tuple lvl2 body' = go hasRB envTys' lvl1 body
    in
      Tuple lvl2 (NeutralExpr (Let ident lvl val' body'))
  UncurriedApp fn args
    | [ l, r ] <- args
    , isUnsafeUnionFn fn
    , Just res <- expandClosedUnion hasRB envTys nextLvl l r ->
        res
  Abs args1 body ->
    let
      Tuple lvl1 body' = go hasRB envTys nextLvl body
    in
      case body' of
        NeutralExpr (Abs args2 inner) -> Tuple lvl1 (NeutralExpr (Abs (args1 <> args2) inner))
        _ -> Tuple lvl1 (NeutralExpr (Abs args1 body'))
  App fn args1
    | hasRB
    , [ r ] <- NonEmptyArray.toArray args1
    , Just res <- expandCopyRecordApp hasRB envTys nextLvl Nothing fn r ->
        res
    | otherwise ->
        let
          Tuple lvl1 fn' = go hasRB envTys nextLvl fn
          Tuple lvl2 args1' = goNonEmpty hasRB envTys lvl1 args1
        in
          case fn' of
            NeutralExpr (App fn0 args0) -> Tuple lvl2 (NeutralExpr (App fn0 (args0 <> args1')))
            _ -> Tuple lvl2 (NeutralExpr (App fn' args1'))
  _ ->
    let
      res = mapAccumL
        (\l e -> let Tuple l' e' = go hasRB envTys l e in { accum: l', value: e' })
        nextLvl
        expr
    in
      Tuple res.accum (NeutralExpr res.value)

goNonEmpty
  :: Boolean
  -> Map Level ExprType
  -> Int
  -> NonEmptyArray NeutralExpr
  -> Tuple Int (NonEmptyArray NeutralExpr)
goNonEmpty hasRB envTys lvl xs =
  let
    res = mapAccumL (\l e -> let Tuple l' e' = go hasRB envTys l e in { accum: l', value: e' }) lvl
      xs
  in
    Tuple res.accum res.value

expandClosedUpdate
  :: Boolean
  -> Map Level ExprType
  -> Int
  -> ExprType
  -> NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
expandClosedUpdate hasRB envTys nextLvl outerTy inner = case peelTypedAndTypeApp outerTy inner of
  Tuple ty (NeutralExpr (Update base props)) ->
    expandClosedUpdateFields hasRB envTys nextLvl ty base props
  _ -> Nothing

expandClosedUpdateFields
  :: Boolean
  -> Map Level ExprType
  -> Int
  -> ExprType
  -> NeutralExpr
  -> Array (Prop NeutralExpr)
  -> Maybe (Tuple Int NeutralExpr)
expandClosedUpdateFields hasRB envTys nextLvl ty base props = do
  fields <- closedRecordFieldNames ty
  let fieldSet = Set.fromFoldable fields
  guard (all (\(Prop k _) -> Set.member k fieldSet) props)
  let
    Tuple lvl1 baseNorm = go hasRB envTys nextLvl base
    Tuple lvl2 propsNorm =
      let
        r = mapAccumL
          ( \l (Prop k v) ->
              let
                Tuple l' v' = go hasRB envTys l v
              in
                { accum: l', value: Prop k v' }
          )
          lvl1
          props
      in
        Tuple r.accum r.value
    updMap = foldl (\m (Prop k v) -> Map.insert k v m) Map.empty propsNorm
    mkRecord refExpr =
      NeutralExpr $ Lit $ LitRecord $
        map
          ( \k -> case Map.lookup k updMap of
              Just v -> Prop k v
              Nothing -> Prop k (NeutralExpr (Accessor refExpr (GetProp k)))
          )
          fields
    Tuple lvl3 { ref, wrap } = bindIfNonLocal lvl2 baseNorm
  Just (Tuple lvl3 (wrap (mkRecord ref)))

expandTypedCopyRecord
  :: Boolean
  -> Map Level ExprType
  -> Int
  -> ExprType
  -> NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
expandTypedCopyRecord hasRB envTys nextLvl outerTy inner
  | not hasRB = Nothing
  | otherwise = case peelTypedAndTypeApp outerTy inner of
      Tuple ty (NeutralExpr (App fn args1)) | [ r ] <- NonEmptyArray.toArray args1 ->
        expandCopyRecordApp hasRB envTys nextLvl (Just ty) fn r
      _ -> Nothing

expandCopyRecordApp
  :: Boolean
  -> Map Level ExprType
  -> Int
  -> Maybe ExprType
  -> NeutralExpr
  -> NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
expandCopyRecordApp hasRB envTys nextLvl mbOuterTy fn r = do
  guard (isCopyRecordFn fn)
  fields <- (mbOuterTy >>= closedRecordFieldNames)
    <|> extractCopyRecordTypeAppFields fn
    <|> extractClosedRecordFields envTys r
  let
    Tuple lvl1 rNorm = go hasRB envTys nextLvl r
    Tuple lvl2 { ref, wrap } = bindIfNonLocal lvl1 rNorm
    recExpr = NeutralExpr $ Lit $ LitRecord $
      map (\k -> Prop k (NeutralExpr (Accessor ref (GetProp k)))) fields
  Just (Tuple lvl2 (wrap recExpr))

expandClosedUnion
  :: Boolean
  -> Map Level ExprType
  -> Int
  -> NeutralExpr
  -> NeutralExpr
  -> Maybe (Tuple Int NeutralExpr)
expandClosedUnion hasRB envTys nextLvl l r = do
  fieldsL <- extractClosedRecordFields envTys l
  fieldsR <- extractClosedRecordFields envTys r
  let
    setL = Set.fromFoldable fieldsL
    allKeys = Array.sort (Array.nub (fieldsL <> fieldsR))
  guard (Array.length allKeys <= 64)
  let
    Tuple lvl1 lNorm = go hasRB envTys nextLvl l
    Tuple lvl2 rNorm = go hasRB envTys lvl1 r
    Tuple lvl3 { ref: lRef, wrap: wrapL } = bindIfNonLocal lvl2 lNorm
    Tuple lvl4 { ref: rRef, wrap: wrapR } = bindIfNonLocal lvl3 rNorm
    recExpr =
      NeutralExpr $ Lit $ LitRecord $
        map
          ( \k ->
              if Set.member k setL then
                Prop k (NeutralExpr (Accessor lRef (GetProp k)))
              else
                Prop k (NeutralExpr (Accessor rRef (GetProp k)))
          )
          allKeys
  Just (Tuple lvl4 (wrapL (wrapR recExpr)))

bindIfNonLocal
  :: Int
  -> NeutralExpr
  -> Tuple Int { ref :: NeutralExpr, wrap :: NeutralExpr -> NeutralExpr }
bindIfNonLocal lvl expr = case expr of
  NeutralExpr (Local _ _) -> Tuple lvl { ref: expr, wrap: identity }
  _ ->
    let
      tmpLvl = Level lvl
      tmpRef = NeutralExpr (Local Nothing tmpLvl)
    in
      Tuple (lvl + 1)
        { ref: tmpRef
        , wrap: \body -> NeutralExpr (Let Nothing tmpLvl expr body)
        }

peelTypedAndTypeApp :: ExprType -> NeutralExpr -> Tuple ExprType NeutralExpr
peelTypedAndTypeApp bestTy expr@(NeutralExpr syn) = case syn of
  Typed ty inner ->
    let
      nextTy = case closedRecordFieldNames ty of
        Just _ -> ty
        Nothing -> bestTy
    in
      peelTypedAndTypeApp nextTy inner
  TypeApp inner _ ->
    peelTypedAndTypeApp bestTy inner
  _ ->
    Tuple bestTy expr

extractExprType :: Map Level ExprType -> NeutralExpr -> Maybe ExprType
extractExprType envTys (NeutralExpr syn) = case syn of
  Typed ty inner -> case closedRecordFieldNames ty of
    Just _ -> Just ty
    Nothing -> extractExprType envTys inner <|> Just ty
  TypeApp inner _ -> extractExprType envTys inner
  Local _ lvl -> Map.lookup lvl envTys
  Accessor target (GetCtorField _ _ _ tag _ 0) -> do
    parentTy <- extractExprType envTys target
    case parentTy, tag of
      ADT "Data.Either.Either" _ [ lTy, _ ], Ident "Left" -> Just lTy
      ADT "Data.Either.Either" _ [ _, rTy ], Ident "Right" -> Just rTy
      ADT "Data.Maybe.Maybe" _ [ vTy ], Ident "Just" -> Just vTy
      _, _ -> Nothing
  _ -> Nothing

extractClosedRecordFields :: Map Level ExprType -> NeutralExpr -> Maybe (Array String)
extractClosedRecordFields envTys expr@(NeutralExpr syn) = case syn of
  Typed ty inner ->
    case closedRecordFieldNames ty of
      Just fs -> Just fs
      Nothing -> extractClosedRecordFields envTys inner
  TypeApp inner _ -> extractClosedRecordFields envTys inner
  Lit (LitRecord props) ->
    let
      keys = Array.sort (Array.nub (map (\(Prop k _) -> k) props))
    in
      if Array.length keys <= 64 then Just keys else Nothing
  _ -> extractExprType envTys expr >>= closedRecordFieldNames

extractCopyRecordTypeAppFields :: NeutralExpr -> Maybe (Array String)
extractCopyRecordTypeAppFields (NeutralExpr syn) = case syn of
  Typed _ inner -> extractCopyRecordTypeAppFields inner
  TypeApp inner ty -> closedRowFieldNames ty <|> extractCopyRecordTypeAppFields inner
  _ -> Nothing

closedRecordFieldNames :: ExprType -> Maybe (Array String)
closedRecordFieldNames = case _ of
  Record row -> closedRowFieldNames row
  _ -> Nothing

closedRowFieldNames :: ExprType -> Maybe (Array String)
closedRowFieldNames = case _ of
  Row fields Nothing ->
    let
      names = Array.sort (Array.nub (map fst fields))
    in
      if Array.length names == Array.length fields && Array.length names <= 64 then Just names
      else Nothing
  _ -> Nothing

isUnsafeUnionFn :: NeutralExpr -> Boolean
isUnsafeUnionFn (NeutralExpr syn) = case syn of
  Typed _ inner -> isUnsafeUnionFn inner
  TypeApp inner _ -> isUnsafeUnionFn inner
  Var (Qualified (Just (ModuleName "Record.Unsafe.Union")) (Ident "unsafeUnionFn")) -> true
  _ -> false

isCopyRecordFn :: NeutralExpr -> Boolean
isCopyRecordFn (NeutralExpr syn) = case syn of
  Typed _ inner -> isCopyRecordFn inner
  TypeApp inner _ -> isCopyRecordFn inner
  Var (Qualified (Just (ModuleName "Record.Builder")) (Ident "copyRecord")) -> true
  _ -> false

maxExprLevel :: NeutralExpr -> Int
maxExprLevel (NeutralExpr expr) =
  let
    childMax = foldl (\acc e -> max acc (maxExprLevel e)) 0 expr
  in
    case expr of
      Local _ (Level n) -> max n childMax
      Abs args _ -> foldl (\acc (Tuple _ (Level n)) -> max acc n) childMax args
      UncurriedAbs args _ -> foldl (\acc (Tuple _ (Level n)) -> max acc n) childMax args
      UncurriedEffectAbs args _ -> foldl (\acc (Tuple _ (Level n)) -> max acc n) childMax args
      Let _ (Level n) _ _ -> max n childMax
      LetRec (Level n) _ _ -> max n childMax
      EffectBind _ (Level n) _ _ -> max n childMax
      _ -> childMax
