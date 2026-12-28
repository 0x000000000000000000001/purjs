-- | Desugar residual un-inlined `ST` / `Effect` monad dictionary applications
-- | into `EffectBind` / `EffectPure` (when upstream PBO hits its evaluation
-- | budget on large `do` blocks), and inline single-use pure effect thunks into
-- | consumed effect positions so `STRef` unboxing and `ST.while` lowering trigger.
module Purjs.CodeGen.Normalize.EffectDesugar
  ( desugarEffects
  , sinkDictLetsAcrossAbs
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty (NonEmptyArray)
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, any, foldl, foldr)
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String.CodeUnits as SCU
import Data.Traversable (mapAccumL)
import Data.Tuple (Tuple(..), snd)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), Literal(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax
  ( BackendAccessor(..)
  , BackendEffect(..)
  , BackendSyntax(..)
  , Level(..)
  , Pair(..)
  )

desugarEffects :: Int -> NeutralExpr -> Tuple Int NeutralExpr
desugarEffects nextLvl expr =
  let
    Tuple lvl1 desugared = desugarWalk nextLvl expr
  in
    Tuple lvl1 (inlineEffectThunks desugared)

desugarWalk :: Int -> NeutralExpr -> Tuple Int NeutralExpr
desugarWalk nextLvl (NeutralExpr syn) =
  let
    res = mapAccumL
      (\l e -> let Tuple l' e' = desugarWalk l e in { accum: l', value: e' })
      nextLvl
      syn
    rebuilt = NeutralExpr res.value
  in
    case res.value of
      App fn args ->
        case tryDesugarApp res.accum fn (NonEmptyArray.toArray args) of
          Just out -> out
          Nothing -> Tuple res.accum rebuilt
      EffectBind id1 l1 (NeutralExpr (EffectBind id2 l2 e1 e2)) body ->
        flattenAssocBind res.accum id1 l1 id2 l2 e1 e2 body
      _ -> Tuple res.accum rebuilt

flattenAssocBind
  :: Int
  -> Maybe Ident
  -> Level
  -> Maybe Ident
  -> Level
  -> NeutralExpr
  -> NeutralExpr
  -> NeutralExpr
  -> Tuple Int NeutralExpr
flattenAssocBind nextLvl id1 l1 id2 l2 e1 e2 body =
  let
    collides = l2 == l1 || Set.member l2 (freeLevels body) || Set.member l2 (boundLevels body)
    Tuple nextLvl1 (Tuple l2' e2') =
      if not collides then Tuple nextLvl (Tuple l2 e2)
      else
        let
          fresh = Level nextLvl
        in
          Tuple (nextLvl + 1) (Tuple fresh (substLevel l2 (NeutralExpr (Local id2 fresh)) e2))
    Tuple nextLvl2 inner = desugarWalk nextLvl1 (NeutralExpr (EffectBind id1 l1 e2' body))
  in
    Tuple nextLvl2 (NeutralExpr (EffectBind id2 l2' e1 inner))

tryDesugarApp :: Int -> NeutralExpr -> Array NeutralExpr -> Maybe (Tuple Int NeutralExpr)
tryDesugarApp lvl fn args = case tryDesugarBind lvl fn args of
  Just out -> Just out
  Nothing -> tryDesugarPureAndMap lvl fn args

tryDesugarBind :: Int -> NeutralExpr -> Array NeutralExpr -> Maybe (Tuple Int NeutralExpr)
tryDesugarBind lvl fn args = case fn, args of
  NeutralExpr (Var (Qualified (Just (ModuleName "Control.Bind")) (Ident "bind"))),
  [ dict, eff, cont ]
    | isEffectBindDict dict -> Just (mkEffectBind lvl eff cont)
  NeutralExpr (Accessor dict (GetProp "bind")), [ eff, cont ]
    | isEffectBindDict dict -> Just (mkEffectBind lvl eff cont)
  NeutralExpr (Var (Qualified (Just (ModuleName "Control.Monad.ST.Internal")) (Ident "bind"))),
  [ eff, cont ] ->
    Just (mkEffectBind lvl eff cont)
  NeutralExpr (Var (Qualified (Just (ModuleName "Effect")) (Ident "bindE"))), [ eff, cont ] ->
    Just (mkEffectBind lvl eff cont)
  NeutralExpr (Var (Qualified (Just (ModuleName "Control.Bind")) (Ident "discard"))),
  [ dDict, bDict, eff, cont ]
    | isDiscardUnitDict dDict && isEffectBindDict bDict ->
        Just (mkEffectBind lvl eff cont)
  NeutralExpr (Accessor dDict (GetProp "discard")), [ bDict, eff, cont ]
    | isDiscardUnitDict dDict && isEffectBindDict bDict ->
        Just (mkEffectBind lvl eff cont)
  _, _ -> Nothing

tryDesugarPureAndMap :: Int -> NeutralExpr -> Array NeutralExpr -> Maybe (Tuple Int NeutralExpr)
tryDesugarPureAndMap lvl fn args = case fn, args of
  NeutralExpr (Var (Qualified (Just (ModuleName "Control.Applicative")) (Ident "pure"))),
  [ dict, val ]
    | isEffectApplicativeDict dict -> Just (Tuple lvl (NeutralExpr (EffectPure val)))
  NeutralExpr (Accessor dict (GetProp "pure")), [ val ]
    | isEffectApplicativeDict dict -> Just (Tuple lvl (NeutralExpr (EffectPure val)))
  NeutralExpr (Var (Qualified (Just (ModuleName "Control.Monad.ST.Internal")) (Ident "pure"))),
  [ val ] ->
    Just (Tuple lvl (NeutralExpr (EffectPure val)))
  NeutralExpr (Var (Qualified (Just (ModuleName "Effect")) (Ident "pureE"))), [ val ] ->
    Just (Tuple lvl (NeutralExpr (EffectPure val)))
  NeutralExpr (Var (Qualified (Just (ModuleName "Data.Functor")) (Ident "void"))), [ dict, eff ]
    | isEffectFunctorDict dict ->
        Just
          ( Tuple (lvl + 1)
              (NeutralExpr (EffectBind Nothing (Level lvl) eff (NeutralExpr (EffectPure unitExpr))))
          )
  NeutralExpr (Var (Qualified (Just (ModuleName "Data.Functor")) (Ident "map"))), [ dict, f, eff ]
    | isEffectFunctorDict dict ->
        let
          bLvl = Level lvl
          applied = NeutralExpr (App f (NonEmptyArray.singleton (NeutralExpr (Local Nothing bLvl))))
        in
          Just
            ( Tuple (lvl + 1)
                (NeutralExpr (EffectBind Nothing bLvl eff (NeutralExpr (EffectPure applied))))
            )
  NeutralExpr (Var (Qualified (Just (ModuleName "Control.Applicative")) (Ident "when"))),
  [ dict, cond, eff ]
    | isEffectApplicativeDict dict && isPureEffectThunk eff ->
        Just
          ( Tuple lvl
              ( NeutralExpr
                  ( Branch (NonEmptyArray.singleton (Pair cond eff))
                      (NeutralExpr (EffectPure unitExpr))
                  )
              )
          )
  NeutralExpr (Var (Qualified (Just (ModuleName "Control.Applicative")) (Ident "unless"))),
  [ dict, cond, eff ]
    | isEffectApplicativeDict dict && isPureEffectThunk eff ->
        Just
          ( Tuple lvl
              ( NeutralExpr
                  ( Branch (NonEmptyArray.singleton (Pair cond (NeutralExpr (EffectPure unitExpr))))
                      eff
                  )
              )
          )
  _, _ -> Nothing
  where
  unitExpr = NeutralExpr PrimUndefined

mkEffectBind :: Int -> NeutralExpr -> NeutralExpr -> Tuple Int NeutralExpr
mkEffectBind lvl eff cont = case cont of
  NeutralExpr (Abs args body)
    | [ Tuple ident bLvl ] <- NonEmptyArray.toArray args ->
        Tuple lvl (NeutralExpr (EffectBind ident bLvl eff body))
  _ ->
    let
      bLvl = Level lvl
      applied = NeutralExpr (App cont (NonEmptyArray.singleton (NeutralExpr (Local Nothing bLvl))))
    in
      Tuple (lvl + 1) (NeutralExpr (EffectBind Nothing bLvl eff applied))

isEffectBindDict :: NeutralExpr -> Boolean
isEffectBindDict = case _ of
  NeutralExpr (Var (Qualified (Just (ModuleName "Control.Monad.ST.Internal")) (Ident "bindST"))) ->
    true
  NeutralExpr (Var (Qualified (Just (ModuleName "Effect")) (Ident "bindEffect"))) -> true
  _ -> false

isDiscardUnitDict :: NeutralExpr -> Boolean
isDiscardUnitDict = case _ of
  NeutralExpr (Var (Qualified (Just (ModuleName "Control.Bind")) (Ident "discardUnit"))) -> true
  _ -> false

isEffectApplicativeDict :: NeutralExpr -> Boolean
isEffectApplicativeDict = case _ of
  NeutralExpr
    (Var (Qualified (Just (ModuleName "Control.Monad.ST.Internal")) (Ident "applicativeST"))) ->
    true
  NeutralExpr (Var (Qualified (Just (ModuleName "Effect")) (Ident "applicativeEffect"))) -> true
  _ -> false

isEffectFunctorDict :: NeutralExpr -> Boolean
isEffectFunctorDict = case _ of
  NeutralExpr
    (Var (Qualified (Just (ModuleName "Control.Monad.ST.Internal")) (Ident "functorST"))) ->
    true
  NeutralExpr (Var (Qualified (Just (ModuleName "Effect")) (Ident "functorEffect"))) -> true
  _ -> false

-- | Inline single-use `Let`-bound pure effect thunks when their sole reference
-- | occurs directly in a consumed effect position (e.g. `EffectBind`, `ST.while`,
-- | `ST.run`, or a conditional branch in effect position).
inlineEffectThunks :: NeutralExpr -> NeutralExpr
inlineEffectThunks (NeutralExpr syn) = case syn of
  Let ident lvl val body ->
    let
      val' = inlineEffectThunks val
      body' = inlineEffectThunks body
    in
      if
        isPureEffectThunk val'
          && countLevelUses lvl body' == 1
          && usedOnlyInConsumedEffectPos lvl body'
          && Set.isEmpty (Set.intersection (freeLevels val') (boundLevels body')) then
        substLevel lvl val' body'
      else
        NeutralExpr (Let ident lvl val' body')
  _ -> NeutralExpr (map inlineEffectThunks syn)

isPureEffectThunk :: NeutralExpr -> Boolean
isPureEffectThunk (NeutralExpr syn) = case syn of
  EffectBind _ _ _ _ -> true
  EffectDefer _ -> true
  EffectPure e -> isAtomic e
  PrimEffect (EffectRefRead r) -> isAtomic r
  PrimEffect (EffectRefNew v) -> isAtomic v
  PrimEffect (EffectRefWrite r v) -> isAtomic r && isAtomic v
  Var (Qualified (Just (ModuleName "Data.Array.ST")) (Ident "new")) -> true
  App (NeutralExpr (Var (Qualified (Just (ModuleName mn)) (Ident fn)))) args ->
    case mn, fn, NonEmptyArray.toArray args of
      "Control.Monad.ST.Internal", "while", [ c, b ] ->
        isPureEffectThunk c && isPureEffectThunk b
      "Effect", "whileE", [ c, b ] ->
        isPureEffectThunk c && isPureEffectThunk b
      "Effect", "untilE", [ b ] ->
        isPureEffectThunk b
      _, _, _ -> false
  _ -> false

isAtomic :: NeutralExpr -> Boolean
isAtomic (NeutralExpr syn) = case syn of
  Local _ _ -> true
  Var _ -> true
  PrimUndefined -> true
  Lit (LitInt _) -> true
  Lit (LitNumber _) -> true
  Lit (LitString _) -> true
  Lit (LitChar _) -> true
  Lit (LitBoolean _) -> true
  _ -> false

-- | True when `target` is referenced strictly inside effect-consumed positions
-- | (never escaping as a data value or moving into a non-effect lambda/loop).
usedOnlyInConsumedEffectPos :: Level -> NeutralExpr -> Boolean
usedOnlyInConsumedEffectPos target = go false
  where
  go inEffPos expr@(NeutralExpr syn)
    | countLevelUses target expr == 0 = true
    | otherwise = case syn of
        Local _ lvl | lvl == target -> inEffPos
        EffectBind _ lvl eff next ->
          go true eff && (lvl == target || go true next)
        EffectDefer inner -> go true inner
        Let _ lvl val body ->
          go false val && (lvl == target || go inEffPos body)
        Branch bs def ->
          all (\(Pair c rhs) -> countLevelUses target c == 0 && go inEffPos rhs) bs
            && go inEffPos def
        App (NeutralExpr (Var (Qualified (Just (ModuleName mn)) (Ident fn)))) args ->
          case mn, fn, NonEmptyArray.toArray args of
            "Control.Monad.ST.Internal", "while", [ c, b ] ->
              go true c && go true b
            "Effect", "whileE", [ c, b ] ->
              go true c && go true b
            "Effect", "untilE", [ b ] ->
              go true b
            "Control.Monad.ST.Internal", "run", [ eff ] ->
              go true eff
            "Effect.Unsafe", "unsafePerformEffect", [ eff ] ->
              go true eff
            "Foreign.Object", "runST", [ eff ] ->
              go true eff
            _, _, _ -> false
        _ -> false

countLevelUses :: Level -> NeutralExpr -> Int
countLevelUses target (NeutralExpr syn) = case syn of
  Local _ lvl -> if lvl == target then 1 else 0
  Abs args body ->
    if any (\(Tuple _ l) -> l == target) args then 0 else countLevelUses target body
  UncurriedAbs args body ->
    if any (\(Tuple _ l) -> l == target) args then 0 else countLevelUses target body
  UncurriedEffectAbs args body ->
    if any (\(Tuple _ l) -> l == target) args then 0 else countLevelUses target body
  Let _ lvl val body ->
    countLevelUses target val + if lvl == target then 0 else countLevelUses target body
  LetRec lvl bs body ->
    if lvl == target then 0
    else foldl (\a (Tuple _ e) -> a + countLevelUses target e) (countLevelUses target body) bs
  EffectBind _ lvl eff body ->
    countLevelUses target eff + if lvl == target then 0 else countLevelUses target body
  _ -> foldl (\a e -> a + countLevelUses target e) 0 syn

freeLevels :: NeutralExpr -> Set Level
freeLevels (NeutralExpr syn) = case syn of
  Local _ lvl -> Set.singleton lvl
  Abs args body ->
    Set.difference (freeLevels body) (Set.fromFoldable (map (\(Tuple _ l) -> l) args))
  UncurriedAbs args body ->
    Set.difference (freeLevels body) (Set.fromFoldable (map (\(Tuple _ l) -> l) args))
  UncurriedEffectAbs args body ->
    Set.difference (freeLevels body) (Set.fromFoldable (map (\(Tuple _ l) -> l) args))
  Let _ lvl val body ->
    Set.union (freeLevels val) (Set.delete lvl (freeLevels body))
  LetRec lvl bs body ->
    Set.delete lvl
      (foldl (\a (Tuple _ e) -> Set.union a (freeLevels e)) (freeLevels body) bs)
  EffectBind _ lvl eff body ->
    Set.union (freeLevels eff) (Set.delete lvl (freeLevels body))
  _ -> foldl (\a e -> Set.union a (freeLevels e)) Set.empty syn

boundLevels :: NeutralExpr -> Set Level
boundLevels (NeutralExpr syn) = case syn of
  Abs args body ->
    Set.union (Set.fromFoldable (map (\(Tuple _ l) -> l) args)) (boundLevels body)
  UncurriedAbs args body ->
    Set.union (Set.fromFoldable (map (\(Tuple _ l) -> l) args)) (boundLevels body)
  UncurriedEffectAbs args body ->
    Set.union (Set.fromFoldable (map (\(Tuple _ l) -> l) args)) (boundLevels body)
  Let _ lvl val body ->
    Set.insert lvl (Set.union (boundLevels val) (boundLevels body))
  LetRec lvl bs body ->
    Set.insert lvl
      (foldl (\a (Tuple _ e) -> Set.union a (boundLevels e)) (boundLevels body) bs)
  EffectBind _ lvl eff body ->
    Set.insert lvl (Set.union (boundLevels eff) (boundLevels body))
  _ -> foldl (\a e -> Set.union a (boundLevels e)) Set.empty syn

substLevel :: Level -> NeutralExpr -> NeutralExpr -> NeutralExpr
substLevel target repl = go
  where
  go expr@(NeutralExpr syn) = case syn of
    Local _ lvl | lvl == target -> repl
    Abs args body
      | any (\(Tuple _ l) -> l == target) args -> expr
      | otherwise -> NeutralExpr (Abs args (go body))
    UncurriedAbs args body
      | any (\(Tuple _ l) -> l == target) args -> expr
      | otherwise -> NeutralExpr (UncurriedAbs args (go body))
    UncurriedEffectAbs args body
      | any (\(Tuple _ l) -> l == target) args -> expr
      | otherwise -> NeutralExpr (UncurriedEffectAbs args (go body))
    Let ident lvl val body ->
      NeutralExpr (Let ident lvl (go val) (if lvl == target then body else go body))
    LetRec lvl bs body
      | lvl == target -> expr
      | otherwise -> NeutralExpr (LetRec lvl (map (map go) bs) (go body))
    EffectBind ident lvl eff body ->
      NeutralExpr (EffectBind ident lvl (go eff) (if lvl == target then body else go body))
    _ -> NeutralExpr (map go syn)

sinkDictLetsAcrossAbs
  :: NonEmptyArray (Tuple (Maybe Ident) Level) -> NeutralExpr -> Maybe NeutralExpr
sinkDictLetsAcrossAbs args1 = peel 4 []
  where
  peel rem acc = case _ of
    NeutralExpr (Abs args2 inner)
      | not (any (\l -> any (\p -> snd p == l.lvl) args2) acc) ->
          Just
            ( NeutralExpr
                ( Abs (args1 <> args2)
                    (foldr (\l b -> NeutralExpr (Let l.id l.lvl l.val b)) inner acc)
                )
            )
    NeutralExpr (Let id lvl val rest) | rem > 0 && isCheapDictProj val ->
      peel (rem - 1) (Array.snoc acc { id, lvl, val }) rest
    _ -> Nothing

isCheapDictProj :: NeutralExpr -> Boolean
isCheapDictProj (NeutralExpr syn) = case syn of
  Accessor (NeutralExpr (Local _ _)) (GetProp _) -> true
  App (NeutralExpr (Accessor base (GetProp p))) args
    | isSuperProp p, isUnitArg (NonEmptyArray.toArray args) -> isBase base
  UncurriedApp (NeutralExpr (Accessor base (GetProp p))) args
    | isSuperProp p, Array.null args || isUnitArg args -> isBase base
  _ -> false
  where
  isBase (NeutralExpr (Local _ _)) = true
  isBase e = isCheapDictProj e
  isUnitArg [ NeutralExpr PrimUndefined ] = true
  isUnitArg [ NeutralExpr (Var (Qualified (Just (ModuleName "Data.Unit")) (Ident "unit"))) ] = true
  isUnitArg _ = false
  isSuperProp p = case SCU.charAt 0 p, SCU.charAt (SCU.length p - 1) p of
    Just c0, Just c1 -> SCU.length p >= 2 && c0 >= 'A' && c0 <= 'Z' && c1 >= '0' && c1 <= '9'
    _, _ -> false
