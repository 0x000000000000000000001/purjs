-- | Internal call-target reachability scanner for `Purjs.JsPass.EitherUnbox`.
-- | Identifies which eligible `Either`-returning functions are called internally
-- | (or passed as callbacks to eligible HOFs) so unused `$r` companions are omitted.
module Purjs.JsPass.EitherUnbox.Targets
  ( collectInternalEitherCallTargets
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsArrayElem(..), JsExpr(..), JsIdent, JsObjElem(..), JsStmt(..))
import Purjs.JsPass.EitherUnbox.Uses
  ( CurriedInfo
  , FnInfo
  , matchDirectOrCurriedCall
  , peelCurriedCall
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

collectInternalEitherCallTargets
  :: Map JsIdent FnInfo -> Map JsIdent CurriedInfo -> Array JsStmt -> Set JsIdent
collectInternalEitherCallTargets eligible curried = foldl collectTop Set.empty
  where
  collectTop acc = case _ of
    JsConst bs | [ Tuple fnId (JsArrow _ body) ] <- NonEmptyArray.toArray bs ->
      if Map.member fnId curried then acc
      else foldl (collectTargetStmt eligible curried) acc body
    _ -> acc

collectTargetStmt
  :: Map JsIdent FnInfo -> Map JsIdent CurriedInfo -> Set JsIdent -> JsStmt -> Set JsIdent
collectTargetStmt eligible curried acc = case _ of
  JsConst bs ->
    foldl (\a (Tuple _ e) -> collectTargetExpr eligible curried a e) acc (NonEmptyArray.toArray bs)
  JsLet bs ->
    foldl (\a (Tuple _ mb) -> maybe a (collectTargetExpr eligible curried a) mb) acc
      (NonEmptyArray.toArray bs)
  JsExprStmt e -> collectTargetExpr eligible curried acc e
  JsReturn mb -> maybe acc (collectTargetExpr eligible curried acc) mb
  JsIf c t f ->
    foldl (collectTargetStmt eligible curried)
      (foldl (collectTargetStmt eligible curried) (collectTargetExpr eligible curried acc c) t)
      f
  JsWhile c b ->
    foldl (collectTargetStmt eligible curried) (collectTargetExpr eligible curried acc c) b
  JsFor r -> foldl (collectTargetStmt eligible curried)
    ( collectTargetExpr eligible curried
        ( collectTargetExpr eligible curried
            ( maybe (collectTargetExpr eligible curried acc r.initExpr)
                (\(Tuple _ e) -> collectTargetExpr eligible curried acc e)
                r.endIdent
            )
            r.cond
        )
        r.step
    )
    r.body
  JsForIn r ->
    foldl (collectTargetStmt eligible curried) (collectTargetExpr eligible curried acc r.objExpr)
      r.body
  JsLabeled _ b -> foldl (collectTargetStmt eligible curried) acc b
  JsSwitch scrut cases def ->
    foldl (collectTargetStmt eligible curried)
      ( foldl
          ( \a (Tuple k b) -> foldl (collectTargetStmt eligible curried)
              (collectTargetExpr eligible curried a k)
              b
          )
          (collectTargetExpr eligible curried acc scrut)
          cases
      )
      def
  _ -> acc

collectTargetExpr
  :: Map JsIdent FnInfo -> Map JsIdent CurriedInfo -> Set JsIdent -> JsExpr -> Set JsIdent
collectTargetExpr eligible curried acc expr = case matchDirectOrCurriedCall eligible curried expr of
  Just { calleeId, info, args } ->
    foldl
      (\a (Tuple idx arg) -> collectTargetArg eligible curried info idx a arg)
      (Set.insert calleeId acc)
      (Array.mapWithIndex Tuple args)
  Nothing -> case expr of
    JsCall (JsVar (Qualified Nothing id)) args ->
      let
        acc1 = case Map.lookup id curried of
          Just ci | Map.member ci.targetId eligible -> Set.insert ci.targetId acc
          _ -> acc
      in
        foldl (\a el -> collectTargetExpr eligible curried a (arrExpr el)) acc1 args
    JsRuntimeCall _ args -> foldl (collectTargetExpr eligible curried) acc args
    JsIntrinsic _ args -> foldl (collectTargetExpr eligible curried) acc args
    JsArray elems -> foldl (\a el -> collectTargetExpr eligible curried a (arrExpr el)) acc elems
    JsObject elems -> foldl (\a el -> collectTargetExpr eligible curried a (objExpr el)) acc elems
    JsProp e _ -> collectTargetExpr eligible curried acc e
    JsIndex a b -> collectTargetExpr eligible curried (collectTargetExpr eligible curried acc a) b
    JsCall fn args ->
      foldl (\a el -> collectTargetExpr eligible curried a (arrExpr el))
        (collectTargetExpr eligible curried acc fn)
        args
    JsNew fn args ->
      foldl (\a el -> collectTargetExpr eligible curried a (arrExpr el))
        (collectTargetExpr eligible curried acc fn)
        args
    JsArrow _ b -> foldl (collectTargetStmt eligible curried) acc b
    JsUnary _ e -> collectTargetExpr eligible curried acc e
    JsBinary _ a b -> collectTargetExpr eligible curried (collectTargetExpr eligible curried acc a)
      b
    JsTernary c t f ->
      collectTargetExpr eligible curried
        (collectTargetExpr eligible curried (collectTargetExpr eligible curried acc c) t)
        f
    JsAssign a b -> collectTargetExpr eligible curried (collectTargetExpr eligible curried acc a) b
    JsSeq es -> foldl (collectTargetExpr eligible curried) acc es
    JsPure e -> collectTargetExpr eligible curried acc e
    JsComment _ e -> collectTargetExpr eligible curried acc e
    _ -> acc

collectTargetArg
  :: Map JsIdent FnInfo
  -> Map JsIdent CurriedInfo
  -> FnInfo
  -> Int
  -> Set JsIdent
  -> JsExpr
  -> Set JsIdent
collectTargetArg eligible curried info idx acc arg = case Map.lookup idx info.cbParams of
  Just expectedArity -> case arg of
    JsVar (Qualified Nothing argId)
      | expectedArity == 1 && Map.member argId eligible -> Set.insert argId acc
    _ -> case peelCurriedCall curried arg of
      Just part
        | part.arity - Array.length part.args == expectedArity
        , Just ti <- Map.lookup part.targetId eligible ->
            foldl
              (\a (Tuple pIdx pArg) -> collectTargetArg eligible curried ti pIdx a pArg)
              (Set.insert part.targetId acc)
              (Array.mapWithIndex Tuple part.args)
      _ -> collectTargetExpr eligible curried acc arg
  Nothing -> collectTargetExpr eligible curried acc arg

arrExpr :: JsArrayElem -> JsExpr
arrExpr = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objExpr :: JsObjElem -> JsExpr
objExpr = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e
