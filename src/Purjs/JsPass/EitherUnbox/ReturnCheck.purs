-- | Return-path `Either` coverage analysis for `Purjs.JsPass.EitherUnbox`.
module Purjs.JsPass.EitherUnbox.ReturnCheck
  ( bodyAlwaysReturnsEither
  , hasAnyEitherCtor
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsExpr(..), JsIdent, JsStmt(..))
import Purjs.JsPass.AstUtil (localRefsInStmts)
import Purjs.JsPass.EitherUnbox.Uses
  ( CurriedInfo
  , EitherTag
  , FnInfo
  , matchAnyTagCheck
  , matchDirectOrCurriedCall
  , matchEitherCtor
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

bodyAlwaysReturnsEither
  :: Map JsIdent FnInfo
  -> Map JsIdent CurriedInfo
  -> Set JsIdent
  -> Set JsIdent
  -> Array JsStmt
  -> Boolean
bodyAlwaysReturnsEither eligible curried cbIds retAccums body =
  let
    res = checkRetStmts eligible curried cbIds retAccums Map.empty body { rets: 0, ok: true }
  in
    res.ok && res.rets > 0

checkRetStmts
  :: Map JsIdent FnInfo
  -> Map JsIdent CurriedInfo
  -> Set JsIdent
  -> Set JsIdent
  -> Map JsIdent EitherTag
  -> Array JsStmt
  -> { rets :: Int, ok :: Boolean }
  -> { rets :: Int, ok :: Boolean }
checkRetStmts eligible curried cbIds retAccums known xs acc = case Array.unsnoc xs of
  Just { init, last: JsReturn (Just (JsVar (Qualified Nothing retId))) }
    | Just { init: prefix, last: JsConst bs } <- Array.unsnoc init
    , [ Tuple id rhs ] <- NonEmptyArray.toArray bs
    , id == retId
    , not (Set.member id (localRefsInStmts [ JsExprStmt rhs ]))
    , isEitherRetExpr eligible curried cbIds retAccums known rhs ->
        let
          acc1 = foldl (checkRetStmt eligible curried cbIds retAccums known) acc prefix
        in
          if acc1.ok then acc1 { rets = acc1.rets + 1 } else acc1
  _ -> foldl (checkRetStmt eligible curried cbIds retAccums known) acc xs

checkRetStmt
  :: Map JsIdent FnInfo
  -> Map JsIdent CurriedInfo
  -> Set JsIdent
  -> Set JsIdent
  -> Map JsIdent EitherTag
  -> { rets :: Int, ok :: Boolean }
  -> JsStmt
  -> { rets :: Int, ok :: Boolean }
checkRetStmt eligible curried cbIds retAccums known acc stmt
  | not acc.ok = acc
  | otherwise = case stmt of
      JsReturn Nothing -> acc { ok = false }
      JsReturn (Just e) ->
        if isEitherRetExpr eligible curried cbIds retAccums known e then acc { rets = acc.rets + 1 }
        else acc { ok = false }
      JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs)
        | Set.member id retAccums ->
            if isEitherRetExpr eligible curried cbIds retAccums known rhs then acc
            else acc { ok = false }
      JsIf c t f ->
        let
          kt = case matchAnyTagCheck c of
            Just (Tuple v tag) -> Map.insert v tag known
            Nothing -> known
        in
          checkRetStmts eligible curried cbIds retAccums known f
            (checkRetStmts eligible curried cbIds retAccums kt t acc)
      JsWhile _ b -> checkRetStmts eligible curried cbIds retAccums known b acc
      JsFor r -> checkRetStmts eligible curried cbIds retAccums known r.body acc
      JsForIn r -> checkRetStmts eligible curried cbIds retAccums known r.body acc
      JsLabeled _ b -> checkRetStmts eligible curried cbIds retAccums known b acc
      JsSwitch _ cases def ->
        checkRetStmts eligible curried cbIds retAccums known def
          ( foldl (\a (Tuple _ b) -> checkRetStmts eligible curried cbIds retAccums known b a) acc
              cases
          )
      _ -> acc

isEitherRetExpr
  :: Map JsIdent FnInfo
  -> Map JsIdent CurriedInfo
  -> Set JsIdent
  -> Set JsIdent
  -> Map JsIdent EitherTag
  -> JsExpr
  -> Boolean
isEitherRetExpr eligible curried cbIds retAccums known expr = case matchEitherCtor expr of
  Just _ -> true
  Nothing -> case expr of
    JsTernary _ t f ->
      isEitherRetExpr eligible curried cbIds retAccums known t
        && isEitherRetExpr eligible curried cbIds retAccums known f
    JsVar (Qualified Nothing id) ->
      Set.member id retAccums || Map.member id known
    JsCall (JsArrow [] innerBody) [] ->
      let
        r = checkRetStmts eligible curried cbIds retAccums known innerBody { rets: 0, ok: true }
      in
        r.ok && r.rets > 0
    JsCall (JsVar (Qualified Nothing fnId)) [ _ ] | Set.member fnId cbIds -> true
    JsCall _ _ -> case matchDirectOrCurriedCall eligible curried expr of
      Just _ -> true
      Nothing -> false
    _ -> false

hasAnyEitherCtor
  :: forall r. Array { fnId :: JsIdent, body :: Array JsStmt | r } -> Map JsIdent FnInfo -> Boolean
hasAnyEitherCtor topFns eligible =
  Array.any (\tf -> Map.member tf.fnId eligible && stmtsHaveEitherCtor tf.body) topFns
  where
  stmtsHaveEitherCtor = Array.any \s -> case s of
    JsReturn (Just e) -> exprHasCtor e
    JsExprStmt (JsAssign _ e) -> exprHasCtor e
    JsIf _ t f -> stmtsHaveEitherCtor t || stmtsHaveEitherCtor f
    JsWhile _ b -> stmtsHaveEitherCtor b
    JsFor r -> stmtsHaveEitherCtor r.body
    JsForIn r -> stmtsHaveEitherCtor r.body
    JsLabeled _ b -> stmtsHaveEitherCtor b
    JsSwitch _ cases def ->
      Array.any (\(Tuple _ b) -> stmtsHaveEitherCtor b) cases || stmtsHaveEitherCtor def
    _ -> false

  exprHasCtor e = case matchEitherCtor e of
    Just _ -> true
    Nothing -> case e of
      JsTernary _ t f -> exprHasCtor t || exprHasCtor f
      JsCall (JsArrow [] b) [] -> stmtsHaveEitherCtor b
      _ -> false
