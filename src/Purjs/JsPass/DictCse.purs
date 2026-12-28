-- | Superclass dictionary accessor CSE (`dict.Semigroup0()`, `dict.Eq0()`, etc.).
-- | When a function already binds `const v = d.Super0()` unconditionally at block
-- | entry, replaces redundant nested `d.Super0()` calls (such as repeated
-- | `dict_0.Semigroup0()` calls inside every ADT branch of generic `Monoid`
-- | traversals) with `v` when `d` is unmutated and not shadowed.
module Purjs.JsPass.DictCse
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  )
import Purjs.JsPass.AstUtil (declaredInStmts, mutatedVarsInStmts)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type DictKey = Tuple JsIdent String

run :: Array JsStmt -> Array JsStmt
run = map runTop

runTop :: JsStmt -> JsStmt
runTop stmt =
  let
    mutated = mutatedVarsInStmts [ stmt ]
  in
    rwStmt mutated Map.empty stmt

isSuperDictMethod :: String -> Boolean
isSuperDictMethod name =
  let
    len = SCU.length name
  in
    len >= 2 && case SCU.charAt 0 name, SCU.charAt (len - 1) name of
      Just c0, Just cLast ->
        c0 >= 'A' && c0 <= 'Z' && cLast >= '0' && cLast <= '9'
      _, _ -> false

matchSuperDictCall :: Set JsIdent -> JsExpr -> Maybe DictKey
matchSuperDictCall mutated = case _ of
  JsCall (JsProp (JsVar (Qualified Nothing d)) prop) []
    | not (Set.member d mutated) && isSuperDictMethod prop ->
        Just (Tuple d prop)
  _ -> Nothing

dropShadowed :: Set JsIdent -> Map DictKey JsIdent -> Map DictKey JsIdent
dropShadowed shadowed =
  Map.filterWithKey (\(Tuple d _) v -> not (Set.member d shadowed) && not (Set.member v shadowed))

rwBlock :: Set JsIdent -> Map DictKey JsIdent -> Array JsStmt -> Array JsStmt
rwBlock mutated env0 stmts =
  let
    blkDecls = declaredInStmts stmts
    envStart = dropShadowed blkDecls env0
  in
    (foldl step { env: envStart, out: [] } stmts).out
  where
  step acc stmt = case stmt of
    JsConst bs ->
      let
        arr = NEA.toArray bs
        r = foldl
          ( \a (Tuple id e) ->
              let
                e' = rwExpr mutated a.env e
                env' = case matchSuperDictCall mutated e of
                  Just key | not (Map.member key a.env) && not (Set.member id mutated) ->
                    Map.insert key id a.env
                  _ -> a.env
              in
                { env: env', items: Array.snoc a.items (Tuple id e') }
          )
          { env: acc.env, items: [] }
          arr
      in
        { env: r.env
        , out: Array.snoc acc.out
            ( JsConst
                ( case NEA.fromArray r.items of
                    Just ne -> ne
                    Nothing -> bs
                )
            )
        }
    _ ->
      { env: acc.env
      , out: Array.snoc acc.out (rwStmt mutated acc.env stmt)
      }

rwStmt :: Set JsIdent -> Map DictKey JsIdent -> JsStmt -> JsStmt
rwStmt mutated env = case _ of
  JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (rwExpr mutated env e)) bs)
  JsLet bs -> JsLet (map (\(Tuple id mb) -> Tuple id (map (rwExpr mutated env) mb)) bs)
  JsExprStmt e -> JsExprStmt (rwExpr mutated env e)
  JsReturn mb -> JsReturn (map (rwExpr mutated env) mb)
  JsIf c t f -> JsIf (rwExpr mutated env c) (rwBlock mutated env t) (rwBlock mutated env f)
  JsWhile c b -> JsWhile (rwExpr mutated env c) (rwBlock mutated env b)
  JsFor r ->
    let
      shad = Set.insert r.initIdent case r.endIdent of
        Just (Tuple eid _) -> Set.singleton eid
        Nothing -> Set.empty
      env' = dropShadowed shad env
    in
      JsFor r
        { initExpr = rwExpr mutated env r.initExpr
        , endIdent = map (\(Tuple id e) -> Tuple id (rwExpr mutated env e)) r.endIdent
        , cond = rwExpr mutated env' r.cond
        , step = rwExpr mutated env' r.step
        , body = rwBlock mutated env' r.body
        }
  JsForIn r ->
    let
      env' = dropShadowed (Set.singleton r.keyIdent) env
    in
      JsForIn r { objExpr = rwExpr mutated env r.objExpr, body = rwBlock mutated env' r.body }
  JsLabeled l b -> JsLabeled l (rwBlock mutated env b)
  other -> other

rwExpr :: Set JsIdent -> Map DictKey JsIdent -> JsExpr -> JsExpr
rwExpr mutated env expr = case matchSuperDictCall mutated expr of
  Just key | Just existing <- Map.lookup key env -> JsVar (Qualified Nothing existing)
  _ -> case expr of
    JsArrow ps b -> JsArrow ps (rwBlock mutated (dropShadowed (Set.fromFoldable ps) env) b)
    JsRuntimeCall h args -> JsRuntimeCall h (map (rwExpr mutated env) args)
    JsIntrinsic op args -> JsIntrinsic op (map (rwExpr mutated env) args)
    JsArray es -> JsArray (map rwArr es)
    JsObject es -> JsObject (map rwObj es)
    JsProp e p -> JsProp (rwExpr mutated env e) p
    JsIndex a b -> JsIndex (rwExpr mutated env a) (rwExpr mutated env b)
    JsCall fn args -> JsCall (rwExpr mutated env fn) (map rwArr args)
    JsNew fn args -> JsNew (rwExpr mutated env fn) (map rwArr args)
    JsUnary op e -> JsUnary op (rwExpr mutated env e)
    JsBinary op a b -> JsBinary op (rwExpr mutated env a) (rwExpr mutated env b)
    JsTernary c t f -> JsTernary (rwExpr mutated env c) (rwExpr mutated env t)
      (rwExpr mutated env f)
    JsAssign a b -> JsAssign (rwExpr mutated env a) (rwExpr mutated env b)
    JsSeq es -> JsSeq (map (rwExpr mutated env) es)
    JsPure e -> JsPure (rwExpr mutated env e)
    JsComment l e -> JsComment l (rwExpr mutated env e)
    other -> other
  where
  rwArr = case _ of
    JsArrayVal e -> JsArrayVal (rwExpr mutated env e)
    JsArraySpread e -> JsArraySpread (rwExpr mutated env e)

  rwObj = case _ of
    JsObjProp k e -> JsObjProp k (rwExpr mutated env e)
    JsObjSpread e -> JsObjSpread (rwExpr mutated env e)
