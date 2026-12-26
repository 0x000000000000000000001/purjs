-- | Closed-form lowering for counted 32-bit wrapping Int affine `while (true)` loops.
-- | Restricted strictly to 32-bit wrapping `Int` arithmetic (`| 0` / `Math.imul`),
-- | where addition and multiplication are associative and distributive mod 2^32.
-- | Guarded on non-negative iteration count so negative counts execute the
-- | original loop unchanged with exact 32-bit wrapping semantics.
module Purjs.JsPass.ScalarInduction
  ( run
  , runOpt
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all)
import Data.Map (Map)
import Data.Map as Map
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
import Purjs.JsPass.AstUtil (isSimpleAtom, mapBlocksBottomUpOpt)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run stmts = fromMaybe stmts (runOpt stmts)

runOpt :: Array JsStmt -> Maybe (Array JsStmt)
runOpt stmts = mapBlocksBottomUpOpt false rewriteBlockOpt stmts

rewriteBlockOpt :: Array JsStmt -> Maybe (Array JsStmt)
rewriteBlockOpt stmts = scan 0
  where
  len = Array.length stmts

  scan ix
    | ix >= len = Nothing
    | otherwise = case Array.index stmts ix of
        Just (JsWhile (JsBool true) body) -> case matchAffineCountedLoop body of
          Just guardStmt ->
            Just
              ( go (ix + 1)
                  ( Array.snoc (Array.snoc (Array.slice 0 ix stmts) guardStmt)
                      (JsWhile (JsBool true) body)
                  )
              )
          Nothing -> scan (ix + 1)
        _ -> scan (ix + 1)

  go ix acc
    | ix >= len = acc
    | otherwise = case Array.index stmts ix of
        Nothing -> acc
        Just stmt@(JsWhile (JsBool true) body) -> case matchAffineCountedLoop body of
          Just guardStmt -> go (ix + 1) (Array.snoc (Array.snoc acc guardStmt) stmt)
          Nothing -> go (ix + 1) (Array.snoc acc stmt)
        Just stmt -> go (ix + 1) (Array.snoc acc stmt)

data AccUpdate
  = AccAdd JsExpr
  | AccSub JsExpr

type AffineLoop =
  { counterVar :: JsIdent
  , counterAlias :: JsIdent
  , aliases :: Map JsIdent JsIdent -- alias -> loopVar
  , updates :: Array (Tuple JsIdent AccUpdate) -- loopVar -> affine step
  , retExpr :: JsExpr
  }

-- | Match self-TCO while(true) loop of the exact shape:
-- |   const alias0 = loopVar0, alias1 = loopVar1, ...;
-- |   if (alias0 === 0) { return retExpr; }
-- |   loopVar0 = alias0 - 1 | 0;
-- |   loopVar1 = alias1 + step1 | 0; // or alias1 - step1 | 0
-- |   ...
matchAffineCountedLoop :: Array JsStmt -> Maybe JsStmt
matchAffineCountedLoop body = do
  s0 <- Array.index body 0
  s1 <- Array.index body 1
  let assignStmts = Array.drop 2 body
  aliasPairs <- matchAliasConst s0
  let
    aliasMap = Map.fromFoldable aliasPairs
    loopVars = Map.fromFoldable (map (\(Tuple a v) -> Tuple v a) aliasPairs)
  Tuple counterAlias retExpr <- matchZeroReturn s1
  counterVar <- Map.lookup counterAlias aliasMap
  -- Verify retExpr only references aliases/loop-invariant atoms and has no side effects
  if not (isPureExpr retExpr) then Nothing
  else if Array.length assignStmts /= Array.length aliasPairs then Nothing
  else do
    parsed <- parseAssigns aliasMap counterVar counterAlias assignStmts
    -- Ensure every loop variable is assigned exactly once
    let
      assignedVars = Map.fromFoldable
        (Array.cons (Tuple counterVar true) (map (\(Tuple v _) -> Tuple v true) parsed))
    if Map.size assignedVars /= Map.size loopVars then Nothing
    else
      -- Ensure every step expression is a simple atom not referencing any loop var or alias
      if not (all (stepIsInvariant aliasMap loopVars <<< snd) parsed) then Nothing
    else
      Just (buildFastPath { counterVar, counterAlias, aliases: aliasMap, updates: parsed, retExpr })
  where
  snd (Tuple _ x) = x

matchAliasConst :: JsStmt -> Maybe (Array (Tuple JsIdent JsIdent))
matchAliasConst = case _ of
  JsConst bs ->
    let
      arr = NonEmptyArray.toArray bs
      parsed = Array.mapMaybe
        ( case _ of
            Tuple alias (JsVar (Qualified Nothing lv)) -> Just (Tuple alias lv)
            _ -> Nothing
        )
        arr
    in
      if Array.length parsed == Array.length arr && not (Array.null parsed) then Just parsed
      else Nothing
  _ -> Nothing

matchZeroReturn :: JsStmt -> Maybe (Tuple JsIdent JsExpr)
matchZeroReturn = case _ of
  JsIf (JsBinary JsEq (JsVar (Qualified Nothing id)) (JsInt 0)) [ JsReturn (Just ret) ] [] ->
    Just (Tuple id ret)
  JsIf (JsBinary JsEq (JsInt 0) (JsVar (Qualified Nothing id))) [ JsReturn (Just ret) ] [] ->
    Just (Tuple id ret)
  _ -> Nothing

parseAssigns
  :: Map JsIdent JsIdent
  -> JsIdent
  -> JsIdent
  -> Array JsStmt
  -> Maybe (Array (Tuple JsIdent AccUpdate))
parseAssigns aliasMap counterVar counterAlias stmts = go 0 false []
  where
  go i sawCounter acc
    | i >= Array.length stmts = if sawCounter then Just acc else Nothing
    | otherwise = case Array.index stmts i of
        Just (JsExprStmt (JsAssign (JsVar (Qualified Nothing lhs)) rhs)) ->
          if lhs == counterVar then
            if isDecOne counterAlias counterVar rhs then go (i + 1) true acc
            else Nothing
          else case matchAffineStep aliasMap lhs rhs of
            Just upd -> go (i + 1) sawCounter (Array.snoc acc (Tuple lhs upd))
            Nothing -> Nothing
        _ -> Nothing

isDecOne :: JsIdent -> JsIdent -> JsExpr -> Boolean
isDecOne alias lv = case _ of
  JsBinary JsBitOr (JsBinary JsSub (JsVar (Qualified Nothing id)) (JsInt 1)) (JsInt 0) ->
    id == alias || id == lv
  _ -> false

matchAffineStep :: Map JsIdent JsIdent -> JsIdent -> JsExpr -> Maybe AccUpdate
matchAffineStep aliasMap lhs = case _ of
  JsBinary JsBitOr (JsBinary JsAdd a b) (JsInt 0)
    | isSelf a -> Just (AccAdd b)
    | isSelf b -> Just (AccAdd a)
  JsBinary JsBitOr (JsBinary JsSub a b) (JsInt 0)
    | isSelf a -> Just (AccSub b)
  JsVar (Qualified Nothing id)
    | isSameVar id -> Just (AccAdd (JsInt 0))
  _ -> Nothing
  where
  isSameVar id = id == lhs || Map.lookup id aliasMap == Just lhs
  isSelf = case _ of
    JsVar (Qualified Nothing id) -> isSameVar id
    _ -> false

stepIsInvariant :: Map JsIdent JsIdent -> Map JsIdent JsIdent -> AccUpdate -> Boolean
stepIsInvariant aliasMap loopVars upd =
  let
    e = case upd of
      AccAdd x -> x
      AccSub x -> x
  in
    isSimpleAtom e && not (mentionsAny aliasMap loopVars e)

mentionsAny :: Map JsIdent JsIdent -> Map JsIdent JsIdent -> JsExpr -> Boolean
mentionsAny aliasMap loopVars = go
  where
  go = case _ of
    JsVar (Qualified Nothing id) -> Map.member id aliasMap || Map.member id loopVars
    JsBinary _ a b -> go a || go b
    JsUnary _ a -> go a
    JsComment _ a -> go a
    JsProp a _ -> go a
    _ -> false

isPureExpr :: JsExpr -> Boolean
isPureExpr = go
  where
  go = case _ of
    JsVar _ -> true
    JsInt _ -> true
    JsNumber _ -> true
    JsString _ -> true
    JsBool _ -> true
    JsNull -> true
    JsUndefined -> true
    JsUnary _ e -> go e
    JsBinary _ a b -> go a && go b
    JsTernary c t f -> go c && go t && go f
    JsComment _ e -> go e
    _ -> false

buildFastPath :: AffineLoop -> JsStmt
buildFastPath lp =
  let
    cVar = JsVar (Qualified Nothing lp.counterVar)
    kId = JsGenIdent (identToString lp.counterVar <> "$k")
    kVar = JsVar (Qualified Nothing kId)
    imul a b = JsCall (JsProp (JsGlobal "Math") "imul") [ JsArrayVal a, JsArrayVal b ]
    updateStmts = Array.mapMaybe
      ( \(Tuple lv upd) ->
          let
            lvVar = JsVar (Qualified Nothing lv)
          in
            case upd of
              AccAdd (JsInt 0) -> Nothing
              AccAdd (JsInt 1) ->
                Just
                  ( JsExprStmt
                      (JsAssign lvVar (JsBinary JsBitOr (JsBinary JsAdd lvVar kVar) (JsInt 0)))
                  )
              AccSub (JsInt 1) ->
                Just
                  ( JsExprStmt
                      (JsAssign lvVar (JsBinary JsBitOr (JsBinary JsSub lvVar kVar) (JsInt 0)))
                  )
              AccAdd step ->
                Just
                  ( JsExprStmt
                      ( JsAssign lvVar
                          (JsBinary JsBitOr (JsBinary JsAdd lvVar (imul kVar step)) (JsInt 0))
                      )
                  )
              AccSub step ->
                Just
                  ( JsExprStmt
                      ( JsAssign lvVar
                          (JsBinary JsBitOr (JsBinary JsSub lvVar (imul kVar step)) (JsInt 0))
                      )
                  )
      )
      lp.updates
    finalRet = substAliases lp.aliases lp.counterVar lp.retExpr
  in
    JsIf (JsBinary JsGte cVar (JsInt 0))
      ( [ JsConst (NonEmptyArray.singleton (Tuple kId cVar))
        , JsExprStmt (JsAssign cVar (JsInt 0))
        ]
          <> updateStmts
          <> [ JsReturn (Just finalRet) ]
      )
      []

substAliases :: Map JsIdent JsIdent -> JsIdent -> JsExpr -> JsExpr
substAliases aliases counterVar = go
  where
  go = case _ of
    JsVar (Qualified Nothing id) ->
      case Map.lookup id aliases of
        Just lv
          | lv == counterVar -> JsInt 0
          | otherwise -> JsVar (Qualified Nothing lv)
        Nothing ->
          if id == counterVar then JsInt 0
          else JsVar (Qualified Nothing id)
    JsUnary op e -> JsUnary op (go e)
    JsBinary op a b -> JsBinary op (go a) (go b)
    JsTernary c t f -> JsTernary (go c) (go t) (go f)
    JsComment l e -> JsComment l (go e)
    other -> other
