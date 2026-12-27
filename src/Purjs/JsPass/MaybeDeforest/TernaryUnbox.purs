-- | General unboxing for non-escaping ternary ADT allocations (such as
-- | `STArray.peek` / `Array.index` producing `cond ? { _1: arr[i] } : Nothing`)
-- | when consumed inside embedded expressions, across intervening read-only
-- | statements, or across mutations via in-place scalar splitting (`$ok` / `$v`).
module Purjs.JsPass.MaybeDeforest.TernaryUnbox
  ( tryUnboxTernaryCtor
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (all, foldl)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsExpr
  , countLocalRefsStmts
  , declaredInStmts
  , isPureExpr
  , isSimpleAtom
  , localRefsInExpr
  )
import Purjs.JsPass.MaybeDeforest.CtorMatch
  ( CtorApp
  , extractCtorApp
  , matchGuardTag
  , negateCond
  )
import Purjs.JsPass.MaybeDeforest.Fields
  ( countFieldReads
  , hasExprCapture
  , onlyFieldReads
  , refInsideLoopOrArrow
  , rewriteStmts
  )
import Purjs.JsPass.MaybeDeforest.ScalarSplit (tryScalarSplit)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type UnboxResult =
  { nextIx :: Int
  , emitted :: Array JsStmt
  }

-- | Try to eliminate `const m = cond ? ctorT : ctorF` when `m` never escapes
-- | in the remaining block:
-- | 1. Direct zero-temp substitution into a single embedded ternary consumer
-- |    when `cond`, fields, intervening statements, and prior subexpressions
-- |    are all strictly read-only.
-- | 2. In-place scalar splitting (`const m$ok = cond; const m$v = m$ok ? f : undefined;`)
-- |    for 1-nullary + 1-payload sum types across arbitrary mutations.
tryUnboxTernaryCtor
  :: Set JsIdent
  -> Set JsIdent
  -> (Array JsStmt -> Array JsStmt)
  -> Array JsStmt
  -> Int
  -> Maybe UnboxResult
tryUnboxTernaryCtor mutated used rw stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple tmpId (Tuple cond (Tuple ctorT ctorF)) <- matchTernaryCtor stmt0
  if ctorT.tag == ctorF.tag then Nothing
  else
    let
      rest = Array.drop (ix + 1) stmts
    in
      case tryDirectInline mutated rw ix tmpId cond ctorT ctorF rest of
        Just res -> Just res
        Nothing -> tryScalarSplit used rw ix tmpId cond ctorT ctorF rest

matchTernaryCtor :: JsStmt -> Maybe (Tuple JsIdent (Tuple JsExpr (Tuple CtorApp CtorApp)))
matchTernaryCtor = case _ of
  JsConst bs | [ Tuple id (JsTernary cond t f) ] <- NonEmptyArray.toArray bs -> do
    ct <- extractCtorApp t
    cf <- extractCtorApp f
    Just (Tuple id (Tuple cond (Tuple ct cf)))
  _ -> Nothing

tryDirectInline
  :: Set JsIdent
  -> (Array JsStmt -> Array JsStmt)
  -> Int
  -> JsIdent
  -> JsExpr
  -> CtorApp
  -> CtorApp
  -> Array JsStmt
  -> Maybe UnboxResult
tryDirectInline mutated rw ix tmpId cond ctorT ctorF rest = do
  if
    not (isReadOnlyExpr mutated cond)
      || not (all (isReadOnlyExpr mutated) ctorT.fields)
      || not (all (isReadOnlyExpr mutated) ctorF.fields) then
    Nothing
  else do
    useIx <- findSoleUseIndex tmpId rest
    let
      between = Array.take useIx rest
      after = Array.drop (useIx + 1) rest
      allRefs = Set.unions
        ( [ localRefsInExpr cond ]
            <> map localRefsInExpr ctorT.fields
            <> map localRefsInExpr ctorF.fields
        )
    if
      not (all (isReadOnlyConstStmt mutated) between)
        || not (Set.isEmpty (Set.intersection allRefs (declaredInStmts between))) then
      Nothing
    else do
      useStmt <- Array.index rest useIx
      if not (Set.isEmpty (Set.intersection allRefs (declaredInStmts [ useStmt ]))) then Nothing
      else do
        useStmt' <- replaceSingleTernaryInStmt mutated tmpId cond ctorT ctorF useStmt
        if countLocalRefsStmts tmpId [ useStmt' ] /= 0 then Nothing
        else
          Just
            { nextIx: ix + 1 + Array.length rest
            , emitted: rw (between <> [ useStmt' ] <> after)
            }

findSoleUseIndex :: JsIdent -> Array JsStmt -> Maybe Int
findSoleUseIndex target stmts = go 0 Nothing
  where
  len = Array.length stmts

  go i found
    | i >= len = found
    | otherwise = case Array.index stmts i of
        Nothing -> found
        Just s ->
          if countLocalRefsStmts target [ s ] == 0 then go (i + 1) found
          else case found of
            Nothing -> go (i + 1) (Just i)
            Just _ -> Nothing

replaceSingleTernaryInStmt
  :: Set JsIdent -> JsIdent -> JsExpr -> CtorApp -> CtorApp -> JsStmt -> Maybe JsStmt
replaceSingleTernaryInStmt mutated tmpId cond ctorT ctorF = case _ of
  JsConst bs | [ Tuple id e ] <- NonEmptyArray.toArray bs ->
    JsConst <<< NonEmptyArray.singleton <<< Tuple id <$>
      replaceInExpr mutated tmpId cond ctorT ctorF e
  JsExprStmt e ->
    JsExprStmt <$> replaceInExpr mutated tmpId cond ctorT ctorF e
  JsReturn (Just e) ->
    JsReturn <<< Just <$> replaceInExpr mutated tmpId cond ctorT ctorF e
  JsIf c t f
    | countLocalRefsStmts tmpId t == 0 && countLocalRefsStmts tmpId f == 0 ->
        (\c' -> JsIf c' t f) <$> replaceInExpr mutated tmpId cond ctorT ctorF c
  _ -> Nothing

replaceInExpr
  :: Set JsIdent -> JsIdent -> JsExpr -> CtorApp -> CtorApp -> JsExpr -> Maybe JsExpr
replaceInExpr mutated tmpId cond ctorT ctorF expr = case expr of
  JsTernary guard e1 e2 | Just tag1 <- matchGuardTag tmpId guard ->
    rewriteTernaryNode tmpId cond ctorT ctorF tag1 e1 e2
  JsUnary op e -> JsUnary op <$> replaceInExpr mutated tmpId cond ctorT ctorF e
  JsBinary op a b
    | countLocalRefsExpr tmpId a > 0 && countLocalRefsExpr tmpId b == 0 ->
        (\a' -> JsBinary op a' b) <$> replaceInExpr mutated tmpId cond ctorT ctorF a
    | op /= JsAnd && op /= JsOr
    , countLocalRefsExpr tmpId a == 0 && countLocalRefsExpr tmpId b > 0
    , isReadOnlyExpr mutated a ->
        JsBinary op a <$> replaceInExpr mutated tmpId cond ctorT ctorF b
  JsCall fn args
    | countLocalRefsExpr tmpId fn == 0
    , isReadOnlyExpr mutated fn ->
        JsCall fn <$> replaceInArgs mutated tmpId cond ctorT ctorF args
  JsRuntimeCall h args ->
    JsRuntimeCall h <$> replaceInExprs mutated tmpId cond ctorT ctorF args
  JsIntrinsic op args ->
    JsIntrinsic op <$> replaceInExprs mutated tmpId cond ctorT ctorF args
  JsProp e p -> (\e' -> JsProp e' p) <$> replaceInExpr mutated tmpId cond ctorT ctorF e
  JsIndex a b
    | countLocalRefsExpr tmpId a > 0 && countLocalRefsExpr tmpId b == 0 ->
        (\a' -> JsIndex a' b) <$> replaceInExpr mutated tmpId cond ctorT ctorF a
    | countLocalRefsExpr tmpId a == 0 && countLocalRefsExpr tmpId b > 0
    , isReadOnlyExpr mutated a ->
        JsIndex a <$> replaceInExpr mutated tmpId cond ctorT ctorF b
  JsAssign lhs@(JsVar _) rhs | countLocalRefsExpr tmpId lhs == 0 ->
    JsAssign lhs <$> replaceInExpr mutated tmpId cond ctorT ctorF rhs
  JsComment l e -> JsComment l <$> replaceInExpr mutated tmpId cond ctorT ctorF e
  _ -> Nothing

replaceInArgs
  :: Set JsIdent
  -> JsIdent
  -> JsExpr
  -> CtorApp
  -> CtorApp
  -> Array JsArrayElem
  -> Maybe (Array JsArrayElem)
replaceInArgs mutated tmpId cond ctorT ctorF elems = go 0 []
  where
  len = Array.length elems

  go i acc
    | i >= len = Nothing
    | otherwise = case Array.index elems i of
        Just (JsArrayVal e)
          | countLocalRefsExpr tmpId e > 0 ->
              let
                rest = Array.drop (i + 1) elems
              in
                if Array.any (\el -> countLocalRefsExpr tmpId (arrElemE el) > 0) rest then Nothing
                else do
                  e' <- replaceInExpr mutated tmpId cond ctorT ctorF e
                  Just (Array.snoc acc (JsArrayVal e') <> rest)
          | isReadOnlyExpr mutated e -> go (i + 1) (Array.snoc acc (JsArrayVal e))
        _ -> Nothing

replaceInExprs
  :: Set JsIdent
  -> JsIdent
  -> JsExpr
  -> CtorApp
  -> CtorApp
  -> Array JsExpr
  -> Maybe (Array JsExpr)
replaceInExprs mutated tmpId cond ctorT ctorF es = go 0 []
  where
  len = Array.length es

  go i acc
    | i >= len = Nothing
    | otherwise = case Array.index es i of
        Just e
          | countLocalRefsExpr tmpId e > 0 ->
              let
                rest = Array.drop (i + 1) es
              in
                if Array.any (\x -> countLocalRefsExpr tmpId x > 0) rest then Nothing
                else do
                  e' <- replaceInExpr mutated tmpId cond ctorT ctorF e
                  Just (Array.snoc acc e' <> rest)
          | isReadOnlyExpr mutated e -> go (i + 1) (Array.snoc acc e)
        _ -> Nothing

rewriteTernaryNode
  :: JsIdent -> JsExpr -> CtorApp -> CtorApp -> Int -> JsExpr -> JsExpr -> Maybe JsExpr
rewriteTernaryNode tmpId cond ctorT ctorF tag1 e1 e2 = do
  Tuple newCond (Tuple cT cF) <-
    if tag1 == ctorT.tag then Just (Tuple cond (Tuple ctorT ctorF))
    else if tag1 == ctorF.tag then Just (Tuple (negateCond cond) (Tuple ctorF ctorT))
    else Nothing
  if
    not (onlyFieldReads tmpId [ JsReturn (Just e1) ] && onlyFieldReads tmpId [ JsReturn (Just e2) ])
      || hasExprCapture tmpId cT.fields e1
      || hasExprCapture tmpId cF.fields e2 then
    Nothing
  else do
    e1' <- inlineReadOnlyFields tmpId cT.fields e1
    e2' <- inlineReadOnlyFields tmpId cF.fields e2
    Just (JsTernary newCond e1' e2')

inlineReadOnlyFields :: JsIdent -> Array JsExpr -> JsExpr -> Maybe JsExpr
inlineReadOnlyFields target fields expr =
  let
    retBody = [ JsReturn (Just expr) ]
    counts = countFieldReads target retBody
    buildMap acc ix_ = case acc of
      Nothing -> Nothing
      Just m -> case Array.index fields ix_ of
        Nothing -> Just m
        Just fieldExpr ->
          let
            cnt = maybe 0 identity (Map.lookup ix_ counts)
          in
            if cnt == 0 then
              if isPureExpr fieldExpr then Just m else Nothing
            else if
              isSimpleAtom fieldExpr
                || (cnt == 1 && not (refInsideLoopOrArrow target ix_ retBody)) then
              Just (Map.insert ix_ fieldExpr m)
            else Nothing
  in
    case foldl buildMap (Just Map.empty) (Array.range 0 (Array.length fields - 1)) of
      Nothing -> Nothing
      Just repl -> case rewriteStmts target repl retBody of
        [ JsReturn (Just expr') ] -> Just expr'
        _ -> Nothing

isReadOnlyConstStmt :: Set JsIdent -> JsStmt -> Boolean
isReadOnlyConstStmt mutated = case _ of
  JsConst bs -> all (\(Tuple _ e) -> isReadOnlyExpr mutated e) bs
  _ -> false

isReadOnlyExpr :: Set JsIdent -> JsExpr -> Boolean
isReadOnlyExpr mutated = go
  where
  go = case _ of
    JsVar (Qualified Nothing id) -> not (Set.member id mutated)
    JsVar (Qualified (Just _) _) -> true
    JsForeignVar _ -> true
    JsRuntimeRef _ -> true
    JsGlobal _ -> true
    JsInt _ -> true
    JsNumber _ -> true
    JsString _ -> true
    JsBool _ -> true
    JsNull -> true
    JsUndefined -> true
    JsProp e _ -> go e
    JsIndex a b -> go a && go b
    JsArray es -> all (go <<< arrElemE) es
    JsObject es -> all (go <<< objElemE) es
    JsIntrinsic _ args -> all go args
    JsUnary JsDelete _ -> false
    JsUnary _ e -> go e
    JsBinary JsInstanceOf _ _ -> false
    JsBinary _ a b -> go a && go b
    JsTernary c t f -> go c && go t && go f
    JsComment _ e -> go e
    _ -> false

arrElemE :: JsArrayElem -> JsExpr
arrElemE = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objElemE :: JsObjElem -> JsExpr
objElemE = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e
