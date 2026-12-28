-- | General module-local inlining of tiny pure/guard-return top-level leaf
-- | functions (e.g. bounds-checked array peeks `peekInt$e`/`stAtOr0$e`/`codeAt$u`
-- | and small predicate/arithmetic helpers). Eliminates call overhead and frees
-- | `STArray` arguments from escaping so `Purjs.JsPass.IntArrayOpt` can unbox
-- | them into `Int32Array`.
module Purjs.JsPass.InlineSmallTop
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Foldable (all, foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsObjElem(..)
  , JsStmt(..)
  , identToString
  )
import Purjs.JsPass.AstUtil
  ( declaredInStmts
  , isSimpleAtom
  , localRefsInExpr
  , substExpr
  )
import Purjs.JsPass.IifeSimplify.BetaReduce (extractPlainArgs)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type SmallFn =
  { params :: Array JsIdent
  , body :: JsExpr
  }

run :: Array JsStmt -> Array JsStmt
run stmts =
  let
    fns = collectSmallFns stmts
  in
    if Map.isEmpty fns then stmts
    else map (rwTopStmt fns) stmts

collectSmallFns :: Array JsStmt -> Map JsIdent SmallFn
collectSmallFns = foldl step Map.empty
  where
  step acc = case _ of
    JsConst bs
      | [ Tuple fnId (JsArrow params body) ] <- NEA.toArray bs
      , n <- Array.length params
      , n >= 1 && n <= 4
      , Set.size (Set.fromFoldable params) == n
      , Just bodyExpr <- extractLeafExpr body
      , exprSize bodyExpr <= 24
      , isPureLeafExpr bodyExpr
      , Set.isEmpty (Set.difference (localRefsInExpr bodyExpr) (Set.fromFoldable params)) ->
          Map.insert fnId { params, body: bodyExpr } acc
    _ -> acc

extractLeafExpr :: Array JsStmt -> Maybe JsExpr
extractLeafExpr = case _ of
  [ JsReturn (Just e) ] -> Just e
  [ JsIf c [ JsReturn (Just e1) ] [], JsReturn (Just e2) ] -> Just (JsTernary c e1 e2)
  [ JsIf c [ JsReturn (Just e1) ] [ JsReturn (Just e2) ] ] -> Just (JsTernary c e1 e2)
  _ -> Nothing

isPureLeafExpr :: JsExpr -> Boolean
isPureLeafExpr = case _ of
  JsCall _ _ -> false
  JsNew _ _ -> false
  JsArrow _ _ -> false
  JsAssign _ _ -> false
  JsRuntimeCall _ _ -> false
  JsIntrinsic _ args -> all isPureLeafExpr args
  JsArray es -> all (isPureLeafExpr <<< arrE) es
  JsObject es -> all (isPureLeafExpr <<< objE) es
  JsProp e _ -> isPureLeafExpr e
  JsIndex a b -> isPureLeafExpr a && isPureLeafExpr b
  JsUnary _ e -> isPureLeafExpr e
  JsBinary _ a b -> isPureLeafExpr a && isPureLeafExpr b
  JsTernary c t f -> isPureLeafExpr c && isPureLeafExpr t && isPureLeafExpr f
  JsSeq es -> all isPureLeafExpr es
  JsPure e -> isPureLeafExpr e
  JsComment _ e -> isPureLeafExpr e
  _ -> true

exprSize :: JsExpr -> Int
exprSize = case _ of
  JsIntrinsic _ args -> 1 + sumSizes args
  JsArray es -> 1 + sumSizes (map arrE es)
  JsObject es -> 1 + sumSizes (map objE es)
  JsProp e _ -> 1 + exprSize e
  JsIndex a b -> 1 + exprSize a + exprSize b
  JsUnary _ e -> 1 + exprSize e
  JsBinary _ a b -> 1 + exprSize a + exprSize b
  JsTernary c t f -> 1 + exprSize c + exprSize t + exprSize f
  JsSeq es -> 1 + sumSizes es
  JsPure e -> exprSize e
  JsComment _ e -> exprSize e
  _ -> 1
  where
  sumSizes = foldl (\a e -> a + exprSize e) 0

rwTopStmt :: Map JsIdent SmallFn -> JsStmt -> JsStmt
rwTopStmt fns = case _ of
  JsConst bs -> JsConst (map (\(Tuple id e) -> Tuple id (rwExpr fns Set.empty false e)) bs)
  other -> other

rwBlock :: Map JsIdent SmallFn -> Set JsIdent -> Array JsStmt -> Array JsStmt
rwBlock fns shadowed0 stmts =
  let
    sh = Set.union shadowed0 (declaredInStmts stmts)
  in
    map (rwStmt fns sh) stmts

rwStmt :: Map JsIdent SmallFn -> Set JsIdent -> JsStmt -> JsStmt
rwStmt fns sh = case _ of
  JsConst bs ->
    JsConst (map (\(Tuple id e) -> Tuple id (rwExpr fns sh (NEA.length bs == 1) e)) bs)
  JsLet bs ->
    JsLet (map (\(Tuple id mb) -> Tuple id (map (rwExpr fns sh (NEA.length bs == 1)) mb)) bs)
  JsExprStmt (JsAssign lhs rhs) ->
    JsExprStmt (JsAssign (rwExpr fns sh false lhs) (rwExpr fns sh true rhs))
  JsExprStmt e -> JsExprStmt (rwExpr fns sh false e)
  JsReturn mb -> JsReturn (map (rwExpr fns sh true) mb)
  JsIf c t f -> JsIf (rwExpr fns sh false c) (rwBlock fns sh t) (rwBlock fns sh f)
  JsWhile c b -> JsWhile (rwExpr fns sh false c) (rwBlock fns sh b)
  JsFor r ->
    let
      shI = Set.insert r.initIdent
        ( case r.endIdent of
            Just (Tuple id _) -> Set.insert id sh
            Nothing -> sh
        )
    in
      JsFor r
        { initExpr = rwExpr fns sh false r.initExpr
        , endIdent = map (\(Tuple id e) -> Tuple id (rwExpr fns sh false e)) r.endIdent
        , cond = rwExpr fns shI false r.cond
        , step = rwExpr fns shI false r.step
        , body = rwBlock fns shI r.body
        }
  JsForIn r ->
    let
      shI = Set.insert r.keyIdent sh
    in
      JsForIn r { objExpr = rwExpr fns sh false r.objExpr, body = rwBlock fns shI r.body }
  JsLabeled l b -> JsLabeled l (rwBlock fns sh b)
  other -> other

rwExpr :: Map JsIdent SmallFn -> Set JsIdent -> Boolean -> JsExpr -> JsExpr
rwExpr fns sh allowIife = case _ of
  JsCall (JsVar (Qualified Nothing fnId)) rawArgs
    | not (Set.member fnId sh)
    , Just fn <- Map.lookup fnId fns
    , Just rawVals <- extractPlainArgs rawArgs
    , Array.length rawVals == Array.length fn.params ->
        let
          args = map (rwExpr fns sh false) rawVals
        in
          case inlineSmallCall allowIife fn args of
            Just inlined -> inlined
            Nothing -> JsCall (JsVar (Qualified Nothing fnId)) (map JsArrayVal args)
  JsRuntimeCall h args -> JsRuntimeCall h (map (rwExpr fns sh false) args)
  JsIntrinsic op args -> JsIntrinsic op (map (rwExpr fns sh false) args)
  JsArray es -> JsArray (map (mapArr (rwExpr fns sh false)) es)
  JsObject es -> JsObject (map (mapObj (rwExpr fns sh false)) es)
  JsProp e p -> JsProp (rwExpr fns sh false e) p
  JsIndex a b -> JsIndex (rwExpr fns sh false a) (rwExpr fns sh false b)
  JsCall fn args -> JsCall (rwExpr fns sh false fn) (map (mapArr (rwExpr fns sh false)) args)
  JsNew fn args -> JsNew (rwExpr fns sh false fn) (map (mapArr (rwExpr fns sh false)) args)
  JsArrow ps body -> JsArrow ps (rwBlock fns (Set.union sh (Set.fromFoldable ps)) body)
  JsUnary op e -> JsUnary op (rwExpr fns sh false e)
  JsBinary op a b -> JsBinary op (rwExpr fns sh false a) (rwExpr fns sh false b)
  JsTernary c t f -> JsTernary (rwExpr fns sh false c) (rwExpr fns sh false t)
    (rwExpr fns sh false f)
  JsAssign a b -> JsAssign (rwExpr fns sh false a) (rwExpr fns sh false b)
  JsSeq es -> JsSeq (map (rwExpr fns sh false) es)
  JsPure e -> JsPure (rwExpr fns sh false e)
  JsComment l e -> JsComment l (rwExpr fns sh false e)
  other -> other

inlineSmallCall :: Boolean -> SmallFn -> Array JsExpr -> Maybe JsExpr
inlineSmallCall allowIife fn args
  | all isSimpleAtom args =
      Just (foldl (\e (Tuple p a) -> substExpr p a e) fn.body (Array.zip fn.params args))
  | allowIife =
      let
        step acc (Tuple p a)
          | isSimpleLiteral a =
              acc { body = substExpr p a acc.body }
          | otherwise =
              let
                p' = JsGenIdent (identToString p <> "$in")
              in
                { binds: Array.snoc acc.binds (JsConst (NEA.singleton (Tuple p' a)))
                , body: substExpr p (JsVar (Qualified Nothing p')) acc.body
                }
        res = foldl step { binds: [], body: fn.body } (Array.zip fn.params args)
      in
        Just (JsCall (JsArrow [] (Array.snoc res.binds (JsReturn (Just res.body)))) [])
  | otherwise = Nothing

isSimpleLiteral :: JsExpr -> Boolean
isSimpleLiteral = case _ of
  JsInt _ -> true
  JsNumber _ -> true
  JsString _ -> true
  JsBool _ -> true
  JsNull -> true
  JsUndefined -> true
  _ -> false

arrE :: JsArrayElem -> JsExpr
arrE = case _ of
  JsArrayVal e -> e
  JsArraySpread e -> e

objE :: JsObjElem -> JsExpr
objE = case _ of
  JsObjProp _ e -> e
  JsObjSpread e -> e

mapArr :: (JsExpr -> JsExpr) -> JsArrayElem -> JsArrayElem
mapArr f = case _ of
  JsArrayVal e -> JsArrayVal (f e)
  JsArraySpread e -> JsArraySpread (f e)

mapObj :: (JsExpr -> JsExpr) -> JsObjElem -> JsObjElem
mapObj f = case _ of
  JsObjProp k e -> JsObjProp k (f e)
  JsObjSpread e -> JsObjSpread (f e)
