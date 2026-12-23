-- | General constructor-case deforestation for ternary ADT allocations:
-- | Eliminates short-lived sum-type wrappers (e.g. `Maybe`, `Either`, `Step`)
-- | constructed by a ternary and immediately matched via 2-branch `if`s,
-- | 1-branch terminating `if` + fallthrough, compound `&&` guards, or
-- | chained ternary checks.
module Purjs.JsPass.MaybeDeforest
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , endsWithControlTransfer
  , isSimpleAtom
  , mapBlocksBottomUp
  )
import Purjs.JsPass.MaybeDeforest.Fields
  ( countFieldReads
  , hasExprCapture
  , hasTopDeclCapture
  , onlyFieldReads
  , replaceFieldReads
  , rewriteStmts
  )
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

run :: Array JsStmt -> Array JsStmt
run = mapBlocksBottomUp false rewriteBlock

type CtorApp =
  { tag :: Int
  , fields :: Array JsExpr
  }

type RewriteStep =
  { nextIx :: Int
  , emitted :: Array JsStmt
  }

rewriteBlock :: Array JsStmt -> Array JsStmt
rewriteBlock stmts = go 0 []
  where
  len = Array.length stmts

  go ix acc
    | ix >= len = acc
    | otherwise = case tryRewriteAt stmts ix of
        Just { nextIx, emitted } -> go nextIx (acc <> emitted)
        Nothing -> case Array.index stmts ix of
          Just s -> go (ix + 1) (Array.snoc acc s)
          Nothing -> acc

tryRewriteAt :: Array JsStmt -> Int -> Maybe RewriteStep
tryRewriteAt stmts ix = case tryRewriteTernaryChain stmts ix of
  Just r -> Just r
  Nothing -> case tryRewriteTwoIfs stmts ix of
    Just r -> Just r
    Nothing -> case tryRewriteSingleIf stmts ix of
      Just r -> Just r
      Nothing -> tryRewriteCompoundAndIf stmts ix

tryRewriteTernaryChain :: Array JsStmt -> Int -> Maybe RewriteStep
tryRewriteTernaryChain stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple tmpId (Tuple cond (Tuple ctorT ctorF)) <- matchTernaryCtorBind stmt0
  if ctorT.tag == ctorF.tag then Nothing
  else case Array.index stmts (ix + 1) of
    Just (JsConst bs) | [ Tuple dstId (JsTernary guard eT eF) ] <- NonEmptyArray.toArray bs -> do
      tag1 <- matchGuardTag tmpId guard
      let restStmts = Array.drop (ix + 2) stmts
      if countLocalRefsStmts tmpId restStmts > 0 then Nothing
      else do
        Tuple newCond (Tuple cT cF) <-
          if tag1 == ctorT.tag then Just (Tuple cond (Tuple ctorT ctorF))
          else if tag1 == ctorF.tag then Just (Tuple (negateCond cond) (Tuple ctorF ctorT))
          else Nothing
        if
          not
            ( onlyFieldReads tmpId [ JsReturn (Just eT) ]
                && onlyFieldReads tmpId [ JsReturn (Just eF) ]
            )
            || hasExprCapture tmpId cT.fields eT
            || hasExprCapture tmpId cF.fields eF then Nothing
        else do
          eT' <- inlineTernaryFields tmpId cT.fields eT
          eF' <- inlineTernaryFields tmpId cF.fields eF
          let newStmt = JsConst (NonEmptyArray.singleton (Tuple dstId (JsTernary newCond eT' eF')))
          Just { nextIx: Array.length stmts, emitted: rewriteBlock (Array.cons newStmt restStmts) }
    _ -> Nothing

inlineTernaryFields :: JsIdent -> Array JsExpr -> JsExpr -> Maybe JsExpr
inlineTernaryFields target fields expr =
  let
    counts = countFieldReads target [ JsReturn (Just expr) ]
    buildMap acc ix_ = case acc of
      Nothing -> Nothing
      Just m -> case Array.index fields ix_ of
        Nothing -> Just m
        Just fieldExpr ->
          let
            cnt = case Map.lookup ix_ counts of
              Just n -> n
              Nothing -> 0
          in
            if cnt == 0 then Just m
            else if cnt == 1 || isSimpleAtom fieldExpr then Just (Map.insert ix_ fieldExpr m)
            else Nothing
  in
    case foldl buildMap (Just Map.empty) (Array.range 0 (Array.length fields - 1)) of
      Nothing -> Nothing
      Just repl -> case rewriteStmts target repl [ JsReturn (Just expr) ] of
        [ JsReturn (Just expr') ] -> Just expr'
        _ -> Nothing

tryRewriteCompoundAndIf :: Array JsStmt -> Int -> Maybe RewriteStep
tryRewriteCompoundAndIf stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple tmpId (Tuple cond (Tuple ctorT ctorF)) <- matchTernaryCtorBind stmt0
  if ctorT.tag == ctorF.tag then Nothing
  else case Array.index stmts (ix + 1) of
    Just (JsIf (JsBinary JsAnd guard1 guard2) body1 []) -> do
      tag1 <- matchGuardTag tmpId guard1
      let restStmts = Array.drop (ix + 2) stmts
      if countLocalRefsStmts tmpId restStmts > 0 then Nothing
      else do
        Tuple ifCond ifCtor <-
          if tag1 == ctorT.tag then Just (Tuple cond ctorT)
          else if tag1 == ctorF.tag then Just (Tuple (negateCond cond) ctorF)
          else Nothing
        if
          not (onlyFieldReads tmpId [ JsExprStmt guard2 ] && onlyFieldReads tmpId body1)
            || hasExprCapture tmpId ifCtor.fields guard2
            || hasTopDeclCapture tmpId ifCtor.fields body1 then
          Nothing
        else do
          let rewritten = replaceFieldReads true tmpId ifCtor.fields [ JsIf guard2 body1 [] ]
          Just { nextIx: ix + 2, emitted: [ JsIf ifCond rewritten [] ] }
    _ -> Nothing

tryRewriteTwoIfs :: Array JsStmt -> Int -> Maybe RewriteStep
tryRewriteTwoIfs stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple tmpId (Tuple cond (Tuple ctorT ctorF)) <- matchTernaryCtorBind stmt0
  if ctorT.tag == ctorF.tag then Nothing
  else do
    stmt1 <- Array.index stmts (ix + 1)
    Tuple tag1 body1 <- matchTagIf tmpId stmt1
    stmt2 <- Array.index stmts (ix + 2)
    Tuple tag2 body2 <- matchTagIf tmpId stmt2
    let
      restStart = ix + 3
      hasTrailingFail = case Array.index stmts restStart of
        Just (JsExprStmt (JsRuntimeCall "fail" [])) -> true
        _ -> false
      afterIdx = if hasTrailingFail then restStart + 1 else restStart
      restStmts = Array.drop afterIdx stmts
    if countLocalRefsStmts tmpId restStmts > 0 then Nothing
    else if
      not (endsWithControlTransfer body1 && endsWithControlTransfer body2) && hasTrailingFail then
      Nothing
    else do
      Tuple bodyT bodyF <-
        if tag1 == ctorT.tag && tag2 == ctorF.tag then Just (Tuple body1 body2)
        else if tag1 == ctorF.tag && tag2 == ctorT.tag then Just (Tuple body2 body1)
        else Nothing
      if
        not (onlyFieldReads tmpId bodyT && onlyFieldReads tmpId bodyF)
          || hasTopDeclCapture tmpId ctorT.fields bodyT
          || hasTopDeclCapture tmpId ctorF.fields bodyF then Nothing
      else Just
        { nextIx: afterIdx
        , emitted:
            [ JsIf cond (replaceFieldReads false tmpId ctorT.fields bodyT)
                (replaceFieldReads false tmpId ctorF.fields bodyF)
            ]
        }

tryRewriteSingleIf :: Array JsStmt -> Int -> Maybe RewriteStep
tryRewriteSingleIf stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple tmpId (Tuple cond (Tuple ctorT ctorF)) <- matchTernaryCtorBind stmt0
  if ctorT.tag == ctorF.tag then Nothing
  else do
    stmt1 <- Array.index stmts (ix + 1)
    Tuple tag1 body1 <- matchTagIf tmpId stmt1
    if not (endsWithControlTransfer body1) then Nothing
    else do
      let restStmts = Array.drop (ix + 2) stmts
      Tuple ifCond (Tuple ifCtor fallCtor) <-
        if tag1 == ctorT.tag then Just (Tuple cond (Tuple ctorT ctorF))
        else if tag1 == ctorF.tag then Just (Tuple (negateCond cond) (Tuple ctorF ctorT))
        else Nothing
      if
        not (onlyFieldReads tmpId body1 && onlyFieldReads tmpId restStmts)
          || hasTopDeclCapture tmpId ifCtor.fields body1
          || hasTopDeclCapture tmpId fallCtor.fields restStmts then Nothing
      else do
        let
          hoistAllFall = case restStmts of
            [ JsReturn _ ] -> false
            _ -> true
          body1' = replaceFieldReads false tmpId ifCtor.fields body1
          rest' = replaceFieldReads hoistAllFall tmpId fallCtor.fields restStmts
        Just
          { nextIx: Array.length stmts, emitted: [ JsIf ifCond body1' [] ] <> rewriteBlock rest' }

negateCond :: JsExpr -> JsExpr
negateCond = case _ of
  JsUnary JsNot e -> e
  JsBinary JsEq a b -> JsBinary JsNotEq a b
  JsBinary JsNotEq a b -> JsBinary JsEq a b
  other -> JsUnary JsNot other

matchGuardTag :: JsIdent -> JsExpr -> Maybe Int
matchGuardTag target = case _ of
  JsBinary JsEq (JsProp (JsVar (Qualified Nothing id)) "tag") tagExpr | id == target ->
    extractIntTag tagExpr
  JsBinary JsEq (JsVar (Qualified Nothing id))
    (JsVar (Qualified (Just (ModuleName "Data.Maybe")) nid))
    | id == target && nid == JsUserIdent (Ident "Nothing") -> Just 0
  JsBinary JsNotEq (JsVar (Qualified Nothing id))
    (JsVar (Qualified (Just (ModuleName "Data.Maybe")) nid))
    | id == target && nid == JsUserIdent (Ident "Nothing") -> Just 1
  _ -> Nothing

matchTernaryCtorBind :: JsStmt -> Maybe (Tuple JsIdent (Tuple JsExpr (Tuple CtorApp CtorApp)))
matchTernaryCtorBind = case _ of
  JsConst bs | [ Tuple id (JsTernary cond t f) ] <- NonEmptyArray.toArray bs -> do
    ct <- extractCtorApp t
    cf <- extractCtorApp f
    Just (Tuple id (Tuple cond (Tuple ct cf)))
  _ -> Nothing

extractCtorApp :: JsExpr -> Maybe CtorApp
extractCtorApp = case _ of
  JsCall _ args | Just { head: JsArrayVal tagExpr, tail } <- Array.uncons args -> do
    tag <- extractIntTag tagExpr
    fields <- traverseArrayVals tail
    Just { tag, fields }
  JsObject elems | Just { tag, fields } <- extractObjectCtor elems ->
    Just { tag, fields }
  JsVar (Qualified (Just (ModuleName "Data.Maybe")) id)
    | id == JsUserIdent (Ident "Nothing") ->
        Just { tag: 0, fields: [] }
  _ -> Nothing

extractObjectCtor :: Array JsObjElem -> Maybe CtorApp
extractObjectCtor elems = case Array.uncons elems of
  Just { head: JsObjProp "tag" tagExpr, tail } -> do
    tag <- extractIntTag tagExpr
    fields <- traverseObjFields 1 tail
    Just { tag, fields }
  Just { head: JsObjProp "_1" _, tail: _ } -> do
    fields <- traverseObjFields 1 elems
    Just { tag: 1, fields }
  _ -> Nothing

traverseObjFields :: Int -> Array JsObjElem -> Maybe (Array JsExpr)
traverseObjFields start elems = go start elems []
  where
  go idx rem acc = case Array.uncons rem of
    Nothing -> Just acc
    Just { head: JsObjProp k v, tail }
      | k == ("_" <> show idx) -> go (idx + 1) tail (Array.snoc acc v)
    _ -> Nothing

traverseArrayVals :: Array JsArrayElem -> Maybe (Array JsExpr)
traverseArrayVals elems =
  let
    vals = Array.mapMaybe
      ( case _ of
          JsArrayVal e -> Just e
          JsArraySpread _ -> Nothing
      )
      elems
  in
    if Array.length vals == Array.length elems then Just vals else Nothing

extractIntTag :: JsExpr -> Maybe Int
extractIntTag = case _ of
  JsInt n -> Just n
  JsComment _ (JsInt n) -> Just n
  _ -> Nothing

matchTagIf :: JsIdent -> JsStmt -> Maybe (Tuple Int (Array JsStmt))
matchTagIf target = case _ of
  JsIf guard body [] -> do
    tag <- matchGuardTag target guard
    Just (Tuple tag body)
  _ -> Nothing
