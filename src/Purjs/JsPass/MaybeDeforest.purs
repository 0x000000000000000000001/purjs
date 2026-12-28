-- | General constructor-case deforestation for ternary ADT allocations:
-- | Eliminates short-lived sum-type wrappers (e.g. `Maybe`, `Either`, `Step`)
-- | constructed by a ternary and immediately matched via 2-branch `if`s,
-- | 1-branch terminating `if` + fallthrough, compound `&&` guards, or
-- | chained ternary checks.
module Purjs.JsPass.MaybeDeforest
  ( run
  , runOpt
  , runWithTagsOpt
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsStmt(..)
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , declaredInStmts
  , endsWithControlTransfer
  , isImmutablePureExpr
  , isLiteralExpr
  , isPureExpr
  , isSimpleAtom
  , localRefsInExpr
  , localRefsInStmts
  , mapArrayOpt
  , mapBlocksBottomUpOpt
  , mutatedVarsInStmts
  )
import Purjs.JsPass.MaybeDeforest.Fields
  ( CtorApp
  , countFieldReads
  , extractCtorApp
  , hasExprCapture
  , hasTopDeclCapture
  , matchGuardTag
  , matchTagIf
  , negateCond
  , onlyFieldReads
  , refInsideLoopOrArrow
  , replaceFieldReads
  , rewriteStmts
  )
import Purjs.JsPass.MaybeDeforest.IifeCtor
  ( ConstTagMap
  , collectConstTagFns
  , tryRewriteConstCtorBind
  , tryRewriteConstTagTernary
  , tryRewriteCtorIifeConsumer
  , tryRewriteIifeChain
  )
import Purjs.JsPass.MaybeDeforest.LetSplit (tryLetBranchSplit)
import Purjs.JsPass.MaybeDeforest.TernaryUnbox (tryUnboxTernaryCtor)
import Purjs.JsPass.Scope (allBoundInStmts)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run stmts = fromMaybe stmts (runOpt stmts)

runOpt :: Array JsStmt -> Maybe (Array JsStmt)
runOpt stmts = runWithTagsOpt (collectConstTagFns stmts) stmts

runWithTagsOpt :: ConstTagMap -> Array JsStmt -> Maybe (Array JsStmt)
runWithTagsOpt constTags stmts =
  let
    topDecls = declaredInStmts stmts
    topMut = foldl
      ( \acc s -> case s of
          JsLet bs -> foldl (\a (Tuple id _) -> Set.insert id a) acc bs
          _ -> acc
      )
      Set.empty
      stmts
    runTop stmt =
      let
        mutated = Set.union topMut (mutatedVarsInStmts [ stmt ])
        fnUsed = Set.unions [ topDecls, allBoundInStmts [ stmt ], localRefsInStmts [ stmt ] ]
      in
        case mapBlocksBottomUpOpt false (rewriteBlockOpt constTags mutated fnUsed) [ stmt ] of
          Just [ s' ] -> Just s'
          _ -> Nothing
  in
    mapArrayOpt runTop stmts

type RewriteStep =
  { nextIx :: Int
  , emitted :: Array JsStmt
  }

rewriteBlock :: ConstTagMap -> Set JsIdent -> Set JsIdent -> Array JsStmt -> Array JsStmt
rewriteBlock constTags mutated enclosingUsed stmts =
  fromMaybe stmts (rewriteBlockOpt constTags mutated enclosingUsed stmts)

rewriteBlockOpt
  :: ConstTagMap -> Set JsIdent -> Set JsIdent -> Array JsStmt -> Maybe (Array JsStmt)
rewriteBlockOpt constTags mutated enclosingUsed stmts = scan 0
  where
  len = Array.length stmts
  blkUsed = Set.unions [ enclosingUsed, allBoundInStmts stmts, localRefsInStmts stmts ]

  scan ix
    | ix >= len = Nothing
    | otherwise = case tryRewriteAt constTags mutated blkUsed stmts ix of
        Just { nextIx, emitted } -> Just (go nextIx (Array.slice 0 ix stmts <> emitted))
        Nothing -> scan (ix + 1)

  go ix acc
    | ix >= len = acc
    | otherwise = case tryRewriteAt constTags mutated blkUsed stmts ix of
        Just { nextIx, emitted } -> go nextIx (acc <> emitted)
        Nothing -> case Array.index stmts ix of
          Just s -> go (ix + 1) (Array.snoc acc s)
          Nothing -> acc

tryRewriteAt
  :: ConstTagMap -> Set JsIdent -> Set JsIdent -> Array JsStmt -> Int -> Maybe RewriteStep
tryRewriteAt constTags mutated used stmts ix =
  let
    rw = rewriteBlock constTags mutated used
  in
    case tryRewriteConstCtorBind mutated used rw stmts ix of
      Just r -> Just r
      Nothing -> case tryRewriteTernaryChain constTags mutated used stmts ix of
        Just r -> Just r
        Nothing -> case tryRewriteTwoIfs mutated used stmts ix of
          Just r -> Just r
          Nothing -> case tryRewriteIfElse mutated used stmts ix of
            Just r -> Just r
            Nothing ->
              case tryRewriteConstTagTernary constTags mutated used rw stmts ix of
                Just r -> Just r
                Nothing -> case tryRewriteSingleIf constTags mutated used stmts ix of
                  Just r -> Just r
                  Nothing -> case tryRewriteCompoundAndIf mutated used stmts ix of
                    Just r -> Just r
                    Nothing ->
                      case tryRewriteIifeChain constTags rw stmts ix of
                        Just r -> Just r
                        Nothing -> case tryRewriteCtorIifeConsumer mutated used rw stmts ix of
                          Just r -> Just r
                          Nothing -> case tryUnboxTernaryCtor mutated used rw stmts ix of
                            Just r -> Just r
                            Nothing -> tryLetBranchSplit used rw stmts ix

tryRewriteTernaryChain
  :: ConstTagMap -> Set JsIdent -> Set JsIdent -> Array JsStmt -> Int -> Maybe RewriteStep
tryRewriteTernaryChain constTags mutated used stmts ix = do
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
          eT' <- inlineTernaryFields mutated tmpId cT.fields eT
          eF' <- inlineTernaryFields mutated tmpId cF.fields eF
          let newStmt = JsConst (NonEmptyArray.singleton (Tuple dstId (JsTernary newCond eT' eF')))
          Just
            { nextIx: Array.length stmts
            , emitted: rewriteBlock constTags mutated used (Array.cons newStmt restStmts)
            }
    _ -> Nothing

inlineTernaryFields :: Set JsIdent -> JsIdent -> Array JsExpr -> JsExpr -> Maybe JsExpr
inlineTernaryFields mutated target fields expr =
  let
    retBody = [ JsReturn (Just expr) ]
    counts = countFieldReads target retBody
    isDirectField1 =
      Array.length fields == 1 && expr == JsProp (JsVar (Qualified Nothing target)) "_1"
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
            if cnt == 0 then
              if isPureExpr fieldExpr then Just m else Nothing
            else if
              isLiteralExpr fieldExpr
                ||
                  ( isImmutablePureExpr mutated fieldExpr
                      &&
                        ( isSimpleAtom fieldExpr
                            || (cnt == 1 && not (refInsideLoopOrArrow target ix_ retBody))
                        )
                  )
                || (cnt == 1 && isDirectField1) then
              Just (Map.insert ix_ fieldExpr m)
            else Nothing
  in
    case foldl buildMap (Just Map.empty) (Array.range 0 (Array.length fields - 1)) of
      Nothing -> Nothing
      Just repl -> case rewriteStmts target repl retBody of
        [ JsReturn (Just expr') ] -> Just expr'
        _ -> Nothing

tryRewriteCompoundAndIf :: Set JsIdent -> Set JsIdent -> Array JsStmt -> Int -> Maybe RewriteStep
tryRewriteCompoundAndIf mutated used stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple tmpId (Tuple cond (Tuple ctorT ctorF)) <- matchTernaryCtorBind stmt0
  if ctorT.tag == ctorF.tag then Nothing
  else case Array.index stmts (ix + 1) of
    Just (JsIf (JsBinary JsAnd guard1 guard2) body1 []) -> do
      tag1 <- matchGuardTag tmpId guard1
      let restStmts = Array.drop (ix + 2) stmts
      if countLocalRefsStmts tmpId restStmts > 0 then Nothing
      else do
        Tuple ifCond (Tuple ifCtor otherCtor) <-
          if tag1 == ctorT.tag then Just (Tuple cond (Tuple ctorT ctorF))
          else if tag1 == ctorF.tag then Just (Tuple (negateCond cond) (Tuple ctorF ctorT))
          else Nothing
        if
          not (Array.all isPureExpr otherCtor.fields)
            || not (onlyFieldReads tmpId [ JsExprStmt guard2 ] && onlyFieldReads tmpId body1)
            || hasExprCapture tmpId ifCtor.fields guard2
            || hasTopDeclCapture tmpId ifCtor.fields body1 then
          Nothing
        else do
          let
            rewritten =
              replaceFieldReads mutated used true tmpId ifCtor.fields [ JsIf guard2 body1 [] ]
          Just { nextIx: ix + 2, emitted: [ JsIf ifCond rewritten [] ] }
    _ -> Nothing

tryRewriteTwoIfs :: Set JsIdent -> Set JsIdent -> Array JsStmt -> Int -> Maybe RewriteStep
tryRewriteTwoIfs mutated used stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple tmpId (Tuple cond (Tuple rawT (Tuple rawF (Tuple ctorT ctorF)))) <-
    matchTernaryCtorBindWithRaw stmt0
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
      Tuple bodyT0 bodyF0 <-
        if tag1 == ctorT.tag && tag2 == ctorF.tag then Just (Tuple body1 body2)
        else if tag1 == ctorF.tag && tag2 == ctorT.tag then Just (Tuple body2 body1)
        else Nothing
      let
        bodyT = maybeExpandSelf mutated tmpId rawT bodyT0
        bodyF = maybeExpandSelf mutated tmpId rawF bodyF0
      if
        not (onlyFieldReads tmpId bodyT && onlyFieldReads tmpId bodyF)
          || hasTopDeclCapture tmpId ctorT.fields bodyT
          || hasTopDeclCapture tmpId ctorF.fields bodyF then Nothing
      else Just
        { nextIx: afterIdx
        , emitted:
            [ JsIf cond (replaceFieldReads mutated used false tmpId ctorT.fields bodyT)
                (replaceFieldReads mutated used false tmpId ctorF.fields bodyF)
            ]
        }

maybeExpandSelf :: Set JsIdent -> JsIdent -> JsExpr -> Array JsStmt -> Array JsStmt
maybeExpandSelf mutated target raw body
  | isImmutablePureExpr mutated raw
  , Set.isEmpty (Set.intersection (allBoundInStmts body) (localRefsInExpr raw)) =
      expandSelfReturn target raw body
  | otherwise = body

expandSelfReturn :: JsIdent -> JsExpr -> Array JsStmt -> Array JsStmt
expandSelfReturn target repl = map go
  where
  go = case _ of
    JsReturn (Just (JsVar (Qualified Nothing id))) | id == target -> JsReturn (Just repl)
    JsIf c t f -> JsIf c (map go t) (map go f)
    other -> other

tryRewriteIfElse :: Set JsIdent -> Set JsIdent -> Array JsStmt -> Int -> Maybe RewriteStep
tryRewriteIfElse mutated used stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple tmpId (Tuple cond (Tuple rawT (Tuple rawF (Tuple ctorT ctorF)))) <-
    matchTernaryCtorBindWithRaw stmt0
  if ctorT.tag == ctorF.tag then Nothing
  else case Array.index stmts (ix + 1) of
    Just (JsIf guard body1 body2) | not (Array.null body2) -> do
      tag1 <- matchGuardTag tmpId guard
      let restStmts = Array.drop (ix + 2) stmts
      if countLocalRefsStmts tmpId restStmts > 0 then Nothing
      else do
        Tuple bodyT0 bodyF0 <-
          if tag1 == ctorT.tag then Just (Tuple body1 body2)
          else if tag1 == ctorF.tag then Just (Tuple body2 body1)
          else Nothing
        let
          bodyT = maybeExpandSelf mutated tmpId rawT bodyT0
          bodyF = maybeExpandSelf mutated tmpId rawF bodyF0
        if
          not (onlyFieldReads tmpId bodyT && onlyFieldReads tmpId bodyF)
            || hasTopDeclCapture tmpId ctorT.fields bodyT
            || hasTopDeclCapture tmpId ctorF.fields bodyF then Nothing
        else Just
          { nextIx: ix + 2
          , emitted:
              [ JsIf cond (replaceFieldReads mutated used false tmpId ctorT.fields bodyT)
                  (replaceFieldReads mutated used false tmpId ctorF.fields bodyF)
              ]
          }
    _ -> Nothing

matchTernaryCtorBindWithRaw
  :: JsStmt
  -> Maybe (Tuple JsIdent (Tuple JsExpr (Tuple JsExpr (Tuple JsExpr (Tuple CtorApp CtorApp)))))
matchTernaryCtorBindWithRaw = case _ of
  JsConst bs | [ Tuple id (JsTernary cond t f) ] <- NonEmptyArray.toArray bs -> do
    ct <- extractCtorApp t
    cf <- extractCtorApp f
    Just (Tuple id (Tuple cond (Tuple t (Tuple f (Tuple ct cf)))))
  _ -> Nothing

tryRewriteSingleIf
  :: ConstTagMap -> Set JsIdent -> Set JsIdent -> Array JsStmt -> Int -> Maybe RewriteStep
tryRewriteSingleIf constTags mutated used stmts ix = do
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
          body1' = replaceFieldReads mutated used false tmpId ifCtor.fields body1
          rest' = replaceFieldReads mutated used hoistAllFall tmpId fallCtor.fields restStmts
        Just
          { nextIx: Array.length stmts
          , emitted: [ JsIf ifCond body1' [] ] <> rewriteBlock constTags mutated used rest'
          }

matchTernaryCtorBind :: JsStmt -> Maybe (Tuple JsIdent (Tuple JsExpr (Tuple CtorApp CtorApp)))
matchTernaryCtorBind = case _ of
  JsConst bs | [ Tuple id (JsTernary cond t f) ] <- NonEmptyArray.toArray bs -> do
    ct <- extractCtorApp t
    cf <- extractCtorApp f
    Just (Tuple id (Tuple cond (Tuple ct cf)))
  _ -> Nothing
