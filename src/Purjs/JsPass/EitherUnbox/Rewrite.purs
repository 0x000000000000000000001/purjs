-- | Unboxed statement/expression rewriter for `Purjs.JsPass.EitherUnbox`.
module Purjs.JsPass.EitherUnbox.Rewrite
  ( rewriteStmts
  , rewriteBoxedCallSites
  ) where

import Prelude

import Control.Alternative ((<|>))
import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl, foldr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust, maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.TraversableWithIndex (traverseWithIndex)
import Data.Tuple (Tuple(..), fst)
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsStmt(..)
  )
import Purjs.JsPass.AstUtil
  ( declaredInStmts
  , localRefsInStmts
  )
import Purjs.JsPass.EitherUnbox.Dispatch (tryMatchSingleLeftGuard, tryMatchTwoBranchDispatch)
import Purjs.JsPass.EitherUnbox.Flatten (trySinkCallIntoIife)
import Purjs.JsPass.EitherUnbox.ReturnCheck (bodyAlwaysReturnsEither)
import Purjs.JsPass.EitherUnbox.Uses
  ( CurriedInfo
  , EitherTag(..)
  , FnInfo
  , collectRetAccumVars
  , matchAnyTagCheck
  , matchDirectOrCurriedCall
  , matchEitherCtor
  , mkLeftExpr
  , peelCurriedApp
  , peelCurriedCall
  )
import Purjs.JsPass.Scope (pickFresh)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type RewriteCtx =
  { eligible :: Map JsIdent FnInfo
  , curried :: Map JsIdent CurriedInfo
  , cbParamArities :: Map JsIdent Int
  , retAccums :: Set JsIdent
  , scopeParams :: Set JsIdent
  , inUnboxedFn :: Boolean
  }

arity1Cbs :: Map JsIdent Int -> Set JsIdent
arity1Cbs = Map.keys <<< Map.filter (_ == 1)

rewriteStmts
  :: Map JsIdent FnInfo
  -> Map JsIdent CurriedInfo
  -> Map JsIdent Int
  -> Set JsIdent
  -> Set JsIdent
  -> Array JsStmt
  -> Array JsStmt
rewriteStmts eligible curried cbParamArities retAccums scopeParams =
  rwBlock { eligible, curried, cbParamArities, retAccums, scopeParams, inUnboxedFn: true } Map.empty

rewriteBoxedCallSites
  :: Map JsIdent FnInfo -> Map JsIdent CurriedInfo -> Set JsIdent -> Array JsStmt -> Array JsStmt
rewriteBoxedCallSites eligible curried scopeParams =
  rwBlock
    { eligible
    , curried
    , cbParamArities: Map.empty
    , retAccums: Set.empty
    , scopeParams
    , inUnboxedFn: false
    }
    Map.empty

dropCtxNames :: Set JsIdent -> RewriteCtx -> RewriteCtx
dropCtxNames names ctx = ctx
  { cbParamArities = Map.filterKeys (\id -> not (Set.member id names)) ctx.cbParamArities
  , retAccums = Set.difference ctx.retAccums names
  }

rwChildBlock :: RewriteCtx -> Map JsIdent EitherTag -> Array JsStmt -> Array JsStmt
rwChildBlock ctx knownTags stmts =
  let
    decls = declaredInStmts stmts
    c' = dropCtxNames decls (ctx { scopeParams = Set.empty })
    kt' = Map.filterKeys (\id -> not (Set.member id decls)) knownTags
  in
    rwBlock c' kt' stmts

rwBlock :: RewriteCtx -> Map JsIdent EitherTag -> Array JsStmt -> Array JsStmt
rwBlock ctx knownTags stmts = go 0 knownTags []
  where
  len = Array.length stmts

  go ix kt acc
    | ix >= len = acc
    | ctx.inUnboxedFn
    , ix + 2 == len
    , Just (JsConst bs) <- Array.index stmts ix
    , [ Tuple id rhs ] <- NonEmptyArray.toArray bs
    , Just (JsReturn (Just (JsVar (Qualified Nothing retId)))) <- Array.index stmts (ix + 1)
    , id == retId
    , not (Set.member id (localRefsInStmts [ JsExprStmt rhs ])) =
        Array.snoc acc (JsReturn (Just (unboxRetExpr ctx kt rhs)))
    | Just sunk <- trySinkCallIntoIife (\fn a -> isJust (rewriteEligibleCall ctx fn a)) stmts ix =
        acc <> rwBlock ctx kt sunk
    | otherwise = case tryRewriteUnboxedCall ctx kt stmts ix of
        Just { nextIx, emitted } -> go nextIx kt (acc <> emitted)
        Nothing -> case Array.index stmts ix of
          Nothing -> acc
          Just stmt -> go (ix + 1) kt (Array.snoc acc (rwSingleStmt ctx kt stmt))

rwSingleStmt :: RewriteCtx -> Map JsIdent EitherTag -> JsStmt -> JsStmt
rwSingleStmt ctx knownTags = case _ of
  JsConst bs
    | [ Tuple id (JsCall (JsArrow [] innerBody) []) ] <- NonEmptyArray.toArray bs ->
        let
          innerCtx = ctx { inUnboxedFn = false, retAccums = Set.empty, scopeParams = Set.empty }
        in
          JsConst
            ( NonEmptyArray.singleton
                (Tuple id (JsCall (JsArrow [] (rwChildBlock innerCtx Map.empty innerBody)) []))
            )
  JsReturn (Just e) | ctx.inUnboxedFn ->
    JsReturn (Just (unboxRetExpr ctx knownTags e))
  JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs)
    | ctx.inUnboxedFn && Set.member id ctx.retAccums ->
        JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) (unboxRetExpr ctx knownTags rhs))
  JsIf c t f ->
    let
      kt = case matchAnyTagCheck c of
        Just (Tuple v tag) -> Map.insert v tag knownTags
        Nothing -> knownTags
    in
      JsIf c (rwChildBlock ctx kt t) (rwChildBlock ctx knownTags f)
  JsWhile c b -> JsWhile c (rwChildBlock ctx knownTags b)
  JsFor r ->
    let
      forDrop = Set.insert r.initIdent (maybe Set.empty (Set.singleton <<< fst) r.endIdent)
      c' = dropCtxNames forDrop ctx
      kt' = Map.filterKeys (\id -> not (Set.member id forDrop)) knownTags
    in
      JsFor (r { body = rwChildBlock c' kt' r.body })
  JsForIn r ->
    let
      c' = dropCtxNames (Set.singleton r.keyIdent) ctx
      kt' = Map.delete r.keyIdent knownTags
    in
      JsForIn (r { body = rwChildBlock c' kt' r.body })
  JsLabeled l b -> JsLabeled l (rwChildBlock ctx knownTags b)
  JsSwitch scrut cases def ->
    let
      switchDecls = Set.union (declaredInStmts def)
        (foldl (\s (Tuple _ b) -> Set.union s (declaredInStmts b)) Set.empty cases)
      c' = dropCtxNames switchDecls ctx
      kt' = Map.filterKeys (\id -> not (Set.member id switchDecls)) knownTags
    in
      JsSwitch scrut (map (\(Tuple k b) -> Tuple k (rwChildBlock c' kt' b)) cases)
        (rwChildBlock c' kt' def)
  other -> other

unboxRetExpr :: RewriteCtx -> Map JsIdent EitherTag -> JsExpr -> JsExpr
unboxRetExpr ctx knownTags expr = case matchEitherCtor expr of
  Just (Tuple TagLeft err) -> mkLeftExpr err
  Just (Tuple TagRight val) -> val
  Nothing -> case expr of
    JsTernary c t f ->
      JsTernary c (unboxRetExpr ctx knownTags t) (unboxRetExpr ctx knownTags f)
    JsCall (JsArrow [] body) [] ->
      JsCall (JsArrow [] (rwChildBlock ctx knownTags body)) []
    JsCall fn args -> case rewriteEligibleCall ctx fn args of
      Just unboxedCall -> unboxedCall
      Nothing -> boxToUnboxed expr
    JsVar (Qualified Nothing id)
      | Set.member id ctx.retAccums -> expr
      | Just TagLeft <- Map.lookup id knownTags -> mkLeftExpr (JsProp expr "_1")
      | Just TagRight <- Map.lookup id knownTags -> JsProp expr "_1"
    other -> other
  where
  boxToUnboxed e =
    let
      id = JsGenIdent "$eb"
      v = JsVar (Qualified Nothing id)
    in
      JsCall
        ( JsArrow []
            [ JsConst (NonEmptyArray.singleton (Tuple id e))
            , JsReturn
                ( Just
                    ( JsTernary (JsBinary JsEq (JsProp v "tag") (JsInt 0))
                        (mkLeftExpr (JsProp v "_1"))
                        (JsProp v "_1")
                    )
                )
            ]
        )
        []

tryRewriteUnboxedCall
  :: RewriteCtx
  -> Map JsIdent EitherTag
  -> Array JsStmt
  -> Int
  -> Maybe { nextIx :: Int, emitted :: Array JsStmt }
tryRewriteUnboxedCall ctx knownTags stmts ix = do
  stmt0 <- Array.index stmts ix
  Tuple xId callExpr <- matchEligibleCallBind ctx stmt0
  let rest = Array.drop (ix + 1) stmts
  case rest of
    [ JsReturn (Just (JsVar (Qualified Nothing retId))) ]
      | ctx.inUnboxedFn && retId == xId ->
          Just { nextIx: Array.length stmts, emitted: [ JsReturn (Just callExpr) ] }
    _ ->
      let
        cb =
          { inUnboxedFn: ctx.inUnboxedFn
          , scopeParams: ctx.scopeParams
          , rwSame: rwBlock ctx
          , rwChild: rwChildBlock ctx
          }
      in
        tryMatchTwoBranchDispatch cb knownTags xId callExpr stmts ix
          <|> tryMatchSingleLeftGuard cb knownTags xId callExpr stmts ix

matchEligibleCallBind :: RewriteCtx -> JsStmt -> Maybe (Tuple JsIdent JsExpr)
matchEligibleCallBind ctx = case _ of
  JsConst bs
    | [ Tuple xId (JsCall (JsArrow [] innerBody) []) ] <- NonEmptyArray.toArray bs ->
        let
          innerAccums = collectRetAccumVars innerBody
        in
          if
            bodyAlwaysReturnsEither ctx.eligible ctx.curried (arity1Cbs ctx.cbParamArities)
              innerAccums
              innerBody then
            let
              innerCbs = Map.filterKeys (\id -> not (Set.member id (declaredInStmts innerBody)))
                ctx.cbParamArities
              innerUnboxed =
                rewriteStmts ctx.eligible ctx.curried innerCbs innerAccums Set.empty innerBody
            in
              Just (Tuple xId (JsCall (JsArrow [] innerUnboxed) []))
          else Nothing
    | [ Tuple xId (JsCall fn args) ] <- NonEmptyArray.toArray bs
    , Just unboxedCall <- rewriteEligibleCall ctx fn args ->
        Just (Tuple xId unboxedCall)
  _ -> Nothing

rewriteArgsWithCbs :: RewriteCtx -> Map Int Int -> Array JsExpr -> Maybe (Array JsArrayElem)
rewriteArgsWithCbs ctx cbParams = traverseWithIndex \idx a -> case Map.lookup idx cbParams of
  Just expAr -> JsArrayVal <$> unboxCbArgZeroAlloc ctx expAr a
  Nothing -> Just (JsArrayVal a)

rewriteEligibleCall :: RewriteCtx -> JsExpr -> Array JsArrayElem -> Maybe JsExpr
rewriteEligibleCall ctx fn args = case fn of
  JsVar (Qualified Nothing calleeId)
    | Map.lookup calleeId ctx.cbParamArities == Just 1
    , [ JsArrayVal _ ] <- args ->
        Just (JsCall fn args)
  _ -> do
    { info, args: plainArgs } <- matchDirectOrCurriedCall ctx.eligible ctx.curried (JsCall fn args)
    rwArgs <- rewriteArgsWithCbs ctx info.cbParams plainArgs
    Just (JsCall (JsVar (Qualified Nothing info.unboxedId)) rwArgs)

unboxCbArgZeroAlloc :: RewriteCtx -> Int -> JsExpr -> Maybe JsExpr
unboxCbArgZeroAlloc ctx expAr arg = case arg of
  JsVar (Qualified Nothing id)
    | Map.lookup id ctx.cbParamArities == Just expAr -> Just arg
    | not (Map.member id ctx.cbParamArities)
    , expAr == 1
    , Just info <- Map.lookup id ctx.eligible
    , info.arity == 1
    , Map.isEmpty info.cbParams ->
        Just (JsVar (Qualified Nothing info.unboxedId))
  JsArrow [ p ] body
    | expAr == 1 ->
        let
          retAccums = collectRetAccumVars body
          innerCbs = Map.delete p ctx.cbParamArities
        in
          if bodyAlwaysReturnsEither ctx.eligible ctx.curried (arity1Cbs innerCbs) retAccums body then
            Just
              ( JsArrow [ p ]
                  (rewriteStmts ctx.eligible ctx.curried innerCbs retAccums (Set.singleton p) body)
              )
          else Nothing
  _ -> case peelCurriedApp arg of
    Just app | Map.member app.headId ctx.cbParamArities ->
      case Map.lookup app.headId ctx.cbParamArities of
        Just pAr | pAr - Array.length app.args == expAr -> Just arg
        _ -> Nothing
    _ -> case peelCurriedCall ctx.curried arg of
      Just part
        | part.arity - Array.length part.args == expAr
        , Just info <- Map.lookup part.targetId ctx.eligible -> do
            rwPart <- rewriteArgsWithCbs ctx info.cbParams part.args
            let
              initUsed = localRefsInStmts (map JsExprStmt part.args)
              pIds =
                ( foldl
                    ( \st _ ->
                        let
                          p = pickFresh st.used "$ea"
                        in
                          { used: Set.insert p st.used, ps: Array.snoc st.ps p }
                    )
                    { used: initUsed, ps: [] }
                    (Array.range 1 expAr)
                ).ps
              call = JsCall (JsVar (Qualified Nothing info.unboxedId))
                (rwPart <> map (JsArrayVal <<< JsVar <<< Qualified Nothing) pIds)
            Just (foldr (\p inner -> JsArrow [ p ] [ JsReturn (Just inner) ]) call pIds)
      _ -> Nothing
