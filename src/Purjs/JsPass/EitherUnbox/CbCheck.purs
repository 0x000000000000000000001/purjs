-- | Soundness verification for unboxed `Either`-returning callback parameters.
-- | Ensures every free occurrence of a candidate unboxed callback parameter
-- | appears exclusively in a syntactic position that `EitherUnbox.Rewrite` is
-- | guaranteed to rewrite into an unboxed call or forwarding site.
module Purjs.JsPass.EitherUnbox.CbCheck
  ( cbParamConsistent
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
import Data.Tuple (Tuple(..), fst, snd)
import Purjs.JsAst (JsArrayElem(..), JsExpr(..), JsIdent, JsStmt(..))
import Purjs.JsPass.AstUtil (countLocalRefsStmts, declaredInStmts, localRefsInStmts)
import Purjs.JsPass.EitherUnbox.ReturnCheck (bodyAlwaysReturnsEither)
import Purjs.JsPass.EitherUnbox.Uses
  ( CurriedInfo
  , FnInfo
  , collectRetAccumVars
  , isRewritableDispatch
  , matchDirectOrCurriedCall
  , matchEitherCtor
  , peelCurriedApp
  , peelCurriedCall
  )
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

type CbCtx =
  { eligible :: Map JsIdent FnInfo
  , curried :: Map JsIdent CurriedInfo
  , cbArities :: Map JsIdent Int
  , retAccums :: Set JsIdent
  , param :: JsIdent
  , arity :: Int
  , inDirect :: Boolean
  }

arity1Cbs :: Map JsIdent Int -> Set JsIdent
arity1Cbs = Map.keys <<< Map.filter (_ == 1)

noRefExpr :: JsIdent -> JsExpr -> Boolean
noRefExpr p e = countLocalRefsStmts p [ JsExprStmt e ] == 0

noRefStmt :: JsIdent -> JsStmt -> Boolean
noRefStmt p s = countLocalRefsStmts p [ s ] == 0

dropDeclared :: Array JsStmt -> CbCtx -> CbCtx
dropDeclared stmts ctx =
  let
    decls = declaredInStmts stmts
  in
    ctx
      { cbArities = Map.filterKeys (\id -> not (Set.member id decls)) ctx.cbArities
      , retAccums = Set.difference ctx.retAccums decls
      }

cbParamConsistent
  :: forall r
   . Map JsIdent FnInfo
  -> Map JsIdent CurriedInfo
  -> { params :: Array JsIdent, body :: Array JsStmt, retAccums :: Set JsIdent | r }
  -> Map Int Int
  -> Int
  -> Int
  -> Boolean
cbParamConsistent eligible curried tf curCbParams idx k = case Array.index tf.params idx of
  Nothing -> false
  Just p ->
    let
      cbArities = Map.fromFoldable $
        Array.mapMaybe
          (\(Tuple i ar) -> map (\id -> Tuple id ar) (Array.index tf.params i))
          (Map.toUnfoldable curCbParams)
      ctx =
        { eligible
        , curried
        , cbArities
        , retAccums: tf.retAccums
        , param: p
        , arity: k
        , inDirect: true
        }
    in
      checkCbBlock ctx tf.body

checkChildBlock :: CbCtx -> Array JsStmt -> Boolean
checkChildBlock ctx stmts =
  if Set.member ctx.param (declaredInStmts stmts) then true
  else checkCbBlock (dropDeclared stmts ctx) stmts

checkCbBlock :: CbCtx -> Array JsStmt -> Boolean
checkCbBlock ctx stmts = go 0
  where
  len = Array.length stmts

  go ix
    | ix >= len = true
    | ctx.inDirect
    , ix + 2 == len
    , Just (JsConst bs) <- Array.index stmts ix
    , [ Tuple id rhs ] <- NonEmptyArray.toArray bs
    , Just (JsReturn (Just (JsVar (Qualified Nothing retId)))) <- Array.index stmts (ix + 1)
    , id == retId
    , not (Set.member id (localRefsInStmts [ JsExprStmt rhs ])) =
        checkCbUnboxRetExpr ctx rhs
    | otherwise = case Array.index stmts ix of
        Nothing -> true
        Just stmt -> checkStmtAt ctx stmts ix stmt && go (ix + 1)

checkStmtAt :: CbCtx -> Array JsStmt -> Int -> JsStmt -> Boolean
checkStmtAt ctx stmts ix stmt = case stmt of
  JsConst bs
    | [ Tuple xId (JsCall (JsArrow [] innerBody) []) ] <- NonEmptyArray.toArray bs ->
        let
          innerDecls = declaredInStmts innerBody
          innerCbs = Map.filterKeys (\id -> not (Set.member id innerDecls)) ctx.cbArities
          innerAccums = collectRetAccumVars innerBody
          innerDirect = isRewritableDispatch ctx.inDirect xId stmts ix
            && bodyAlwaysReturnsEither ctx.eligible ctx.curried (arity1Cbs ctx.cbArities)
              innerAccums
              innerBody
          innerCtx = ctx
            { cbArities = innerCbs
            , inDirect = innerDirect
            , retAccums = if innerDirect then innerAccums else Set.empty
            }
        in
          Set.member ctx.param innerDecls || checkCbBlock innerCtx innerBody
    | [ Tuple xId rhs@(JsCall fn args) ] <- NonEmptyArray.toArray bs ->
        checkConstCallBind ctx stmts ix xId fn args rhs
    | otherwise -> noRefStmt ctx.param stmt
  JsReturn (Just e) ->
    if ctx.inDirect then checkCbUnboxRetExpr ctx e
    else noRefExpr ctx.param e
  JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs)
    | ctx.inDirect && Set.member id ctx.retAccums ->
        checkCbUnboxRetExpr ctx rhs
  JsIf c t f ->
    noRefExpr ctx.param c && checkChildBlock ctx t && checkChildBlock ctx f
  JsWhile c b ->
    noRefExpr ctx.param c && checkChildBlock ctx b
  JsFor r -> checkFor ctx r
  JsForIn r ->
    noRefExpr ctx.param r.objExpr
      &&
        ( r.keyIdent == ctx.param
            || checkChildBlock
              ( ctx
                  { cbArities = Map.delete r.keyIdent ctx.cbArities
                  , retAccums = Set.delete r.keyIdent ctx.retAccums
                  }
              )
              r.body
        )
  JsLabeled _ b -> checkChildBlock ctx b
  JsSwitch scrut cases def -> checkSwitch ctx scrut cases def
  other -> noRefStmt ctx.param other

checkFor
  :: CbCtx
  -> { initIdent :: JsIdent
     , initExpr :: JsExpr
     , endIdent :: Maybe (Tuple JsIdent JsExpr)
     , cond :: JsExpr
     , step :: JsExpr
     , body :: Array JsStmt
     }
  -> Boolean
checkFor ctx r =
  let
    shadowed = r.initIdent == ctx.param || map fst r.endIdent == Just ctx.param
    forDrop = Set.insert r.initIdent (maybe Set.empty (Set.singleton <<< fst) r.endIdent)
    bodyCtx = ctx
      { cbArities = Map.filterKeys (\id -> not (Set.member id forDrop)) ctx.cbArities
      , retAccums = Set.difference ctx.retAccums forDrop
      }
  in
    noRefExpr ctx.param r.initExpr
      && maybe true (noRefExpr ctx.param <<< snd) r.endIdent
      &&
        ( shadowed ||
            ( noRefExpr ctx.param r.cond && noRefExpr ctx.param r.step && checkChildBlock bodyCtx
                r.body
            )
        )

checkSwitch
  :: CbCtx -> JsExpr -> Array (Tuple JsExpr (Array JsStmt)) -> Array JsStmt -> Boolean
checkSwitch ctx scrut cases def =
  let
    switchDecls = Set.union (declaredInStmts def)
      (foldl (\s (Tuple _ b) -> Set.union s (declaredInStmts b)) Set.empty cases)
    sCtx = ctx
      { cbArities = Map.filterKeys (\id -> not (Set.member id switchDecls)) ctx.cbArities
      , retAccums = Set.difference ctx.retAccums switchDecls
      }
  in
    noRefExpr ctx.param scrut
      && Array.all (\(Tuple k _) -> noRefExpr ctx.param k) cases
      &&
        ( Set.member ctx.param switchDecls
            || (Array.all (\(Tuple _ b) -> checkCbBlock sCtx b) cases && checkCbBlock sCtx def)
        )

checkConstCallBind
  :: CbCtx -> Array JsStmt -> Int -> JsIdent -> JsExpr -> Array JsArrayElem -> JsExpr -> Boolean
checkConstCallBind ctx stmts ix xId fn args rhs = case fn of
  JsVar (Qualified Nothing fnId)
    | ctx.arity == 1 && fnId == ctx.param
    , [ JsArrayVal arg ] <- args ->
        isRewritableDispatch ctx.inDirect xId stmts ix && noRefExpr ctx.param arg
  _ ->
    if isRewritableDispatch ctx.inDirect xId stmts ix && canRewriteCallWithCb ctx rhs then true
    else noRefExpr ctx.param rhs

checkCbUnboxRetExpr :: CbCtx -> JsExpr -> Boolean
checkCbUnboxRetExpr ctx expr = case matchEitherCtor expr of
  Just (Tuple _ val) -> noRefExpr ctx.param val
  Nothing -> case expr of
    JsTernary c t f ->
      noRefExpr ctx.param c && checkCbUnboxRetExpr ctx t && checkCbUnboxRetExpr ctx f
    JsCall (JsArrow [] body) [] ->
      checkChildBlock ctx body
    JsCall fn args -> case fn of
      JsVar (Qualified Nothing fnId)
        | ctx.arity == 1 && fnId == ctx.param
        , [ JsArrayVal arg ] <- args ->
            noRefExpr ctx.param arg
      _ ->
        if canRewriteCallWithCb ctx expr then true
        else noRefExpr ctx.param expr
    other -> noRefExpr ctx.param other

canRewriteCallWithCb :: CbCtx -> JsExpr -> Boolean
canRewriteCallWithCb ctx expr = case matchDirectOrCurriedCall ctx.eligible ctx.curried expr of
  Nothing -> false
  Just { info, args } ->
    Array.all identity $ Array.mapWithIndex
      ( \aIdx arg -> case Map.lookup aIdx info.cbParams of
          Just expAr -> canUnboxCbArg ctx expAr arg
          Nothing -> noRefExpr ctx.param arg
      )
      args

canUnboxCbArg :: CbCtx -> Int -> JsExpr -> Boolean
canUnboxCbArg ctx expAr arg = case arg of
  JsVar (Qualified Nothing id)
    | Map.lookup id ctx.cbArities == Just expAr -> true
    | not (Map.member id ctx.cbArities)
    , expAr == 1
    , Just info <- Map.lookup id ctx.eligible
    , info.arity == 1
    , Map.isEmpty info.cbParams -> true
    | otherwise -> false
  JsArrow [ p ] body
    | expAr == 1 ->
        let
          innerAccums = collectRetAccumVars body
          innerCbs = Map.delete p ctx.cbArities
          innerCtx = ctx { cbArities = innerCbs, retAccums = innerAccums, inDirect = true }
        in
          bodyAlwaysReturnsEither ctx.eligible ctx.curried (arity1Cbs innerCbs) innerAccums body
            && (p == ctx.param || checkCbBlock innerCtx body)
  _ -> case peelCurriedApp arg of
    Just app
      | Just pAr <- Map.lookup app.headId ctx.cbArities
      , pAr - Array.length app.args == expAr ->
          Array.all (noRefExpr ctx.param) app.args
    _ -> case peelCurriedCall ctx.curried arg of
      Just part
        | part.arity - Array.length part.args == expAr
        , Just ti <- Map.lookup part.targetId ctx.eligible ->
            Array.all identity $ Array.mapWithIndex
              ( \idx e -> case Map.lookup idx ti.cbParams of
                  Just subAr -> canUnboxCbArg ctx subAr e
                  Nothing -> noRefExpr ctx.param e
              )
              part.args
      _ -> false
