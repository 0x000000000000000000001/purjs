-- | Shape extraction and soundness guards for `Purjs.JsPass.TcoRecordOpt`.
-- | Ensures TCO/loop scalarization only reconstructs bare loop-exit values
-- | when the entry expression is proven to have the same closed shape
-- | (always true for PureScript records or matching literal initializers,
-- | never assumed for opaque ADT/sum-type parameters that may hold another
-- | constructor such as `Nothing`, `Nil`, `Leaf`, or a different arity tag).
module Purjs.JsPass.TcoRecordOpt.Shape
  ( ShapeKind(..)
  , collectConsistentShape
  , emitOpaqueFieldReload
  , extractShapeFieldMap
  , extractShapeKind
  , hasBareReturnRef
  , initMatchesShape
  , isAdtShape
  , shapeKeys
  , verifySafeRecordUsage
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Foldable (all, any, foldl)
import Data.FunctorWithIndex (mapWithIndex)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), isJust, isNothing, maybe)
import Data.Set (Set)
import Data.Set as Set
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsObjElem(..)
  , JsStmt(..)
  , identToString
  )
import Purjs.JsAst.Names (isCtorHelperName)
import Purjs.JsPass.AstUtil (countLocalRefsStmts)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

data ShapeKind
  = ShapeObject (Array String)
  | ShapeProduct JsExpr Int

derive instance Eq ShapeKind

shapeKeys :: ShapeKind -> Array String
shapeKeys = case _ of
  ShapeObject ks -> ks
  ShapeProduct _ arity -> map (\i -> "_" <> show i) (Array.range 1 arity)

-- | True when `shape` could represent a constructor of a multi-constructor ADT
-- | (untagged nullary-singleton sums like `Maybe`/`List`/`Map` emit `_1.._k`,
-- | tagged sums emit `tag` + `_1.._k`, and `$Ctor(...)` helpers emit products
-- | or tagged sums). PureScript records with user-defined labels always have
-- | at least one key outside `{"tag", "_1", "_2", ...}`.
isAdtShape :: ShapeKind -> Boolean
isAdtShape = case _ of
  ShapeProduct _ _ -> true
  ShapeObject ks -> all isAdtFieldKey ks

isAdtFieldKey :: String -> Boolean
isAdtFieldKey key = key == "tag" || isPositionalFieldKey key

isPositionalFieldKey :: String -> Boolean
isPositionalFieldKey key =
  SCU.take 1 key == "_" &&
    let
      digits = SCU.drop 1 key
    in
      digits /= ""
        && SCU.take 1 digits /= "0"
        && all (\c -> c >= '0' && c <= '9') (SCU.toCharArray digits)

-- | True when `initExpr` is statically guaranteed to construct the exact same
-- | `shape` (so scalarizing and reconstructing on exit preserves the exact
-- | constructor/key set even for sum types).
initMatchesShape :: ShapeKind -> JsExpr -> Boolean
initMatchesShape shape = go
  where
  go = case _ of
    JsTernary _ t f -> go t && go f
    JsComment _ e -> go e
    e -> isJust (extractShapeFieldMap shape e)

-- | Collect all `JsAssign (JsVar accId) rhs` in `stmts`, requiring >= 1
-- | non-identity assignment and that every non-identity RHS has the exact same
-- | closed `ShapeObject` or untagged `ShapeProduct` shape (1..32 fields).
-- | Identity updates (`accId = accId` or `accId = aliasId`) are allowed.
collectConsistentShape :: JsIdent -> Set JsIdent -> Array JsStmt -> Maybe ShapeKind
collectConsistentShape accId targets stmts = do
  entries <- gather stmts
  let explicit = Array.catMaybes entries
  let hasOpaque = any isNothing entries
  case Array.uncons explicit of
    Nothing -> Nothing
    Just { head, tail } ->
      let
        ks = shapeKeys head
      in
        if Array.null ks || Array.length ks > 32 then Nothing
        else if hasOpaque && isAdtShape head then Nothing
        else if all (_ == head) tail then Just head
        else Nothing
  where
  gather :: Array JsStmt -> Maybe (Array (Maybe ShapeKind))
  gather = foldl
    ( \acc s -> do
        a <- acc
        b <- gatherStmt s
        Just (a <> b)
    )
    (Just [])

  gatherStmt = case _ of
    JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs) | id == accId ->
      collectRhsShapes targets rhs
    JsIf _ t f -> do
      a <- gather t
      b <- gather f
      Just (a <> b)
    JsWhile _ b -> gather b
    JsFor r -> gather r.body
    JsForIn r -> gather r.body
    JsLabeled _ b -> gather b
    _ -> Just []

collectRhsShapes :: Set JsIdent -> JsExpr -> Maybe (Array (Maybe ShapeKind))
collectRhsShapes targets = go
  where
  go = case _ of
    JsVar (Qualified Nothing src) | Set.member src targets -> Just []
    JsTernary _ t f -> do
      a <- go t
      b <- go f
      Just (a <> b)
    rhs@(JsObject _) -> map (\sh -> [ Just sh ]) (extractShapeKind rhs)
    rhs -> case extractShapeKind rhs of
      Just sh -> Just [ Just sh ]
      Nothing -> Just [ Nothing ]

extractShapeKind :: JsExpr -> Maybe ShapeKind
extractShapeKind = case _ of
  JsObject elems ->
    let
      props = Array.mapMaybe
        ( case _ of
            JsObjProp k _ -> Just k
            JsObjSpread _ -> Nothing
        )
        elems
    in
      if Array.length props == Array.length elems then
        let
          sorted = Array.sort props
        in
          if Array.length (Array.nub sorted) == Array.length sorted then Just (ShapeObject sorted)
          else Nothing
      else Nothing
  JsCall ctorFn@(JsVar (Qualified _ (JsGenIdent ctorName))) args
    | isCtorHelperName ctorName
    , not (Array.null args) ->
        let
          vals = Array.mapMaybe
            ( case _ of
                JsArrayVal e -> Just e
                JsArraySpread _ -> Nothing
            )
            args
        in
          if Array.length vals /= Array.length args then Nothing
          else case Array.head vals of
            Just (JsComment _ (JsInt _)) -> Nothing
            _ -> Just (ShapeProduct ctorFn (Array.length vals))
  _ -> Nothing

extractShapeFieldMap :: ShapeKind -> JsExpr -> Maybe (Map String JsExpr)
extractShapeFieldMap shape expr = case shape, expr of
  ShapeObject _, JsObject elems ->
    let
      pairs = Array.mapMaybe
        ( case _ of
            JsObjProp k e -> Just (Tuple k e)
            JsObjSpread _ -> Nothing
        )
        elems
    in
      if Array.length pairs == Array.length elems then Just (Map.fromFoldable pairs)
      else Nothing
  ShapeProduct expectedFn arity, JsCall ctorFn args
    | ctorFn == expectedFn && Array.length args == arity ->
        let
          vals = Array.mapMaybe
            ( case _ of
                JsArrayVal e -> Just e
                JsArraySpread _ -> Nothing
            )
            args
        in
          if Array.length vals == arity then
            Just (Map.fromFoldable (mapWithIndex (\i e -> Tuple ("_" <> show (i + 1)) e) vals))
          else Nothing
  _, _ -> Nothing

-- | True when any `return` statement inside `stmts` contains a bare reference
-- | to a member of `targets` (i.e. not a field projection `target.k`), which
-- | requires reconstructing `shape` upon loop exit.
hasBareReturnRef :: Set JsIdent -> Array JsStmt -> Boolean
hasBareReturnRef targets = any checkStmt
  where
  checkStmt = case _ of
    JsReturn mb -> maybe false checkExpr mb
    JsIf _ t f -> any checkStmt t || any checkStmt f
    JsWhile _ b -> any checkStmt b
    JsFor r -> any checkStmt r.body
    JsForIn r -> not (Set.member r.keyIdent targets) && any checkStmt r.body
    _ -> false

  checkExpr = case _ of
    JsProp (JsVar (Qualified Nothing id)) _ | Set.member id targets -> false
    JsVar (Qualified Nothing id) | Set.member id targets -> true
    JsRuntimeCall _ args -> any checkExpr args
    JsIntrinsic _ args -> any checkExpr args
    JsArray elems -> any checkArr elems
    JsObject elems -> any checkObj elems
    JsProp e _ -> checkExpr e
    JsIndex a b -> checkExpr a || checkExpr b
    JsCall fn args -> checkExpr fn || any checkArr args
    JsNew fn args -> checkExpr fn || any checkArr args
    JsArrow _ _ -> false
    JsUnary _ e -> checkExpr e
    JsBinary _ a b -> checkExpr a || checkExpr b
    JsTernary c t f -> checkExpr c || checkExpr t || checkExpr f
    JsAssign a b -> checkExpr a || checkExpr b
    JsSeq es -> any checkExpr es
    JsPure e -> checkExpr e
    JsComment _ e -> checkExpr e
    _ -> false

  checkArr = case _ of
    JsArrayVal e -> checkExpr e
    JsArraySpread e -> checkExpr e

  checkObj = case _ of
    JsObjProp _ e -> checkExpr e
    JsObjSpread e -> checkExpr e

-- | Verify safe usage of `targets` in a scalarized TCO loop.
-- | When `allowColdBare` is true (closed non-ADT records), bare `target` reads
-- | are also permitted inside `if` branch bodies (not at unconditional loop top
-- | level, not inside closures, not mutated, and not compared with `===`/`!==`),
-- | reconstructing the record only along cold paths.
verifySafeRecordUsage
  :: Boolean -> JsIdent -> Set JsIdent -> Set String -> Array JsStmt -> Boolean
verifySafeRecordUsage allowColdBare accId targets keySet = all (checkStmt false)
  where
  checkE = checkRecordExpr allowColdBare targets keySet

  checkStmt inBr = case _ of
    JsConst bs -> all (\(Tuple _ e) -> checkE inBr e) bs
    JsLet bs -> all (\(Tuple _ mb) -> maybe true (checkE inBr) mb) bs
    JsExprStmt (JsAssign (JsVar (Qualified Nothing id)) rhs) | id == accId ->
      checkAssignRhs inBr rhs
    JsExprStmt e -> checkE inBr e
    JsReturn Nothing -> true
    JsReturn (Just e) -> checkE true e
    JsIf c t f -> checkE inBr c && all (checkStmt true) t && all (checkStmt true) f
    JsWhile c b -> checkE inBr c && all (checkStmt inBr) b
    JsFor r ->
      checkE inBr r.initExpr && maybe true (\(Tuple _ e) -> checkE inBr e) r.endIdent
        && checkE inBr r.cond
        && checkE inBr r.step
        && all (checkStmt inBr) r.body
    JsForIn r ->
      checkE inBr r.objExpr && (Set.member r.keyIdent targets || all (checkStmt inBr) r.body)
    JsLabeled _ b -> all (checkStmt inBr) b
    _ -> true

  checkAssignRhs inBr = case _ of
    JsVar (Qualified Nothing src) | Set.member src targets -> true
    JsTernary c t f -> checkE inBr c && checkAssignRhs true t && checkAssignRhs true f
    rhs -> checkE inBr rhs

checkRecordExpr :: Boolean -> Set JsIdent -> Set String -> Boolean -> JsExpr -> Boolean
checkRecordExpr allowColdBare targets keySet = go
  where
  go inBr = case _ of
    JsProp (JsVar (Qualified Nothing id)) prop | Set.member id targets -> Set.member prop keySet
    JsVar (Qualified Nothing id) | Set.member id targets -> allowColdBare && inBr
    JsArrow params body ->
      let
        live = Set.difference targets (Set.fromFoldable params)
      in
        Set.isEmpty live || all (\t -> countLocalRefsStmts t body == 0) (Array.fromFoldable live)
    JsAssign (JsProp (JsVar (Qualified Nothing id)) _) _ | Set.member id targets -> false
    JsAssign (JsVar (Qualified Nothing id)) _ | Set.member id targets -> false
    JsBinary op a b | (op == JsEq || op == JsNotEq) && (isBare a || isBare b) -> false
    JsRuntimeCall _ args -> all (go inBr) args
    JsIntrinsic _ args -> all (go inBr) args
    JsArray es -> all (go inBr <<< arrE) es
    JsObject es -> all (go inBr <<< objE) es
    JsProp e _ -> go inBr e
    JsIndex a b -> go inBr a && go inBr b
    JsCall fn args -> go inBr fn && all (go inBr <<< arrE) args
    JsNew fn args -> go inBr fn && all (go inBr <<< arrE) args
    JsUnary _ e -> go inBr e
    JsBinary _ a b -> go inBr a && go inBr b
    JsTernary c t f -> go inBr c && go true t && go true f
    JsAssign a b -> go inBr a && go inBr b
    JsSeq es -> all (go inBr) es
    JsPure e -> go inBr e
    JsComment _ e -> go inBr e
    _ -> true

  isBare = case _ of
    JsVar (Qualified Nothing id) -> Set.member id targets
    _ -> false

  arrE = case _ of
    JsArrayVal e -> e
    JsArraySpread e -> e

  objE = case _ of
    JsObjProp _ e -> e
    JsObjSpread e -> e

-- | Reload scalar field variables from a non-literal closed-record assignment.
emitOpaqueFieldReload
  :: JsIdent
  -> Int
  -> Array (Tuple String JsIdent)
  -> JsExpr
  -> { nextTmp :: Int, stmts :: Array JsStmt }
emitOpaqueFieldReload accId nextTmp fieldVarList rhs =
  let
    fvSet = Set.fromFoldable (map (\(Tuple _ fv) -> fv) fieldVarList)
  in
    case rhs of
      JsVar (Qualified Nothing v) | not (Set.member v fvSet) ->
        { nextTmp
        , stmts: map
            (\(Tuple k fv) -> JsExprStmt (JsAssign (JsVar (Qualified Nothing fv)) (JsProp rhs k)))
            fieldVarList
        }
      _ ->
        let
          tmpId = JsGenIdent (identToString accId <> "$r" <> show nextTmp)
          tmpVar = JsVar (Qualified Nothing tmpId)
        in
          { nextTmp: nextTmp + 1
          , stmts:
              Array.cons (JsConst (NEA.singleton (Tuple tmpId rhs)))
                ( map
                    ( \(Tuple k fv) -> JsExprStmt
                        (JsAssign (JsVar (Qualified Nothing fv)) (JsProp tmpVar k))
                    )
                    fieldVarList
                )
          }
