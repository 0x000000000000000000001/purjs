-- | Inter-procedural `Either` return unboxing (`$r` companion + `$runtime.$Left`).
-- | For module-level functions whose every return path yields an `Either` value,
-- | emits an unboxed companion `fn$r` that returns `Right` payloads directly
-- | without allocation and wraps only rare `Left` values in `new $runtime.$Left(err)`.
-- | Public/boxed functions preserve the exact `{ tag: 0/1, _1 }` ABI at module
-- | and FFI boundaries.
module Purjs.JsPass.EitherUnbox
  ( run
  , runOpt
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl, foldr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsObjElem(..)
  , JsStmt(..)
  )
import Purjs.JsPass.AstUtil (declaredInStmts, localRefsInStmts)
import Purjs.JsPass.EitherUnbox.Analyze
  ( TopFn
  , assignUnboxedNames
  , collectTopFns
  , findEligibleFixedPoint
  , moduleHasEitherCtor
  , pruneEligibleFixedPoint
  )
import Purjs.JsPass.EitherUnbox.Flatten (inlineCurriedPartialAliases)
import Purjs.JsPass.EitherUnbox.Rewrite (rewriteBoxedCallSites, rewriteStmts)
import Purjs.JsPass.EitherUnbox.Targets (collectInternalEitherCallTargets)
import Purjs.JsPass.EitherUnbox.Uses
  ( CurriedInfo
  , FnInfo
  , collectCurriedWrappers
  , mkIsLeft
  , mkLeftExpr
  )
import Purjs.JsPass.Scope (allBoundInStmts)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run stmts0 = fromMaybe stmts0 (runOpt stmts0)

runOpt :: Array JsStmt -> Maybe (Array JsStmt)
runOpt stmts0
  | not (moduleHasEitherCtor stmts0) = Nothing
  | otherwise =
      let
        curried = collectCurriedWrappers stmts0
        stmts = inlineCurriedPartialAliases curried stmts0
        topFns = collectTopFns stmts
      in
        if Array.null topFns then Nothing
        else
          let
            eligible0 = findEligibleFixedPoint curried topFns
            usedSet = collectInternalEitherCallTargets eligible0 curried stmts
            eligibleFiltered = Map.filterKeys (\k -> Set.member k usedSet) eligible0
            eligibleRaw = pruneEligibleFixedPoint curried topFns eligibleFiltered
          in
            if Map.isEmpty eligibleRaw then Nothing
            else
              let
                allNames = Set.unions
                  [ declaredInStmts stmts, allBoundInStmts stmts, localRefsInStmts stmts ]
                eligible = assignUnboxedNames allNames eligibleRaw
              in
                Just (emitWithUnboxed eligible curried topFns stmts)

emitWithUnboxed
  :: Map JsIdent FnInfo
  -> Map JsIdent CurriedInfo
  -> Array TopFn
  -> Array JsStmt
  -> Array JsStmt
emitWithUnboxed eligible curried topFns = Array.concatMap emitStmt
  where
  topMap = Map.fromFoldable (map (\tf -> Tuple tf.fnId tf) topFns)

  emitStmt stmt = case stmt of
    JsConst bs
      | [ Tuple fnId (JsArrow params body) ] <- NonEmptyArray.toArray bs
      , Just info <- Map.lookup fnId eligible
      , Just tf <- Map.lookup fnId topMap ->
          let
            cbArities = Map.fromFoldable $
              Array.mapMaybe
                (\(Tuple idx ar) -> map (\p -> Tuple p ar) (Array.index params idx))
                (Map.toUnfoldable info.cbParams)
            unboxedBody =
              rewriteStmts eligible curried cbArities tf.retAccums (Set.fromFoldable params) body
            unboxedStmt = JsConst
              (NonEmptyArray.singleton (Tuple info.unboxedId (JsArrow params unboxedBody)))
            boxedStmt = JsConst
              ( NonEmptyArray.singleton
                  (Tuple fnId (makeBoxedWrapper info.unboxedId params info.cbParams))
              )
          in
            [ unboxedStmt, boxedStmt ]
      | [ Tuple fnId (JsArrow params body) ] <- NonEmptyArray.toArray bs ->
          [ JsConst
              ( NonEmptyArray.singleton
                  ( Tuple fnId
                      ( JsArrow params
                          (rewriteBoxedCallSites eligible curried (Set.fromFoldable params) body)
                      )
                  )
              )
          ]
    other -> [ other ]

makeBoxedWrapper :: JsIdent -> Array JsIdent -> Map Int Int -> JsExpr
makeBoxedWrapper unboxedId params cbParams =
  let
    resId = JsGenIdent "$e"
    resVar = JsVar (Qualified Nothing resId)
    callArgs = Array.mapWithIndex
      ( \idx p -> JsArrayVal $ case Map.lookup idx cbParams of
          Nothing -> JsVar (Qualified Nothing p)
          Just k -> adaptBoxedCbToUnboxed p k
      )
      params
    callExpr = JsCall (JsVar (Qualified Nothing unboxedId)) callArgs
    boxedLeft = JsObject
      [ JsObjProp "tag" (JsComment "Left" (JsInt 0))
      , JsObjProp "_1" (JsProp resVar "v")
      ]
    boxedRight = JsObject
      [ JsObjProp "tag" (JsComment "Right" (JsInt 1))
      , JsObjProp "_1" resVar
      ]
  in
    JsArrow params
      [ JsConst (NonEmptyArray.singleton (Tuple resId callExpr))
      , JsReturn (Just (JsTernary (mkIsLeft resVar) boxedLeft boxedRight))
      ]

adaptBoxedCbToUnboxed :: JsIdent -> Int -> JsExpr
adaptBoxedCbToUnboxed p k =
  let
    argIds = map (\i -> JsGenIdent ("$cb" <> show i)) (Array.range 0 (k - 1))
    callChain = foldl
      (\fn aId -> JsCall fn [ JsArrayVal (JsVar (Qualified Nothing aId)) ])
      (JsVar (Qualified Nothing p))
      argIds
    rId = JsGenIdent "$r"
    rVar = JsVar (Qualified Nothing rId)
    body =
      [ JsConst (NonEmptyArray.singleton (Tuple rId callChain))
      , JsReturn
          ( Just
              ( JsTernary (JsBinary JsEq (JsProp rVar "tag") (JsInt 0))
                  (mkLeftExpr (JsProp rVar "_1"))
                  (JsProp rVar "_1")
              )
          )
      ]
  in
    case Array.unsnoc argIds of
      Nothing -> JsVar (Qualified Nothing p)
      Just { init, last } ->
        foldr (\a inner -> JsArrow [ a ] [ JsReturn (Just inner) ]) (JsArrow [ last ] body) init
