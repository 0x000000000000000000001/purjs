-- | Inter-procedural `Either` return unboxing (`$r` companion + `$runtime.$Left`).
-- | For module-level functions whose every return path yields an `Either` value,
-- | emits an unboxed companion `fn$r` that returns `Right` payloads directly
-- | without allocation and wraps only rare `Left` values in `new $runtime.$Left(err)`.
-- | Public/boxed functions preserve the exact `{ tag: 0/1, _1 }` ABI at module
-- | and FFI boundaries.
module Purjs.JsPass.EitherUnbox
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst (JsExpr(..), JsIdent, JsStmt(..))
import Purjs.JsPass.AstUtil (declaredInStmts, localRefsInStmts)
import Purjs.JsPass.EitherUnbox.Analyze
  ( TopFn
  , collectCurriedWrappers
  , collectTopFns
  , findEligibleFixedPoint
  )
import Purjs.JsPass.EitherUnbox.Rewrite (rewriteBoxedCallSites, rewriteStmts)
import Purjs.JsPass.EitherUnbox.Targets (collectInternalEitherCallTargets)
import Purjs.JsPass.EitherUnbox.Uses (CurriedInfo, FnInfo, makeBoxedWrapper)
import Purjs.JsPass.Scope (allBoundInStmts)

run :: Array JsStmt -> Array JsStmt
run stmts =
  let
    topFns = collectTopFns stmts
  in
    if Array.null topFns then stmts
    else
      let
        allNames = Set.unions
          [ declaredInStmts stmts, allBoundInStmts stmts, localRefsInStmts stmts ]
        curried = collectCurriedWrappers stmts
        eligible0 = findEligibleFixedPoint allNames topFns
        usedSet = collectInternalEitherCallTargets eligible0 curried stmts
        eligible = Map.filterKeys (\k -> Set.member k usedSet) eligible0
      in
        if Map.isEmpty eligible then stmts
        else emitWithUnboxed eligible curried topFns stmts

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
            cbIds = Set.fromFoldable $
              Array.mapMaybe (\idx -> Array.index params idx) (Set.toUnfoldable info.cbParams)
            unboxedBody = rewriteStmts eligible curried cbIds tf.retAccums body
            unboxedStmt = JsConst
              (NonEmptyArray.singleton (Tuple info.unboxedId (JsArrow params unboxedBody)))
            boxedStmt =
              if Set.isEmpty info.cbParams then
                JsConst
                  (NonEmptyArray.singleton (Tuple fnId (makeBoxedWrapper info.unboxedId params)))
              else
                JsConst
                  ( NonEmptyArray.singleton
                      (Tuple fnId (JsArrow params (rewriteBoxedCallSites eligible curried body)))
                  )
          in
            [ unboxedStmt, boxedStmt ]
      | [ Tuple fnId (JsArrow params body) ] <- NonEmptyArray.toArray bs ->
          [ JsConst
              ( NonEmptyArray.singleton
                  (Tuple fnId (JsArrow params (rewriteBoxedCallSites eligible curried body)))
              )
          ]
    other -> [ other ]
