-- | Push-only `STArray String` (`[].push(...) + .join("")`) -> V8 ConsString
-- | rope optimization pass.
-- | 1. Purely local builders: `const out = []; out.push(s); ... out.join("")`
-- |    -> `let out = ""; out = out + s; ... out` (zero array allocation).
-- | 2. Helper-passed builders (e.g. recursive serializers / HTML renderers):
-- |    `const out = []; helper(..., out); return out.join("");`
-- |    -> `const out = { v: "" }; helper$sb(..., out); return out.v;` with
-- |    monomorphic private `$sb` helper clones spliced directly after originals.
module Purjs.JsPass.StringBuilderOpt
  ( run
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..), fst)
import Purjs.JsAst
  ( JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  )
import Purjs.JsPass.AstUtil (localRefsInStmts, mutatedVarsInStmts)
import Purjs.JsPass.Scope (allDeclaredInStmts)
import Purjs.JsPass.StringBuilderOpt.Analyze
  ( PushParamMap
  , analyzeLocalBuilder
  , collectTopArrows
  , computePushOnlyParams
  )
import Purjs.JsPass.StringBuilderOpt.Rewrite
  ( BuilderMode(..)
  , CloneState
  , emptyCloneState
  , materializeClones
  , rewriteStmtsWithMap
  )

run :: Array JsStmt -> Array JsStmt
run stmts =
  let
    topArrows = collectTopArrows stmts
    pushHelpers = computePushOnlyParams topArrows
    initNames = Set.union (allDeclaredInStmts stmts) (localRefsInStmts stmts)
    res = foldl (rewriteTopStmt pushHelpers)
      { stmts: [], cloneSt: emptyCloneState initNames }
      stmts
    clonesByOrig = materializeClones topArrows pushHelpers res.cloneSt
  in
    spliceClones clonesByOrig res.stmts

spliceClones :: Map JsIdent (Array JsStmt) -> Array JsStmt -> Array JsStmt
spliceClones clonesByOrig stmts
  | Map.isEmpty clonesByOrig = stmts
  | otherwise = Array.concatMap attach stmts
      where
      attach stmt = case stmt of
        JsConst bs ->
          let
            extra = Array.concatMap
              ( \id -> case Map.lookup id clonesByOrig of
                  Just cs -> cs
                  Nothing -> []
              )
              (map fst (NonEmptyArray.toArray bs))
          in
            Array.cons stmt extra
        _ -> [ stmt ]

rewriteTopStmt
  :: PushParamMap
  -> { stmts :: Array JsStmt, cloneSt :: CloneState }
  -> JsStmt
  -> { stmts :: Array JsStmt, cloneSt :: CloneState }
rewriteTopStmt pushHelpers acc stmt = case stmt of
  JsConst bs ->
    let
      step st (Tuple id e) = case e of
        JsArrow params body ->
          let
            mutated = mutatedVarsInStmts body
            r = rewriteBlock pushHelpers mutated st.cloneSt body
          in
            { binds: Array.snoc st.binds (Tuple id (JsArrow params r.stmts))
            , cloneSt: r.cloneSt
            }
        _ -> { binds: Array.snoc st.binds (Tuple id e), cloneSt: st.cloneSt }
      out = foldl step { binds: [], cloneSt: acc.cloneSt } (NonEmptyArray.toArray bs)
    in
      case NonEmptyArray.fromArray out.binds of
        Just ne -> { stmts: Array.snoc acc.stmts (JsConst ne), cloneSt: out.cloneSt }
        Nothing -> acc
  _ -> acc { stmts = Array.snoc acc.stmts stmt }

rewriteBlock
  :: PushParamMap
  -> Set JsIdent
  -> CloneState
  -> Array JsStmt
  -> { stmts :: Array JsStmt, cloneSt :: CloneState }
rewriteBlock pushHelpers mutated cloneSt0 stmts =
  let
    scanned = scanBlockBuilders pushHelpers mutated stmts
    rew =
      if Map.isEmpty scanned.builders then { stmts: scanned.stmts, cloneSt: cloneSt0 }
      else rewriteStmtsWithMap pushHelpers scanned.builders cloneSt0 scanned.stmts
  in
    descendNested pushHelpers mutated rew.cloneSt rew.stmts

scanBlockBuilders
  :: PushParamMap
  -> Set JsIdent
  -> Array JsStmt
  -> { stmts :: Array JsStmt, builders :: Map JsIdent BuilderMode }
scanBlockBuilders pushHelpers mutated stmts = go 0 [] Map.empty
  where
  len = Array.length stmts

  go ix acc bmap
    | ix >= len = { stmts: acc, builders: bmap }
    | otherwise = case Array.index stmts ix of
        Nothing -> { stmts: acc, builders: bmap }
        Just stmt ->
          let
            tail = Array.drop (ix + 1) stmts
          in
            case matchEmptyArrayConst stmt of
              Just outId | not (Set.member outId mutated) ->
                let
                  summary = analyzeLocalBuilder true pushHelpers outId tail
                in
                  if summary.ok && summary.usesJoin && (summary.usesPush || summary.usesHelper) then
                    let
                      mode = if summary.usesHelper then ModeBoxed else ModeScalar
                      allocStmt = case mode of
                        ModeScalar -> JsLet
                          (NonEmptyArray.singleton (Tuple outId (Just (JsString ""))))
                        ModeBoxed ->
                          JsConst
                            ( NonEmptyArray.singleton
                                (Tuple outId (JsObject [ JsObjProp "v" (JsString "") ]))
                            )
                    in
                      go (ix + 1) (Array.snoc acc allocStmt) (Map.insert outId mode bmap)
                  else go (ix + 1) (Array.snoc acc stmt) bmap
              _ -> go (ix + 1) (Array.snoc acc stmt) bmap

matchEmptyArrayConst :: JsStmt -> Maybe JsIdent
matchEmptyArrayConst = case _ of
  JsConst bs | [ Tuple id (JsArray []) ] <- NonEmptyArray.toArray bs -> Just id
  _ -> Nothing

descendNested
  :: PushParamMap
  -> Set JsIdent
  -> CloneState
  -> Array JsStmt
  -> { stmts :: Array JsStmt, cloneSt :: CloneState }
descendNested pushHelpers mutated cst0 = foldl step { stmts: [], cloneSt: cst0 }
  where
  sub = rewriteBlock pushHelpers mutated

  step acc stmt = case stmt of
    JsIf c t f ->
      let
        rt = sub acc.cloneSt t
        rf = sub rt.cloneSt f
      in
        { stmts: Array.snoc acc.stmts (JsIf c rt.stmts rf.stmts), cloneSt: rf.cloneSt }
    JsWhile c b ->
      let
        rb = sub acc.cloneSt b
      in
        { stmts: Array.snoc acc.stmts (JsWhile c rb.stmts), cloneSt: rb.cloneSt }
    JsFor r ->
      let
        rb = sub acc.cloneSt r.body
      in
        { stmts: Array.snoc acc.stmts (JsFor r { body = rb.stmts }), cloneSt: rb.cloneSt }
    JsForIn r ->
      let
        rb = sub acc.cloneSt r.body
      in
        { stmts: Array.snoc acc.stmts (JsForIn r { body = rb.stmts }), cloneSt: rb.cloneSt }
    JsLabeled l b ->
      let
        rb = sub acc.cloneSt b
      in
        { stmts: Array.snoc acc.stmts (JsLabeled l rb.stmts), cloneSt: rb.cloneSt }
    other -> acc { stmts = Array.snoc acc.stmts other }
