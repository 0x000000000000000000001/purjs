-- | Non-escaping fixed-size `Int` `STArray` -> native `Int32Array` pass.
-- | Lowers local `Data.Array.replicateImpl(len, JsInt init)` buffers that never
-- | escape as JS Arrays (except via `.slice(...)` or a final-use ternary
-- | `cond ? arr : arr.slice(...)`, both lowered to `$runtime.i32SliceToArray`)
-- | to `new Int32Array(...)` (with `.fill(init)` only when `init /= 0`), and
-- | clones monomorphic `$i32` private helpers right after their originals so V8
-- | keeps every KeyedLoadIC/KeyedStoreIC monomorphic with zero TDZ risk.
module Purjs.JsPass.IntArrayOpt
  ( run
  , runWithExt
  , exportSafeParams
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
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsStmt(..)
  )
import Purjs.JsPass.AstUtil
  ( countLocalRefsStmts
  , isSimpleAtom
  , localRefsInStmts
  , mutatedVarsInStmts
  )
import Purjs.JsPass.IntArrayOpt.Analyze
  ( ExtSafeMap
  , SafeParamMap
  , collectNonIntLocals
  , collectTopArrows
  , computeSafeHelperParams
  , isLocalIntArraySafe
  , matchReplicateInt
  )
import Purjs.JsPass.IntArrayOpt.Rewrite
  ( CloneState
  , emptyCloneState
  , materializeClones
  , rewriteStmtsWithSet
  )
import Purjs.JsPass.Scope (allDeclaredInStmts, pickFresh)
import PureScript.Backend.Optimizer.CoreFn (Qualified(..))

run :: Array JsStmt -> Array JsStmt
run = runWithExt Map.empty

runWithExt :: ExtSafeMap -> Array JsStmt -> Array JsStmt
runWithExt extSafe stmts =
  let
    topArrows = collectTopArrows stmts
    safeHelpers = computeSafeHelperParams extSafe topArrows
    initNames = Set.union (allDeclaredInStmts stmts) (localRefsInStmts stmts)
    res = foldl (rewriteTopStmt extSafe safeHelpers)
      { stmts: [], cloneSt: emptyCloneState initNames }
      stmts
    rewrittenArrows = collectTopArrows res.stmts
    clonesByOrig = materializeClones rewrittenArrows safeHelpers res.cloneSt
  in
    spliceClones clonesByOrig res.stmts

-- | Compute index-only Int32-safe parameter indices for all top-level arrows in
-- | a finalized module so downstream modules can pass `Int32Array` buffers.
exportSafeParams :: ExtSafeMap -> Array JsStmt -> SafeParamMap
exportSafeParams extSafe = computeSafeHelperParams extSafe <<< collectTopArrows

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
  :: ExtSafeMap
  -> SafeParamMap
  -> { stmts :: Array JsStmt, cloneSt :: CloneState }
  -> JsStmt
  -> { stmts :: Array JsStmt, cloneSt :: CloneState }
rewriteTopStmt extSafe safeHelpers acc stmt = case stmt of
  JsConst bs ->
    let
      step st (Tuple id e) = case e of
        JsArrow params body ->
          let
            mutated = mutatedVarsInStmts body
            nonInts = collectNonIntLocals body
            r = rewriteBlock extSafe safeHelpers mutated nonInts st.cloneSt body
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

-- | Discover all safe `Int32Array` candidates in a block in one pass (against
-- | `extSafe` and `safeHelpers`), rewrite all their uses simultaneously so multi-
-- | buffer helper calls emit a single monomorphic clone, then descend into nested
-- | control-flow blocks.
rewriteBlock
  :: ExtSafeMap
  -> SafeParamMap
  -> Set JsIdent
  -> Set JsIdent
  -> CloneState
  -> Array JsStmt
  -> { stmts :: Array JsStmt, cloneSt :: CloneState }
rewriteBlock extSafe safeHelpers mutated nonInts cloneSt0 stmts =
  let
    scanned = scanBlockAllocs extSafe safeHelpers mutated nonInts cloneSt0 stmts
    rew =
      if Set.isEmpty scanned.i32Ids then { stmts: scanned.stmts, cloneSt: scanned.cloneSt }
      else rewriteStmtsWithSet safeHelpers scanned.i32Ids scanned.cloneSt scanned.stmts
  in
    descendNested extSafe safeHelpers mutated nonInts rew.cloneSt rew.stmts

scanBlockAllocs
  :: ExtSafeMap
  -> SafeParamMap
  -> Set JsIdent
  -> Set JsIdent
  -> CloneState
  -> Array JsStmt
  -> { stmts :: Array JsStmt, i32Ids :: Set JsIdent, cloneSt :: CloneState }
scanBlockAllocs extSafe safeHelpers mutated nonInts cloneSt0 stmts = go 0 [] Set.empty cloneSt0
  where
  len = Array.length stmts
  baseUsed = Set.union (allDeclaredInStmts stmts) (localRefsInStmts stmts)

  go ix acc ids cst
    | ix >= len = { stmts: acc, i32Ids: ids, cloneSt: cst }
    | otherwise = case Array.index stmts ix of
        Nothing -> { stmts: acc, i32Ids: ids, cloneSt: cst }
        Just stmt ->
          let
            tail = Array.drop (ix + 1) stmts
          in
            case matchCandidateBind stmt tail of
              Just cand
                | not (Set.member cand.arrId mutated)
                , isLocalIntArraySafe true extSafe safeHelpers nonInts cand.arrId cand.rest ->
                    let
                      usedNames = Set.union cst.allNames baseUsed
                      alloc = emitInt32Alloc usedNames cand.arrId cand.lenExpr cand.initVal
                      cst1 = cst { allNames = Set.union cst.allNames alloc.newNames }
                      stepIx = if cand.skipNext then ix + 2 else ix + 1
                    in
                      go stepIx (acc <> alloc.stmts) (Set.insert cand.arrId ids) cst1
              _ -> go (ix + 1) (Array.snoc acc stmt) ids cst

descendNested
  :: ExtSafeMap
  -> SafeParamMap
  -> Set JsIdent
  -> Set JsIdent
  -> CloneState
  -> Array JsStmt
  -> { stmts :: Array JsStmt, cloneSt :: CloneState }
descendNested extSafe safeHelpers mutated nonInts cst0 = foldl step { stmts: [], cloneSt: cst0 }
  where
  sub = rewriteBlock extSafe safeHelpers mutated nonInts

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

type CandBind =
  { arrId :: JsIdent
  , lenExpr :: JsExpr
  , initVal :: Int
  , rest :: Array JsStmt
  , skipNext :: Boolean
  }

-- | Match either:
-- | 1. `const $tmp = replicateImpl(len, k); const arr = $tmp;` (`unsafeThaw`) or
-- |    `const $tmp = replicateImpl(len, k); const arr = $tmp.slice();` (`thaw`)
-- |    when `$tmp` is unused after the alias/copy, or
-- | 2. `const arr = replicateImpl(len, k);` directly (only if not immediately
-- |    consumed solely by a single `.slice()`).
matchCandidateBind :: JsStmt -> Array JsStmt -> Maybe CandBind
matchCandidateBind stmt tail = case stmt of
  JsConst bs | [ Tuple id rhs ] <- NonEmptyArray.toArray bs -> do
    { lenExpr, initVal } <- matchReplicateInt rhs
    case Array.uncons tail of
      Just { head: JsConst bs2, tail: tail2 }
        | [ Tuple arrId rhs2 ] <- NonEmptyArray.toArray bs2
        , isAliasOrCopy id rhs2
        , countLocalRefsStmts id tail2 == 0 ->
            Just { arrId, lenExpr, initVal, rest: tail2, skipNext: true }
      _ ->
        Just { arrId: id, lenExpr, initVal, rest: tail, skipNext: false }
  _ -> Nothing
  where
  isAliasOrCopy id = case _ of
    JsVar (Qualified Nothing refId) -> refId == id
    JsCall (JsProp (JsVar (Qualified Nothing refId)) "slice") [] -> refId == id
    _ -> false

emitInt32Alloc
  :: Set JsIdent
  -> JsIdent
  -> JsExpr
  -> Int
  -> { stmts :: Array JsStmt, newNames :: Set JsIdent }
emitInt32Alloc used arrId lenExpr initVal = case lenExpr of
  JsInt k ->
    let
      n = if k > 0 then k else 0
    in
      { stmts: [ JsConst (NonEmptyArray.singleton (Tuple arrId (mkI32New (JsInt n) initVal))) ]
      , newNames: Set.empty
      }
  _ | isSimpleAtom lenExpr ->
    let
      clamped = JsTernary (JsBinary JsGt lenExpr (JsInt 0)) lenExpr (JsInt 0)
    in
      { stmts: [ JsConst (NonEmptyArray.singleton (Tuple arrId (mkI32New clamped initVal))) ]
      , newNames: Set.empty
      }
  _ ->
    let
      lenId = pickFresh used "$n"
      lenVar = JsVar (Qualified Nothing lenId)
      clamped = JsTernary (JsBinary JsGt lenVar (JsInt 0)) lenVar (JsInt 0)
    in
      { stmts:
          [ JsConst (NonEmptyArray.singleton (Tuple lenId lenExpr))
          , JsConst (NonEmptyArray.singleton (Tuple arrId (mkI32New clamped initVal)))
          ]
      , newNames: Set.singleton lenId
      }

mkI32New :: JsExpr -> Int -> JsExpr
mkI32New lenArg initVal =
  let
    ctor = JsNew (JsGlobal "Int32Array") [ JsArrayVal lenArg ]
  in
    if initVal == 0 then ctor
    else JsCall (JsProp ctor "fill") [ JsArrayVal (JsInt initVal) ]
