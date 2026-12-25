-- | Self-tail-call and local tail-continuation join-point analysis for
-- | `Purjs.CodeGen.DevDirect.SelfTco`.
module Purjs.CodeGen.DevDirect.SelfTcoCheck
  ( isSelfVar
  , isTailJoinBind
  , isSelfTailOnly
  , bodyContainsClosure
  , bindDefines
  , stripTypeApps
  , isSyntacticAbs
  , peelAbsParams
  , peelAppSpine
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (all, any, foldl)
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Mu.CoreFn.Types as Mu
import Purjs.CodeGen.DevDirect.Case (DevTcoCtx, binderDefines)

type TailCheckRes = { ok :: Boolean, hasCall :: Boolean }

isSelfVar :: DevTcoCtx -> Mu.Expr -> Boolean
isSelfVar ctx = case _ of
  Mu.Var _ (Mu.Qualified mbMod name) ->
    name == ctx.selfName &&
      if ctx.isTopLevel then mbMod == Just ctx.modParts
      else mbMod == Nothing
  _ -> false

isTailJoinBind
  :: DevTcoCtx
  -> Set String
  -> Mu.Bind
  -> Maybe { name :: String, param :: String, body :: Mu.Expr }
isTailJoinBind ctx joins = case _ of
  Mu.NonRec _ name rhs
    | name /= ctx.selfName
    , Mu.Abs _ param body <- stripTypeApps rhs
    , exprMentionsForbidden ctx joins body ->
        Just { name, param, body }
  _ -> Nothing

bodyContainsClosure :: DevTcoCtx -> Mu.Expr -> Boolean
bodyContainsClosure ctx = go Set.empty
  where
  go joins = case _ of
    Mu.TypeApp _ e _ -> go joins e
    Mu.Abs _ _ _ -> true
    Mu.App _ f a -> go joins f || go joins a
    Mu.Accessor _ _ e -> go joins e
    Mu.ObjectUpdate _ b _ us -> go joins b || any (\(Tuple _ e) -> go joins e) us
    Mu.Literal _ (Mu.ArrayLiteral xs) -> any (go joins) xs
    Mu.Literal _ (Mu.ObjectLiteral fs) -> any (\(Tuple _ e) -> go joins e) fs
    Mu.Case _ scs alts -> any (go joins) scs || any (altHas joins) alts
    Mu.Let _ bs b -> letHas joins bs b
    _ -> false
  altHas joins (Mu.CaseAlternative bs res) =
    let
      joins' = Set.filter (\j -> not (any (binderDefines j) bs)) joins
    in
      case res of
        Right b -> go joins' b
        Left gs -> any (\(Tuple g e) -> go joins' g || go joins' e) gs
  letHas joins0 bs body =
    let
      step acc b
        | acc.found = acc
        | Just jp <- isTailJoinBind ctx acc.joins b =
            let
              found = go (Set.delete jp.param acc.joins) jp.body
            in
              { found, joins: Set.insert jp.name acc.joins }
        | otherwise =
            let
              found = case b of
                Mu.NonRec _ _ e -> go acc.joins e
                Mu.Rec rbs -> any (\rb -> not (isSyntacticAbs rb.expr) || go acc.joins rb.expr) rbs
            in
              { found, joins: removeBindNames b acc.joins }
      res = foldl step { found: false, joins: joins0 } bs
    in
      res.found || go res.joins body

isSelfTailOnly :: DevTcoCtx -> Int -> Mu.Expr -> Boolean
isSelfTailOnly ctx arity body =
  let
    info = checkTail ctx arity Set.empty body
  in
    info.ok && info.hasCall

checkTail :: DevTcoCtx -> Int -> Set String -> Mu.Expr -> TailCheckRes
checkTail ctx arity joins e = case stripTypeApps e of
  Mu.Let _ binds inner -> checkLetTail ctx arity joins binds inner
  Mu.Case _ scs alts ->
    if any (exprMentionsForbidden ctx joins) scs then { ok: false, hasCall: false }
    else foldl (mergeAlt ctx arity joins) { ok: true, hasCall: false } alts
  app@(Mu.App _ _ _) -> checkAppTail ctx arity joins app
  other -> { ok: not (exprMentionsForbidden ctx joins other), hasCall: false }

checkLetTail
  :: DevTcoCtx -> Int -> Set String -> Array Mu.Bind -> Mu.Expr -> TailCheckRes
checkLetTail ctx arity joins binds inner =
  let
    step acc b
      | not acc.ok = acc
      | Just jp <- isTailJoinBind ctx acc.joins b =
          let
            r = checkTail ctx arity (Set.delete jp.param acc.joins) jp.body
          in
            if r.ok && (ctx.isTopLevel || jp.param /= ctx.selfName) then
              { ok: true, hasCall: acc.hasCall || r.hasCall, joins: Set.insert jp.name acc.joins }
            else { ok: false, hasCall: false, joins: acc.joins }
      | bindMentionsForbidden ctx acc.joins b = { ok: false, hasCall: false, joins: acc.joins }
      | otherwise = acc { joins = removeBindNames b acc.joins }
    res = foldl step { ok: true, hasCall: false, joins } binds
  in
    if not res.ok then { ok: false, hasCall: false }
    else if not ctx.isTopLevel && any (bindDefines ctx.selfName) binds then
      { ok: not (exprMentionsAnyLocal res.joins inner), hasCall: res.hasCall }
    else
      let
        innerRes = checkTail ctx arity res.joins inner
      in
        { ok: innerRes.ok, hasCall: res.hasCall || innerRes.hasCall }

checkAppTail :: DevTcoCtx -> Int -> Set String -> Mu.Expr -> TailCheckRes
checkAppTail ctx arity joins app =
  let
    Tuple hd args = peelAppSpine app
  in
    case stripTypeApps hd, args of
      Mu.Var _ (Mu.Qualified (Just [ "Data", "HeytingAlgebra" ]) fn), [ d, lhs, rhs ]
        | (fn == "conj" || fn == "disj") && isBoolHeyting d ->
            if exprMentionsForbidden ctx joins lhs then { ok: false, hasCall: false }
            else checkTail ctx arity joins rhs
      Mu.Var _ (Mu.Qualified Nothing jn), [ arg ] | Set.member jn joins ->
        { ok: not (exprMentionsForbidden ctx joins arg), hasCall: false }
      cleanHd, _
        | isSelfVar ctx cleanHd ->
            if Array.length args == arity && all (not <<< exprMentionsForbidden ctx joins) args then
              { ok: true, hasCall: true }
            else { ok: false, hasCall: false }
        | otherwise -> { ok: not (exprMentionsForbidden ctx joins app), hasCall: false }

mergeAlt :: DevTcoCtx -> Int -> Set String -> TailCheckRes -> Mu.CaseAlternative -> TailCheckRes
mergeAlt ctx arity joins acc (Mu.CaseAlternative bs res)
  | not acc.ok = acc
  | not ctx.isTopLevel && any (binderDefines ctx.selfName) bs =
      { ok: not (altMentionsAnyLocal joins bs res), hasCall: acc.hasCall }
  | otherwise =
      let
        joins' = Set.filter (\j -> not (any (binderDefines j) bs)) joins
      in
        case res of
          Right b ->
            let
              r = checkTail ctx arity joins' b
            in
              { ok: acc.ok && r.ok, hasCall: acc.hasCall || r.hasCall }
          Left gs -> foldl (mergeGuard ctx arity joins') acc gs

mergeGuard
  :: DevTcoCtx -> Int -> Set String -> TailCheckRes -> Tuple Mu.Expr Mu.Expr -> TailCheckRes
mergeGuard ctx arity joins acc (Tuple g b)
  | not acc.ok = acc
  | exprMentionsForbidden ctx joins g = { ok: false, hasCall: false }
  | otherwise =
      let
        r = checkTail ctx arity joins b
      in
        { ok: acc.ok && r.ok, hasCall: acc.hasCall || r.hasCall }

isBoolHeyting :: Mu.Expr -> Boolean
isBoolHeyting d = case stripTypeApps d of
  Mu.Var _ (Mu.Qualified (Just [ "Data", "HeytingAlgebra" ]) "heytingAlgebraBoolean") -> true
  _ -> false

exprMentionsForbidden :: DevTcoCtx -> Set String -> Mu.Expr -> Boolean
exprMentionsForbidden ctx joins e = exprMentionsSelf ctx e || exprMentionsAnyLocal joins e

bindMentionsForbidden :: DevTcoCtx -> Set String -> Mu.Bind -> Boolean
bindMentionsForbidden ctx joins = case _ of
  Mu.NonRec _ _ e -> exprMentionsForbidden ctx joins e
  Mu.Rec bs -> any (\b -> exprMentionsForbidden ctx joins b.expr) bs

exprMentionsSelf :: DevTcoCtx -> Mu.Expr -> Boolean
exprMentionsSelf ctx = go
  where
  go = case _ of
    Mu.TypeApp _ e _ -> go e
    v@(Mu.Var _ _) -> isSelfVar ctx v
    Mu.Literal _ (Mu.ArrayLiteral xs) -> any go xs
    Mu.Literal _ (Mu.ObjectLiteral fs) -> any (\(Tuple _ e) -> go e) fs
    Mu.Literal _ _ -> false
    Mu.Constructor _ _ _ _ -> false
    Mu.Accessor _ _ e -> go e
    Mu.ObjectUpdate _ b _ us -> go b || any (\(Tuple _ e) -> go e) us
    Mu.Abs _ p b -> not (not ctx.isTopLevel && p == ctx.selfName) && go b
    Mu.App _ f a -> go f || go a
    Mu.Case _ scs alts -> any go scs || any altMentions alts
    Mu.Let _ bs b -> any (bindMentionsSelf ctx) bs ||
      (not (any (bindDefines ctx.selfName) bs) && go b)
  altMentions (Mu.CaseAlternative bs res) =
    not (any (binderDefines ctx.selfName) bs) && case res of
      Right b -> go b
      Left gs -> any (\(Tuple g e) -> go g || go e) gs

bindMentionsSelf :: DevTcoCtx -> Mu.Bind -> Boolean
bindMentionsSelf ctx = case _ of
  Mu.NonRec _ _ e -> exprMentionsSelf ctx e
  Mu.Rec bs -> any (\b -> exprMentionsSelf ctx b.expr) bs

exprMentionsAnyLocal :: Set String -> Mu.Expr -> Boolean
exprMentionsAnyLocal names
  | Set.isEmpty names = \_ -> false
  | otherwise = go names
      where
      go ns = case _ of
        Mu.TypeApp _ e _ -> go ns e
        Mu.Var _ (Mu.Qualified Nothing n) -> Set.member n ns
        Mu.Var _ _ -> false
        Mu.Literal _ (Mu.ArrayLiteral xs) -> any (go ns) xs
        Mu.Literal _ (Mu.ObjectLiteral fs) -> any (\(Tuple _ e) -> go ns e) fs
        Mu.Literal _ _ -> false
        Mu.Constructor _ _ _ _ -> false
        Mu.Accessor _ _ e -> go ns e
        Mu.ObjectUpdate _ b _ us -> go ns b || any (\(Tuple _ e) -> go ns e) us
        Mu.Abs _ p b -> go (Set.delete p ns) b
        Mu.App _ f a -> go ns f || go ns a
        Mu.Case _ scs alts -> any (go ns) scs || any (altMentions ns) alts
        Mu.Let _ bs b ->
          any (bindMentions ns) bs || go (Set.filter (\n -> not (any (bindDefines n) bs)) ns) b
      bindMentions ns = case _ of
        Mu.NonRec _ _ e -> go ns e
        Mu.Rec bs -> any (\b -> go ns b.expr) bs
      altMentions ns (Mu.CaseAlternative bs res) = altMentionsAnyLocal ns bs res

altMentionsAnyLocal
  :: Set String -> Array Mu.Binder -> Either (Array (Tuple Mu.Expr Mu.Expr)) Mu.Expr -> Boolean
altMentionsAnyLocal ns bs res =
  let
    ns' = Set.filter (\n -> not (any (binderDefines n) bs)) ns
  in
    if Set.isEmpty ns' then false
    else case res of
      Right b -> exprMentionsAnyLocal ns' b
      Left gs -> any (\(Tuple g e) -> exprMentionsAnyLocal ns' g || exprMentionsAnyLocal ns' e) gs

bindDefines :: String -> Mu.Bind -> Boolean
bindDefines name = case _ of
  Mu.NonRec _ n _ -> n == name
  Mu.Rec bs -> any (\b -> b.ident == name) bs

removeBindNames :: Mu.Bind -> Set String -> Set String
removeBindNames b joins = case b of
  Mu.NonRec _ n _ -> Set.delete n joins
  Mu.Rec bs -> foldl (\s rb -> Set.delete rb.ident s) joins bs

stripTypeApps :: Mu.Expr -> Mu.Expr
stripTypeApps = case _ of
  Mu.TypeApp _ inner _ -> stripTypeApps inner
  other -> other

isSyntacticAbs :: Mu.Expr -> Boolean
isSyntacticAbs expr = case stripTypeApps expr of
  Mu.Abs _ _ _ -> true
  _ -> false

peelAbsParams :: Mu.Expr -> Tuple (Array String) Mu.Expr
peelAbsParams = go []
  where
  go acc expr = case stripTypeApps expr of
    Mu.Abs _ p body -> go (Array.snoc acc p) body
    other -> Tuple acc other

peelAppSpine :: Mu.Expr -> Tuple Mu.Expr (Array Mu.Expr)
peelAppSpine expr =
  let
    Tuple hd revArgs = go expr []
  in
    Tuple hd (Array.reverse revArgs)
  where
  go e acc = case stripTypeApps e of
    Mu.App _ fn arg -> go fn (Array.snoc acc arg)
    other -> Tuple other acc

