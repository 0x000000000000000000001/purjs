-- | Desugar short-circuit boolean operators (`&&` / `||`) whose right-hand side
-- | is a tail call into an active recursive binding group (`LetRec` or recursive
-- | top-level group) into explicit `Branch` expressions before TCO analysis.
-- |
-- | Example: `go (Cons x xs) (Cons y ys) = eq x y && go xs ys`
-- | becomes `if (eq x y) { go xs ys } else false`, allowing PBO's TCO pass to
-- | compile `Data.List.Types.eqList`, `Data.CatQueue.cqEq`, and any user
-- | tail-recursive boolean predicate into a stack-safe `while (true)` loop in
-- | both Release and `--dev` modes.
module Purjs.CodeGen.TailBool
  ( desugarGroup
  ) where

import Prelude

import Data.Array.NonEmpty as NonEmptyArray
import Data.Foldable (any)
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import PureScript.Backend.Optimizer.Convert (BackendBindingGroup)
import PureScript.Backend.Optimizer.CoreFn (Ident, Literal(..), ModuleName, Qualified(..))
import PureScript.Backend.Optimizer.Semantics (NeutralExpr(..))
import PureScript.Backend.Optimizer.Syntax
  ( BackendOperator(..)
  , BackendOperator2(..)
  , BackendSyntax(..)
  , Level
  , Pair(..)
  )

data RecTarget
  = TopTarget (Qualified Ident)
  | LocalTarget Level

derive instance Eq RecTarget
derive instance Ord RecTarget

desugarGroup
  :: ModuleName
  -> BackendBindingGroup Ident NeutralExpr
  -> BackendBindingGroup Ident NeutralExpr
desugarGroup modName g =
  let
    topTargets =
      if g.recursive then
        Set.fromFoldable
          (map (\(Tuple ident _) -> TopTarget (Qualified (Just modName) ident)) g.bindings)
      else Set.empty
  in
    g { bindings = map (map (rewriteBinding topTargets)) g.bindings }

rewriteBinding :: Set RecTarget -> NeutralExpr -> NeutralExpr
rewriteBinding targets (NeutralExpr expr) = case expr of
  Abs ps body -> NeutralExpr (Abs ps (rewriteTail targets body))
  UncurriedAbs ps body -> NeutralExpr (UncurriedAbs ps (rewriteTail targets body))
  _ -> rewriteNonTail (NeutralExpr expr)

rewriteTail :: Set RecTarget -> NeutralExpr -> NeutralExpr
rewriteTail targets expr@(NeutralExpr syn) = case syn of
  Abs ps body -> NeutralExpr (Abs ps (rewriteTail targets body))
  UncurriedAbs ps body -> NeutralExpr (UncurriedAbs ps (rewriteTail targets body))
  Let ident lvl val body ->
    NeutralExpr (Let ident lvl (rewriteNonTail val) (rewriteTail targets body))
  LetRec lvl bs body ->
    let
      innerTargets = Set.insert (LocalTarget lvl) targets
      bs' = map (\(Tuple i e) -> Tuple i (rewriteBinding innerTargets e)) bs
    in
      NeutralExpr (LetRec lvl bs' (rewriteTail targets body))
  Branch pairs def ->
    let
      pairs' = map (\(Pair c b) -> Pair (rewriteNonTail c) (rewriteTail targets b)) pairs
    in
      NeutralExpr (Branch pairs' (rewriteTail targets def))
  PrimOp (Op2 OpBooleanAnd lhs rhs)
    | hasTailCall targets rhs ->
        NeutralExpr
          ( Branch (NonEmptyArray.singleton (Pair (rewriteNonTail lhs) (rewriteTail targets rhs)))
              (NeutralExpr (Lit (LitBoolean false)))
          )
  PrimOp (Op2 OpBooleanOr lhs rhs)
    | hasTailCall targets rhs ->
        NeutralExpr
          ( Branch
              ( NonEmptyArray.singleton
                  (Pair (rewriteNonTail lhs) (NeutralExpr (Lit (LitBoolean true))))
              )
              (rewriteTail targets rhs)
          )
  _ -> rewriteNonTail expr

rewriteNonTail :: NeutralExpr -> NeutralExpr
rewriteNonTail (NeutralExpr syn) = case syn of
  LetRec lvl bs body ->
    let
      innerTargets = Set.singleton (LocalTarget lvl)
      bs' = map (\(Tuple i e) -> Tuple i (rewriteBinding innerTargets e)) bs
    in
      NeutralExpr (LetRec lvl bs' (rewriteNonTail body))
  _ -> NeutralExpr (map rewriteNonTail syn)

hasTailCall :: Set RecTarget -> NeutralExpr -> Boolean
hasTailCall targets (NeutralExpr syn)
  | Set.isEmpty targets = false
  | otherwise = case syn of
      App head _ | matchesTarget targets head -> true
      UncurriedApp head _ | matchesTarget targets head -> true
      PrimOp (Op2 OpBooleanAnd _ rhs) -> hasTailCall targets rhs
      PrimOp (Op2 OpBooleanOr _ rhs) -> hasTailCall targets rhs
      Branch pairs def ->
        any (\(Pair _ b) -> hasTailCall targets b) pairs || hasTailCall targets def
      Let _ _ _ body -> hasTailCall targets body
      LetRec _ _ body -> hasTailCall targets body
      _ -> false

matchesTarget :: Set RecTarget -> NeutralExpr -> Boolean
matchesTarget targets (NeutralExpr syn) = case syn of
  Var q -> Set.member (TopTarget q) targets
  Local _ lvl -> Set.member (LocalTarget lvl) targets
  App fn _ -> matchesTarget targets fn
  UncurriedApp fn _ -> matchesTarget targets fn
  _ -> false
