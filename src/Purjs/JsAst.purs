-- | JavaScript ES2022+ AST and dependency analysis for purjs.
module Purjs.JsAst
  ( JsIdent(..)
  , JsUnaryOp(..)
  , JsBinaryOp(..)
  , JsIntrinsicOp(..)
  , JsArrayElem(..)
  , JsObjElem(..)
  , JsExpr(..)
  , JsStmt(..)
  , JsExport(..)
  , JsModule
  , JsUsage
  , identToString
  , collectStmtsUsage
  , collectExprUsage
  ) where

import Prelude

import Data.Array.NonEmpty (NonEmptyArray)
import Data.Foldable (foldMap)
import Data.Maybe (Maybe(..))
import Data.Set (Set)
import Data.Set as Set
import Data.Tuple (Tuple(..))
import Purjs.JsAst.Names (escapeIdent)
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName, Qualified(..))

data JsIdent
  = JsUserIdent Ident
  | JsSuffixedIdent Ident String
  | JsGenIdent String

derive instance Eq JsIdent
derive instance Ord JsIdent

identToString :: JsIdent -> String
identToString = case _ of
  JsUserIdent (Ident s) -> escapeIdent s
  JsSuffixedIdent (Ident s) suffix -> escapeIdent (s <> "$" <> suffix)
  JsGenIdent s -> s

data JsUnaryOp
  = JsNot
  | JsBitNot
  | JsNegate
  | JsPlus
  | JsDelete
  | JsTypeof
  | JsVoid

derive instance Eq JsUnaryOp

data JsBinaryOp
  = JsOr
  | JsAnd
  | JsBitOr
  | JsBitXor
  | JsBitAnd
  | JsEq
  | JsNotEq
  | JsLt
  | JsLte
  | JsGt
  | JsGte
  | JsInstanceOf
  | JsShl
  | JsShr
  | JsZshr
  | JsAdd
  | JsSub
  | JsMul
  | JsDiv
  | JsRem

derive instance Eq JsBinaryOp

data JsIntrinsicOp
  = JsStrCharAt
  | JsCharToCode
  | JsStrCharCodeAt

derive instance Eq JsIntrinsicOp

data JsArrayElem
  = JsArrayVal JsExpr
  | JsArraySpread JsExpr

derive instance Eq JsArrayElem

data JsObjElem
  = JsObjProp String JsExpr
  | JsObjSpread JsExpr

derive instance Eq JsObjElem

data JsExpr
  = JsVar (Qualified JsIdent)
  | JsForeignVar Ident
  | JsRuntimeRef String
  | JsRuntimeCall String (Array JsExpr)
  | JsIntrinsic JsIntrinsicOp (Array JsExpr)
  | JsGlobal String
  | JsInt Int
  | JsNumber Number
  | JsString String
  | JsBool Boolean
  | JsNull
  | JsUndefined
  | JsArray (Array JsArrayElem)
  | JsObject (Array JsObjElem)
  | JsProp JsExpr String
  | JsIndex JsExpr JsExpr
  | JsCall JsExpr (Array JsArrayElem)
  | JsNew JsExpr (Array JsArrayElem)
  | JsArrow (Array JsIdent) (Array JsStmt)
  | JsUnary JsUnaryOp JsExpr
  | JsBinary JsBinaryOp JsExpr JsExpr
  | JsTernary JsExpr JsExpr JsExpr
  | JsAssign JsExpr JsExpr
  | JsSeq (Array JsExpr)
  | JsPure JsExpr
  | JsComment String JsExpr

derive instance Eq JsExpr

data JsStmt
  = JsConst (NonEmptyArray (Tuple JsIdent JsExpr))
  | JsLet (NonEmptyArray (Tuple JsIdent (Maybe JsExpr)))
  | JsExprStmt JsExpr
  | JsReturn (Maybe JsExpr)
  | JsIf JsExpr (Array JsStmt) (Array JsStmt)
  | JsWhile JsExpr (Array JsStmt)
  | JsFor
      { initIdent :: JsIdent
      , initExpr :: JsExpr
      , endIdent :: Maybe (Tuple JsIdent JsExpr)
      , cond :: JsExpr
      , step :: JsExpr
      , body :: Array JsStmt
      }
  | JsForIn
      { keyIdent :: JsIdent
      , objExpr :: JsExpr
      , body :: Array JsStmt
      }
  | JsContinue
  | JsBreak
  | JsLabeled String (Array JsStmt)
  | JsBreakLabel String
  | JsSwitch JsExpr (Array (Tuple JsExpr (Array JsStmt))) (Array JsStmt)

derive instance Eq JsStmt

data JsExport
  = JsExportLocal JsIdent
  | JsExportForeign Ident

derive instance Eq JsExport

type JsModule =
  { name :: ModuleName
  , imports :: Array ModuleName
  , hasForeign :: Boolean
  , usesRuntime :: Boolean
  , runtimeHelpers :: Set String
  , ctors :: Array JsStmt
  , decls :: Array JsStmt
  , localExports :: Array JsIdent
  , foreignExports :: Array Ident
  , reExports :: Array { mod :: ModuleName, ident :: Ident }
  }

type JsUsage =
  { deps :: Set ModuleName
  , usesForeign :: Boolean
  , runtimeHelpers :: Set String
  }

emptyUsage :: JsUsage
emptyUsage = { deps: Set.empty, usesForeign: false, runtimeHelpers: Set.empty }

mergeUsage :: JsUsage -> JsUsage -> JsUsage
mergeUsage a b =
  { deps: Set.union a.deps b.deps
  , usesForeign: a.usesForeign || b.usesForeign
  , runtimeHelpers: Set.union a.runtimeHelpers b.runtimeHelpers
  }

collectStmtsUsage :: Array JsStmt -> JsUsage
collectStmtsUsage stmts = foldMapUsage collectStmtUsage stmts

foldMapUsage :: forall a. (a -> JsUsage) -> Array a -> JsUsage
foldMapUsage f = foldMap (\x -> UsageWrap (f x)) >>> unwrapUsage

newtype UsageWrap = UsageWrap JsUsage

unwrapUsage :: UsageWrap -> JsUsage
unwrapUsage (UsageWrap u) = u

instance Semigroup UsageWrap where
  append (UsageWrap a) (UsageWrap b) = UsageWrap (mergeUsage a b)

instance Monoid UsageWrap where
  mempty = UsageWrap emptyUsage

collectStmtUsage :: JsStmt -> JsUsage
collectStmtUsage = case _ of
  JsConst bs ->
    foldMap (\(Tuple _ e) -> UsageWrap (collectExprUsage e)) bs # unwrapUsage
  JsLet bs ->
    foldMap (\(Tuple _ mb) -> UsageWrap (maybeUsage mb)) bs # unwrapUsage
  JsExprStmt e -> collectExprUsage e
  JsReturn mb -> maybeUsage mb
  JsIf c t f ->
    mergeUsage (collectExprUsage c) (mergeUsage (collectStmtsUsage t) (collectStmtsUsage f))
  JsWhile c b -> mergeUsage (collectExprUsage c) (collectStmtsUsage b)
  JsFor r ->
    let
      u1 = collectExprUsage r.initExpr
      u2 = case r.endIdent of
        Nothing -> emptyUsage
        Just (Tuple _ e) -> collectExprUsage e
      u3 = collectExprUsage r.cond
      u4 = collectExprUsage r.step
      u5 = collectStmtsUsage r.body
    in
      mergeUsage u1 (mergeUsage u2 (mergeUsage u3 (mergeUsage u4 u5)))
  JsForIn r ->
    mergeUsage (collectExprUsage r.objExpr) (collectStmtsUsage r.body)
  JsContinue -> emptyUsage
  JsBreak -> emptyUsage
  JsLabeled _ b -> collectStmtsUsage b
  JsBreakLabel _ -> emptyUsage
  JsSwitch scrut cases def ->
    mergeUsage (collectExprUsage scrut)
      ( mergeUsage
          ( foldMapUsage (\(Tuple k b) -> mergeUsage (collectExprUsage k) (collectStmtsUsage b))
              cases
          )
          (collectStmtsUsage def)
      )

maybeUsage :: Maybe JsExpr -> JsUsage
maybeUsage = case _ of
  Nothing -> emptyUsage
  Just e -> collectExprUsage e

collectExprUsage :: JsExpr -> JsUsage
collectExprUsage = case _ of
  JsVar (Qualified (Just mn) _) ->
    emptyUsage { deps = Set.singleton mn }
  JsVar (Qualified Nothing _) -> emptyUsage
  JsForeignVar _ ->
    emptyUsage { usesForeign = true }
  JsRuntimeRef helper ->
    emptyUsage { runtimeHelpers = Set.singleton helper }
  JsRuntimeCall helper args ->
    mergeUsage
      (emptyUsage { runtimeHelpers = Set.singleton helper })
      (foldMapUsage collectExprUsage args)
  JsIntrinsic _ args -> foldMapUsage collectExprUsage args
  JsGlobal _ -> emptyUsage
  JsInt _ -> emptyUsage
  JsNumber _ -> emptyUsage
  JsString _ -> emptyUsage
  JsBool _ -> emptyUsage
  JsNull -> emptyUsage
  JsUndefined -> emptyUsage
  JsArray elems -> foldMapUsage collectArrayElemUsage elems
  JsObject elems -> foldMapUsage collectObjElemUsage elems
  JsProp e _ -> collectExprUsage e
  JsIndex a b -> mergeUsage (collectExprUsage a) (collectExprUsage b)
  JsCall fn args -> mergeUsage (collectExprUsage fn) (foldMapUsage collectArrayElemUsage args)
  JsNew fn args -> mergeUsage (collectExprUsage fn) (foldMapUsage collectArrayElemUsage args)
  JsArrow _ body -> collectStmtsUsage body
  JsUnary _ e -> collectExprUsage e
  JsBinary _ a b -> mergeUsage (collectExprUsage a) (collectExprUsage b)
  JsTernary a b c ->
    mergeUsage (collectExprUsage a) (mergeUsage (collectExprUsage b) (collectExprUsage c))
  JsAssign a b -> mergeUsage (collectExprUsage a) (collectExprUsage b)
  JsSeq es -> foldMapUsage collectExprUsage es
  JsPure e -> collectExprUsage e
  JsComment _ e -> collectExprUsage e

collectArrayElemUsage :: JsArrayElem -> JsUsage
collectArrayElemUsage = case _ of
  JsArrayVal e -> collectExprUsage e
  JsArraySpread e -> collectExprUsage e

collectObjElemUsage :: JsObjElem -> JsUsage
collectObjElemUsage = case _ of
  JsObjProp _ e -> collectExprUsage e
  JsObjSpread e -> collectExprUsage e
