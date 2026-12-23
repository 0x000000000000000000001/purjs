-- | Monomorphic `Data.Array.sortBy` / `sortByImpl` lowering using ES2019+
-- | spec-stable `Array.prototype.sort` on a fresh `.slice()` copy.
-- |
-- | Because ECMA-262 `Array.prototype.sort` moves `undefined` elements to the
-- | end of an array without invoking the comparator, non-primitive comparators
-- | guard with `$xs.includes(undefined)` and box elements into single-element
-- | arrays `[v]` only when an actual `undefined` value is present (preserving
-- | exact PureScript semantics for `UndefinedOr`, `Unit`, and polymorphic `a`
-- | with zero extra overhead on primitive `Int`/`Number`/`String`/`Char`/`Boolean`
-- | sorts).
module Purjs.CodeGen.ArrayLoops.Sort
  ( SortCtx
  , emitSortBy
  ) where

import Prelude

import Data.Array.NonEmpty as NonEmptyArray
import Data.Maybe (Maybe(..), isJust)
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsStmt(..)
  )
import PureScript.Backend.Optimizer.Codegen.Tco (TcoExpr(..))
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Syntax (BackendAccessor(..), BackendSyntax(..), Level)

type SortCtx env =
  { env :: env
  , genFresh :: String -> env -> Tuple JsIdent env
  , freshName :: Maybe Ident -> Level -> env -> Tuple Ident env
  , codegenExpr :: env -> TcoExpr -> JsExpr
  , hoistAndApply2 ::
      env
      -> TcoExpr
      -> JsExpr
      -> JsExpr
      -> Tuple { setup :: Array JsStmt, prefix :: Array JsStmt, expr :: JsExpr } env
  }

data PrimCmpKind = CmpIntFast | CmpGenericPrim

mkConst :: JsIdent -> JsExpr -> JsStmt
mkConst id expr = JsConst (NonEmptyArray.singleton (Tuple id expr))

emitSortBy :: forall env. SortCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitSortBy ctx compTco xsTco =
  let
    Tuple xsId env1 = ctx.genFresh "xs" ctx.env
    xsVar = JsVar (Qualified Nothing xsId)
    Tuple cmpSetup env2 = buildSortComparator ctx env1 compTco
    sortStmts =
      if isJust (matchPrimOrdCompare compTco) then
        [ JsReturn (Just (callSliceSort xsVar cmpSetup.fn)) ]
      else
        emitUndefinedSafeSort ctx env2 xsVar cmpSetup.fn
    stmts =
      [ mkConst xsId (ctx.codegenExpr ctx.env xsTco)
      , JsIf (JsBinary JsLt (JsProp xsVar "length") (JsInt 2)) [ JsReturn (Just xsVar) ] []
      ]
        <> cmpSetup.setup
        <> sortStmts
  in
    JsCall (JsArrow [] stmts) []

callSliceSort :: JsExpr -> JsExpr -> JsExpr
callSliceSort xsVar cmpFn =
  JsCall (JsProp (JsCall (JsProp xsVar "slice") []) "sort") [ JsArrayVal cmpFn ]

emitUndefinedSafeSort :: forall env. SortCtx env -> env -> JsExpr -> JsExpr -> Array JsStmt
emitUndefinedSafeSort ctx env0 xsVar cmpFn =
  let
    Tuple cmpId env1 = ctx.genFresh "cmpFn" env0
    Tuple v1Id env2 = ctx.genFresh "sv" env1
    Tuple v2Id env3 = ctx.genFresh "sv" env2
    Tuple aId env4 = ctx.genFresh "sa" env3
    Tuple bId _ = ctx.genFresh "sb" env4
    cmpVar = JsVar (Qualified Nothing cmpId)
    v1Var = JsVar (Qualified Nothing v1Id)
    v2Var = JsVar (Qualified Nothing v2Id)
    aVar = JsVar (Qualified Nothing aId)
    bVar = JsVar (Qualified Nothing bId)
    hasUndef = JsCall (JsProp xsVar "includes") [ JsArrayVal JsUndefined ]
    boxFn = JsArrow [ v1Id ] [ JsReturn (Just (JsArray [ JsArrayVal v1Var ])) ]
    boxCmp = JsArrow [ aId, bId ]
      [ JsReturn
          ( Just
              ( JsCall cmpVar
                  [ JsArrayVal (JsIndex aVar (JsInt 0)), JsArrayVal (JsIndex bVar (JsInt 0)) ]
              )
          )
      ]
    unboxFn = JsArrow [ v2Id ] [ JsReturn (Just (JsIndex v2Var (JsInt 0))) ]
    boxedSort =
      JsCall
        ( JsProp
            ( JsCall
                (JsProp (JsCall (JsProp xsVar "map") [ JsArrayVal boxFn ]) "sort")
                [ JsArrayVal boxCmp ]
            )
            "map"
        )
        [ JsArrayVal unboxFn ]
  in
    [ mkConst cmpId cmpFn
    , JsIf hasUndef [ JsReturn (Just boxedSort) ] []
    , JsReturn (Just (callSliceSort xsVar cmpVar))
    ]

matchPrimOrdCompare :: TcoExpr -> Maybe PrimCmpKind
matchPrimOrdCompare (TcoExpr _ syn) = case syn of
  Accessor (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Ord")) (Ident name))))
    (GetProp "compare") ->
    primKindByOrdName name
  App (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Ord")) (Ident name)))) bs
    | [ TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Ordering")) (Ident "LT")))
      , TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Ordering")) (Ident "EQ")))
      , TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Ordering")) (Ident "GT")))
      ] <- NonEmptyArray.toArray bs ->
        primKindByImplName name
  _ -> Nothing
  where
  primKindByOrdName = case _ of
    "ordInt" -> Just CmpIntFast
    "ordNumber" -> Just CmpGenericPrim
    "ordString" -> Just CmpGenericPrim
    "ordChar" -> Just CmpGenericPrim
    "ordBoolean" -> Just CmpGenericPrim
    _ -> Nothing

  primKindByImplName = case _ of
    "ordIntImpl" -> Just CmpIntFast
    "ordNumberImpl" -> Just CmpGenericPrim
    "ordStringImpl" -> Just CmpGenericPrim
    "ordCharImpl" -> Just CmpGenericPrim
    "ordBooleanImpl" -> Just CmpGenericPrim
    _ -> Nothing

buildSortComparator
  :: forall env. SortCtx env -> env -> TcoExpr -> Tuple { setup :: Array JsStmt, fn :: JsExpr } env
buildSortComparator ctx env0 compTco = case matchPrimOrdCompare compTco of
  Just kind -> buildPrimComparator ctx env0 kind
  Nothing -> case compTco of
    TcoExpr _ (Abs args (TcoExpr _ (App fnCall callArgs)))
      | [ Tuple p1 l1, Tuple p2 l2 ] <- NonEmptyArray.toArray args
      , [ arg1, arg2 ] <- NonEmptyArray.toArray callArgs
      , Just kind <- matchPrimOrdCompare fnCall ->
          buildProjectedComparator ctx env0 kind p1 l1 p2 l2 arg1 arg2
    _ -> buildGenericComparator ctx env0 compTco

buildPrimComparator
  :: forall env
   . SortCtx env
  -> env
  -> PrimCmpKind
  -> Tuple { setup :: Array JsStmt, fn :: JsExpr } env
buildPrimComparator ctx env0 kind =
  let
    Tuple aId env1 = ctx.genFresh "sa" env0
    Tuple bId env2 = ctx.genFresh "sb" env1
    aVar = JsVar (Qualified Nothing aId)
    bVar = JsVar (Qualified Nothing bId)
    body = case kind of
      CmpIntFast -> JsBinary JsSub aVar bVar
      CmpGenericPrim -> JsTernary (JsBinary JsLt aVar bVar) (JsInt (-1))
        (JsTernary (JsBinary JsEq aVar bVar) (JsInt 0) (JsInt 1))
  in
    Tuple { setup: [], fn: JsArrow [ aId, bId ] [ JsReturn (Just body) ] } env2

buildProjectedComparator
  :: forall env
   . SortCtx env
  -> env
  -> PrimCmpKind
  -> Maybe Ident
  -> Level
  -> Maybe Ident
  -> Level
  -> TcoExpr
  -> TcoExpr
  -> Tuple { setup :: Array JsStmt, fn :: JsExpr } env
buildProjectedComparator ctx env0 kind p1 l1 p2 l2 arg1 arg2 =
  let
    Tuple id1 env1 = ctx.freshName p1 l1 env0
    Tuple id2 env2 = ctx.freshName p2 l2 env1
    e1 = ctx.codegenExpr env2 arg1
    e2 = ctx.codegenExpr env2 arg2
  in
    case kind of
      CmpIntFast ->
        Tuple
          { setup: []
          , fn: JsArrow [ JsUserIdent id1, JsUserIdent id2 ]
              [ JsReturn (Just (JsBinary JsSub e1 e2)) ]
          }
          env2
      CmpGenericPrim ->
        let
          Tuple lId env3 = ctx.genFresh "sl" env2
          Tuple rId env4 = ctx.genFresh "sr" env3
          lVar = JsVar (Qualified Nothing lId)
          rVar = JsVar (Qualified Nothing rId)
          cmpExpr = JsTernary (JsBinary JsLt lVar rVar) (JsInt (-1))
            (JsTernary (JsBinary JsEq lVar rVar) (JsInt 0) (JsInt 1))
        in
          Tuple
            { setup: []
            , fn: JsArrow [ JsUserIdent id1, JsUserIdent id2 ]
                [ mkConst lId e1, mkConst rId e2, JsReturn (Just cmpExpr) ]
            }
            env4

buildGenericComparator
  :: forall env. SortCtx env -> env -> TcoExpr -> Tuple { setup :: Array JsStmt, fn :: JsExpr } env
buildGenericComparator ctx env0 compTco =
  let
    Tuple aId env1 = ctx.genFresh "sa" env0
    Tuple bId env2 = ctx.genFresh "sb" env1
    Tuple cId env3 = ctx.genFresh "sc" env2
    aVar = JsVar (Qualified Nothing aId)
    bVar = JsVar (Qualified Nothing bId)
    cVar = JsVar (Qualified Nothing cId)
    Tuple applied env4 = ctx.hoistAndApply2 env3 compTco aVar bVar
    ret = JsTernary (JsBinary JsEq cVar (JsInt 0)) (JsInt (-1))
      (JsTernary (JsBinary JsEq cVar (JsInt 2)) (JsInt 0) (JsInt 1))
  in
    Tuple
      { setup: applied.setup
      , fn: JsArrow [ aId, bId ]
          (applied.prefix <> [ mkConst cId applied.expr, JsReturn (Just ret) ])
      }
      env4
