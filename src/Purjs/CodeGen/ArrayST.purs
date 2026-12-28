-- | Direct JS codegen helpers for `Data.Array.ST` and contract-verified
-- | `Data.Array.ST.Partial` (`peekImpl` / `pokeImpl` direct indexing).
module Purjs.CodeGen.ArrayST
  ( ArraySTCtx
  , codegenIntDiv
  , codegenIntMod
  , tryInlineArrayST
  , tryCodegenDiscardedPoke
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Int.Bits as Bits
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent(..)
  , JsStmt(..)
  )
import Purjs.RuntimeNames as RN
import PureScript.Backend.Optimizer.Codegen.Tco (TcoExpr(..))
import PureScript.Backend.Optimizer.CoreFn (Ident(..), Literal(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..))

type ArraySTCtx env =
  { hasContract :: String -> Boolean
  , genFresh :: String -> env -> Tuple JsIdent env
  , codegenExpr :: env -> TcoExpr -> JsExpr
  , ctorJust :: env -> JsExpr -> JsExpr
  }

tryInlineArrayST
  :: forall env
   . ArraySTCtx env
  -> env
  -> String
  -> String
  -> Boolean
  -> Array TcoExpr
  -> Maybe JsExpr
tryInlineArrayST ctx env mn fn isEffect args = case mn, fn, isEffect, args of
  "Data.Array.ST", "new", false, [] ->
    Just (JsArrow [] [ JsReturn (Just (JsArray [])) ])
  "Data.Array.ST", "lengthImpl", true, [ a ] ->
    Just (JsProp (ctx.codegenExpr env a) "length")
  "Data.Array.ST", "cloneImpl", true, [ a ] ->
    Just (JsCall (JsProp (ctx.codegenExpr env a) "slice") [])
  "Data.Array.ST", "freezeImpl", true, [ a ] ->
    Just (JsCall (JsProp (ctx.codegenExpr env a) "slice") [])
  "Data.Array.ST", "thawImpl", true, [ a ] ->
    Just (JsCall (JsProp (ctx.codegenExpr env a) "slice") [])
  "Data.Array.ST", "unsafeFreezeImpl", true, [ a ] ->
    Just (ctx.codegenExpr env a)
  "Data.Array.ST", "unsafeThawImpl", true, [ TcoExpr _ (Lit (LitArray arr)) ] ->
    Just (JsArray (JsArrayVal <<< ctx.codegenExpr env <$> arr))
  "Data.Array.ST", "unsafeThawImpl", true, [ a ] ->
    Just (ctx.codegenExpr env a)
  "Data.Array.ST", "peekImpl", true, [ just, nothing, ix, arr ] ->
    Just (inlineArraySTPeek ctx env just nothing ix arr)
  "Data.Array.ST", "pokeImpl", true, [ ix, val, arr ] ->
    Just (inlineArraySTPoke ctx env ix val arr)
  "Data.Array.ST", "popImpl", true, [ just, nothing, arr ] ->
    Just (inlineArraySTPopShift ctx env "pop" just nothing arr)
  "Data.Array.ST", "shiftImpl", true, [ just, nothing, arr ] ->
    Just (inlineArraySTPopShift ctx env "shift" just nothing arr)
  "Data.Array.ST", "pushImpl", true, [ val, arr ] ->
    Just (JsCall (JsProp (ctx.codegenExpr env arr) "push") [ JsArrayVal (ctx.codegenExpr env val) ])
  "Data.Array.ST", "pushAll", false, [ vals, arr ] ->
    Just (inlineArrayMutAll ctx env "push" true vals arr)
  "Data.Array.ST", "pushAllImpl", true, [ vals, arr ] ->
    Just (inlineArrayMutAll ctx env "push" false vals arr)
  "Data.Array.ST", "unshiftAll", false, [ vals, arr ] ->
    Just (inlineArrayMutAll ctx env "unshift" true vals arr)
  "Data.Array.ST", "unshiftAllImpl", true, [ vals, arr ] ->
    Just (inlineArrayMutAll ctx env "unshift" false vals arr)
  "Data.Array.ST.Partial", "peekImpl", true, [ ix, arr ]
    | ctx.hasContract "Data.Array.ST.Partial" ->
        Just (JsIndex (ctx.codegenExpr env arr) (ctx.codegenExpr env ix))
  "Data.Array.ST.Partial", "pokeImpl", true, [ ix, val, arr ]
    | ctx.hasContract "Data.Array.ST.Partial" ->
        Just
          ( JsSeq
              [ JsAssign (JsIndex (ctx.codegenExpr env arr) (ctx.codegenExpr env ix))
                  (ctx.codegenExpr env val)
              , JsUndefined
              ]
          )
  _, _, _, _ -> Nothing

tryCodegenDiscardedPoke
  :: forall env. ArraySTCtx env -> env -> TcoExpr -> Maybe (Tuple (Array JsStmt) env)
tryCodegenDiscardedPoke ctx env = case _ of
  TcoExpr _
    ( UncurriedEffectApp
        (TcoExpr _ (Var (Qualified (Just (ModuleName mn)) (Ident "pokeImpl"))))
        [ ix, val, arr ]
    )
    | mn == "Data.Array.ST" -> Just (codegenDiscardedPoke ctx env ix val arr)
    | mn == "Data.Array.ST.Partial", ctx.hasContract mn ->
        Just
          ( Tuple
              [ JsExprStmt
                  ( JsAssign (JsIndex (ctx.codegenExpr env arr) (ctx.codegenExpr env ix))
                      (ctx.codegenExpr env val)
                  )
              ]
              env
          )
  _ -> Nothing

codegenDiscardedPoke
  :: forall env. ArraySTCtx env -> env -> TcoExpr -> TcoExpr -> TcoExpr -> Tuple (Array JsStmt) env
codegenDiscardedPoke ctx env ixTco valTco arrTco =
  let
    Tuple ixSetup env1 = bindIfComplex ctx env "ix" ixTco
    Tuple arrSetup env2 = bindIfComplex ctx env1 "arr" arrTco
    cond = JsBinary JsAnd
      (JsBinary JsGte ixSetup.expr (JsInt 0))
      (JsBinary JsLt ixSetup.expr (JsProp arrSetup.expr "length"))
    assignStmt = JsExprStmt
      (JsAssign (JsIndex arrSetup.expr ixSetup.expr) (ctx.codegenExpr env2 valTco))
  in
    Tuple (ixSetup.stmts <> arrSetup.stmts <> [ JsIf cond [ assignStmt ] [] ]) env2

inlineArraySTPeek
  :: forall env. ArraySTCtx env -> env -> TcoExpr -> TcoExpr -> TcoExpr -> TcoExpr -> JsExpr
inlineArraySTPeek ctx env justTco nothingTco ixTco arrTco =
  let
    Tuple ixSetup env1 = bindIfComplex ctx env "ix" ixTco
    Tuple arrSetup env2 = bindIfComplex ctx env1 "arr" arrTco
    cond = JsBinary JsAnd
      (JsBinary JsGte ixSetup.expr (JsInt 0))
      (JsBinary JsLt ixSetup.expr (JsProp arrSetup.expr "length"))
    res = JsTernary cond (wrapJustCall ctx env2 justTco (JsIndex arrSetup.expr ixSetup.expr))
      (ctx.codegenExpr env2 nothingTco)
  in
    if Array.null ixSetup.stmts && Array.null arrSetup.stmts then res
    else JsCall (JsArrow [] (ixSetup.stmts <> arrSetup.stmts <> [ JsReturn (Just res) ])) []

inlineArraySTPoke :: forall env. ArraySTCtx env -> env -> TcoExpr -> TcoExpr -> TcoExpr -> JsExpr
inlineArraySTPoke ctx env ixTco valTco arrTco =
  let
    Tuple ixSetup env1 = bindIfComplex ctx env "ix" ixTco
    Tuple arrSetup env2 = bindIfComplex ctx env1 "arr" arrTco
    cond = JsBinary JsAnd
      (JsBinary JsGte ixSetup.expr (JsInt 0))
      (JsBinary JsLt ixSetup.expr (JsProp arrSetup.expr "length"))
    body = JsIf cond
      [ JsExprStmt (JsAssign (JsIndex arrSetup.expr ixSetup.expr) (ctx.codegenExpr env2 valTco))
      , JsReturn (Just (JsBool true))
      ]
      [ JsReturn (Just (JsBool false)) ]
  in
    if Array.null ixSetup.stmts && Array.null arrSetup.stmts then
      JsTernary cond
        ( JsSeq
            [ JsAssign (JsIndex arrSetup.expr ixSetup.expr) (ctx.codegenExpr env2 valTco)
            , JsBool true
            ]
        )
        (JsBool false)
    else
      JsCall (JsArrow [] (ixSetup.stmts <> arrSetup.stmts <> [ body ])) []

inlineArraySTPopShift
  :: forall env. ArraySTCtx env -> env -> String -> TcoExpr -> TcoExpr -> TcoExpr -> JsExpr
inlineArraySTPopShift ctx env method justTco nothingTco arrTco =
  let
    Tuple arrSetup env1 = bindIfComplex ctx env "arr" arrTco
    cond = JsBinary JsGt (JsProp arrSetup.expr "length") (JsInt 0)
    res = JsTernary cond
      (wrapJustCall ctx env1 justTco (JsCall (JsProp arrSetup.expr method) []))
      (ctx.codegenExpr env1 nothingTco)
  in
    if Array.null arrSetup.stmts then res
    else JsCall (JsArrow [] (arrSetup.stmts <> [ JsReturn (Just res) ])) []

inlineArrayMutAll
  :: forall env. ArraySTCtx env -> env -> String -> Boolean -> TcoExpr -> TcoExpr -> JsExpr
inlineArrayMutAll ctx env method wrapThunk vals arr =
  let
    callArgs = case vals of
      TcoExpr _ (Lit (LitArray xs)) -> JsArrayVal <<< ctx.codegenExpr env <$> xs
      _ -> [ JsArraySpread (ctx.codegenExpr env vals) ]
    callExpr = JsCall (JsProp (ctx.codegenExpr env arr) method) callArgs
  in
    if wrapThunk then JsArrow [] [ JsReturn (Just callExpr) ] else callExpr

wrapJustCall :: forall env. ArraySTCtx env -> env -> TcoExpr -> JsExpr -> JsExpr
wrapJustCall ctx env justTco valExpr = case justTco of
  TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just"))) ->
    ctx.ctorJust env valExpr
  _ ->
    JsCall (ctx.codegenExpr env justTco) [ JsArrayVal valExpr ]

bindIfComplex
  :: forall env
   . ArraySTCtx env
  -> env
  -> String
  -> TcoExpr
  -> Tuple { stmts :: Array JsStmt, expr :: JsExpr } env
bindIfComplex ctx env base tcoExpr
  | isSimpleTco tcoExpr =
      Tuple { stmts: [], expr: ctx.codegenExpr env tcoExpr } env
  | otherwise =
      let
        Tuple tmpIdent env' = ctx.genFresh base env
      in
        Tuple
          { stmts:
              [ JsConst (NonEmptyArray.singleton (Tuple tmpIdent (ctx.codegenExpr env tcoExpr))) ]
          , expr: JsVar (Qualified Nothing tmpIdent)
          }
          env'

isSimpleTco :: TcoExpr -> Boolean
isSimpleTco (TcoExpr _ syn) = case syn of
  Local _ _ -> true
  Lit (LitInt _) -> true
  _ -> false

-- | Fast exact Euclidean integer division when divisor is a known positive constant.
codegenIntDiv :: JsExpr -> TcoExpr -> JsExpr -> JsExpr
codegenIntDiv e1 rhsTco e2 = case rhsTco of
  TcoExpr _ (Lit (LitInt c))
    | c == 0 -> JsInt 0
    | c == 1 -> e1
    | Just shift <- powerOfTwoShift c -> JsBinary JsShr e1 (JsInt shift)
    | c > 0 ->
        JsBinary JsBitOr
          (JsCall (JsProp (JsGlobal "Math") "floor") [ JsArrayVal (JsBinary JsDiv e1 (JsInt c)) ])
          (JsInt 0)
  _ -> JsRuntimeCall RN.intDivHelper [ e1, e2 ]

-- | Exact branchless Euclidean modulo for known positive constants (`1 < c <= 2^31 - 1`).
codegenIntMod :: JsExpr -> TcoExpr -> JsExpr -> JsExpr
codegenIntMod e1 rhsTco e2 = case rhsTco of
  TcoExpr _ (Lit (LitInt c))
    | c == 0 || c == 1 -> JsInt 0
    | Just _ <- powerOfTwoShift c -> JsBinary JsBitAnd e1 (JsInt (c - 1))
    | c > 0 ->
        let
          r = JsGenIdent "$mr"
          rv = JsVar (Qualified Nothing r)
        in
          JsCall
            ( JsArrow []
                [ JsConst
                    ( NonEmptyArray.singleton
                        (Tuple r (JsBinary JsBitOr (JsBinary JsRem e1 (JsInt c)) (JsInt 0)))
                    )
                , JsReturn
                    ( Just
                        ( JsBinary JsBitOr
                            ( JsBinary JsAdd rv
                                (JsBinary JsBitAnd (JsBinary JsShr rv (JsInt 31)) (JsInt c))
                            )
                            (JsInt 0)
                        )
                    )
                ]
            )
            []
  _ -> JsRuntimeCall RN.intModHelper [ e1, e2 ]

powerOfTwoShift :: Int -> Maybe Int
powerOfTwoShift c =
  if c > 1 && Bits.and c (c - 1) == 0 then Just (go 0 c)
  else Nothing
  where
  go acc n
    | n <= 1 = acc
    | otherwise = go (acc + 1) (Bits.zshr n 1)
