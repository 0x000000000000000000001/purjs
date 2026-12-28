-- | Streaming UTF-16 code-unit loop producer for `Data.String.CodeUnits.toCharArray`
-- | in `Purjs.CodeGen.ArrayLoops`, avoiding intermediate `s.split("")` allocations
-- | and enabling downstream `toCharCode (charAt i s)` -> `s.charCodeAt(i)` fusion.
module Purjs.CodeGen.ArrayLoops.Chars
  ( matchCharsSource
  , buildCharsPipe
  , buildBackwardArrPipe
  , emitFromCharArray
  , emitJoinWith
  , emitStringCharAt
  , emitStringIndexOf
  , emitObjUnion
  , isMaybeJustFn
  , isMaybeNothingVal
  , isPrimEqFn
  ) where

import Prelude

import Data.Array as Array
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldl)
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsIntrinsicOp(..)
  , JsStmt(..)
  )
import PureScript.Backend.Optimizer.Codegen.Tco (TcoExpr(..))
import PureScript.Backend.Optimizer.CoreFn (Ident(..), Literal(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Syntax
  ( BackendAccessor(..)
  , BackendOperator(..)
  , BackendOperator2(..)
  , BackendOperatorOrd(..)
  , BackendSyntax(..)
  )

matchCharsSource :: TcoExpr -> Maybe TcoExpr
matchCharsSource (TcoExpr _ syn) = case syn of
  App
    (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.String.CodeUnits")) (Ident "toCharArray"))))
    bs
    | [ s ] <- NEA.toArray bs -> Just s
  _ -> Nothing

-- | Lower `Data.String.CodeUnits.fromCharArray [c0, ..., ck]` on small array
-- | literals directly to `""`, `c0`, or `c0 + c1 + ... + ck` (zero array alloc).
emitFromCharArray :: forall env. (env -> TcoExpr -> JsExpr) -> env -> TcoExpr -> JsExpr
emitFromCharArray codegenExpr env arrTco = case arrTco of
  TcoExpr _ (Lit (LitArray elems)) | Array.length elems <= 32 ->
    concatLitElems "" (map (codegenExpr env) elems)
  _ ->
    JsCall (JsProp (codegenExpr env arrTco) "join") [ JsArrayVal (JsString "") ]

-- | Lower `Data.String.Common.joinWith sep [s0, ..., sk]` on small array
-- | literals with a literal separator directly to `+` concatenation.
emitJoinWith :: forall env. (env -> TcoExpr -> JsExpr) -> env -> TcoExpr -> TcoExpr -> JsExpr
emitJoinWith codegenExpr env sepTco arrTco = case sepTco, arrTco of
  TcoExpr _ (Lit (LitString sep)), TcoExpr _ (Lit (LitArray elems)) | Array.length elems <= 32 ->
    concatLitElems sep (map (codegenExpr env) elems)
  _, _ ->
    JsCall (JsProp (codegenExpr env arrTco) "join") [ JsArrayVal (codegenExpr env sepTco) ]

concatLitElems :: String -> Array JsExpr -> JsExpr
concatLitElems sep elems = case Array.uncons elems of
  Nothing -> JsString ""
  Just { head, tail } ->
    if sep == "" then foldl (JsBinary JsAdd) head tail
    else foldl (\acc e -> JsBinary JsAdd (JsBinary JsAdd acc (JsString sep)) e) head tail

buildBackwardArrPipe
  :: forall env
   . (String -> env -> Tuple JsIdent env)
  -> (env -> TcoExpr -> JsExpr)
  -> env
  -> env
  -> TcoExpr
  -> Tuple { setup :: Array JsStmt, buildLoop :: (env -> JsExpr -> Array JsStmt) -> Array JsStmt }
       env
buildBackwardArrPipe genFresh codegenExpr rootEnv e0 arrTco =
  let
    Tuple arrId e1 = genFresh "arr" e0
    Tuple idxId e2 = genFresh "i" e1
    arrVar = JsVar (Qualified Nothing arrId)
    idxVar = JsVar (Qualified Nothing idxId)
  in
    Tuple
      { setup: [ JsConst (NEA.singleton (Tuple arrId (codegenExpr rootEnv arrTco))) ]
      , buildLoop: \mk ->
          [ JsFor
              { initIdent: idxId
              , initExpr: JsBinary JsSub (JsProp arrVar "length") (JsInt 1)
              , endIdent: Nothing
              , cond: JsBinary JsGte idxVar (JsInt 0)
              , step: JsAssign idxVar (JsBinary JsSub idxVar (JsInt 1))
              , body: mk e2 (JsIndex arrVar idxVar)
              }
          ]
      }
      e2

buildCharsPipe
  :: forall env
   . (String -> env -> Tuple JsIdent env)
  -> (env -> TcoExpr -> JsExpr)
  -> env
  -> TcoExpr
  -> Tuple
       { setup :: Array JsStmt
       , lenExpr :: Maybe JsExpr
       , buildLoop :: (env -> JsExpr -> Maybe JsExpr -> Array JsStmt) -> Array JsStmt
       }
       env
buildCharsPipe genFresh codegenExpr env0 sTco =
  let
    Tuple sId env1 = genFresh "str" env0
    Tuple idxId env2 = genFresh "i" env1
    Tuple lenId env3 = genFresh "len" env2
    sVar = JsVar (Qualified Nothing sId)
    idxVar = JsVar (Qualified Nothing idxId)
    lenVar = JsVar (Qualified Nothing lenId)
    setup =
      [ JsConst (NEA.singleton (Tuple sId (codegenExpr env0 sTco)))
      , JsConst (NEA.singleton (Tuple lenId (JsProp sVar "length")))
      ]
    buildLoop mkBody =
      [ JsFor
          { initIdent: idxId
          , initExpr: JsInt 0
          , endIdent: Nothing
          , cond: JsBinary JsLt idxVar lenVar
          , step: JsAssign idxVar (JsBinary JsAdd idxVar (JsInt 1))
          , body: mkBody env3 (JsIntrinsic JsStrCharAt [ sVar, idxVar ]) (Just idxVar)
          }
      ]
  in
    Tuple { setup, lenExpr: Just lenVar, buildLoop } env3

isMaybeJustFn :: TcoExpr -> Boolean
isMaybeJustFn (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just")) -> true
  _ -> false

isMaybeNothingVal :: TcoExpr -> Boolean
isMaybeNothingVal (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Nothing")) -> true
  _ -> false

emitStringCharAt
  :: forall env
   . { env :: env
     , genFresh :: String -> env -> Tuple JsIdent env
     , codegenExpr :: env -> TcoExpr -> JsExpr
     , ctorJust :: env -> JsExpr -> JsExpr
     , ctorNothing :: JsExpr
     }
  -> TcoExpr
  -> TcoExpr
  -> JsExpr
emitStringCharAt ctx iTco sTco =
  let
    iExpr = ctx.codegenExpr ctx.env iTco
    sExpr = ctx.codegenExpr ctx.env sTco
    mkTern i s = JsTernary
      (JsBinary JsAnd (JsBinary JsGte i (JsInt 0)) (JsBinary JsLt i (JsProp s "length")))
      (ctx.ctorJust ctx.env (JsIntrinsic JsStrCharAt [ s, i ]))
      ctx.ctorNothing
  in
    if isAtom iExpr && isAtom sExpr then mkTern iExpr sExpr
    else
      let
        Tuple iId env1 = ctx.genFresh "ci" ctx.env
        Tuple sId _ = ctx.genFresh "cs" env1
      in
        JsCall
          ( JsArrow []
              [ mkC iId iExpr
              , mkC sId sExpr
              , JsReturn
                  (Just (mkTern (JsVar (Qualified Nothing iId)) (JsVar (Qualified Nothing sId))))
              ]
          )
          []

emitStringIndexOf
  :: forall env
   . { env :: env
     , genFresh :: String -> env -> Tuple JsIdent env
     , codegenExpr :: env -> TcoExpr -> JsExpr
     , ctorJust :: env -> JsExpr -> JsExpr
     , ctorNothing :: JsExpr
     }
  -> TcoExpr
  -> TcoExpr
  -> JsExpr
emitStringIndexOf ctx xTco sTco =
  let
    Tuple ixId _ = ctx.genFresh "ix" ctx.env
    ixVar = JsVar (Qualified Nothing ixId)
    idxCall = JsCall (JsProp (ctx.codegenExpr ctx.env sTco) "indexOf")
      [ JsArrayVal (ctx.codegenExpr ctx.env xTco) ]
  in
    JsCall
      ( JsArrow []
          [ mkC ixId idxCall
          , JsReturn
              ( Just
                  ( JsTernary (JsBinary JsEq ixVar (JsInt (-1))) ctx.ctorNothing
                      (ctx.ctorJust ctx.env ixVar)
                  )
              )
          ]
      )
      []

emitObjUnion
  :: forall env
   . { env :: env
     , genFresh :: String -> env -> Tuple JsIdent env
     , codegenExpr :: env -> TcoExpr -> JsExpr
     }
  -> TcoExpr
  -> TcoExpr
  -> JsExpr
emitObjUnion ctx lTco rTco =
  let
    Tuple lId env1 = ctx.genFresh "ol" ctx.env
    Tuple rId env2 = ctx.genFresh "or" env1
    Tuple resId env3 = ctx.genFresh "res" env2
    Tuple k1Id env4 = ctx.genFresh "k" env3
    Tuple k2Id _ = ctx.genFresh "k" env4
    lVar = JsVar (Qualified Nothing lId)
    rVar = JsVar (Qualified Nothing rId)
    resVar = JsVar (Qualified Nothing resId)
    k1Var = JsVar (Qualified Nothing k1Id)
    k2Var = JsVar (Qualified Nothing k2Id)
    hasOwn o k = JsCall (JsProp (JsGlobal "Object") "hasOwn") [ JsArrayVal o, JsArrayVal k ]
  in
    JsCall
      ( JsArrow []
          [ mkC lId (ctx.codegenExpr ctx.env lTco)
          , mkC rId (ctx.codegenExpr ctx.env rTco)
          , mkC resId (JsObject [])
          , JsForIn
              { keyIdent: k1Id
              , objExpr: rVar
              , body:
                  [ JsIf (hasOwn rVar k1Var)
                      [ JsExprStmt (JsAssign (JsIndex resVar k1Var) (JsIndex rVar k1Var)) ]
                      []
                  ]
              }
          , JsForIn
              { keyIdent: k2Id
              , objExpr: lVar
              , body:
                  [ JsIf (hasOwn lVar k2Var)
                      [ JsExprStmt (JsAssign (JsIndex resVar k2Var) (JsIndex lVar k2Var)) ]
                      []
                  ]
              }
          , JsReturn (Just resVar)
          ]
      )
      []

isAtom :: JsExpr -> Boolean
isAtom = case _ of
  JsVar _ -> true
  JsInt _ -> true
  JsNumber _ -> true
  JsString _ -> true
  JsBool _ -> true
  JsNull -> true
  JsUndefined -> true
  _ -> false

mkC :: JsIdent -> JsExpr -> JsStmt
mkC id e = JsConst (NEA.singleton (Tuple id e))

isPrimEqFn :: TcoExpr -> Boolean
isPrimEqFn (TcoExpr _ syn) = case syn of
  Var (Qualified (Just (ModuleName "Data.Eq")) (Ident name)) ->
    name == "eqIntImpl" || name == "eqNumberImpl" || name == "eqStringImpl"
      || name == "eqCharImpl"
      || name == "eqBooleanImpl"
  Accessor (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Eq")) (Ident name)))) (GetProp "eq") ->
    name == "eqInt" || name == "eqNumber" || name == "eqString"
      || name == "eqChar"
      || name == "eqBoolean"
  Abs args (TcoExpr _ (PrimOp (Op2 op (TcoExpr _ (Local _ l1)) (TcoExpr _ (Local _ l2))))) ->
    case NEA.toArray args of
      [ Tuple _ p1, Tuple _ p2 ] ->
        ((l1 == p1 && l2 == p2) || (l1 == p2 && l2 == p1)) && isOrdEqOp op
      _ -> false
  _ -> false
  where
  isOrdEqOp = case _ of
    OpIntOrd OpEq -> true
    OpNumberOrd OpEq -> true
    OpStringOrd OpEq -> true
    OpCharOrd OpEq -> true
    OpBooleanOrd OpEq -> true
    _ -> false
