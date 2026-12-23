-- | Contractual SHA-256-verified JS intrinsics for `Data.String.CodePoints`
-- | (zero-allocation UTF-16 `codePointAt` streaming loops preserving exact
-- | surrogate-pair and lone-surrogate semantics) and `Data.Show` primitive
-- | formatters (`showIntImpl`, `showNumberImpl`).
module Purjs.CodeGen.ContractIntrinsics.Strings
  ( StringsCtx
  , buildCodePointsPipe
  , emitCodePointsLength
  , matchCodePointsSource
  , tryCodePointsApp
  , tryShowApp
  ) where

import Prelude

import Data.Array.NonEmpty as NEA
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem(..)
  , JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsStmt(..)
  )
import PureScript.Backend.Optimizer.Codegen.Tco (TcoExpr(..))
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..))

type StringsCtx env =
  { env :: env
  , genFresh :: String -> env -> Tuple JsIdent env
  , codegenExpr :: env -> TcoExpr -> JsExpr
  , ctorJust :: env -> JsExpr -> JsExpr
  , ctorNothing :: JsExpr
  , hoistFn1 ::
      env
      -> String
      -> TcoExpr
      -> Tuple
           { setup :: Array JsStmt
           , call1 :: env -> JsExpr -> { env :: env, prefix :: Array JsStmt, expr :: JsExpr }
           }
           env
  }

-- | Match `Data.String.CodePoints.toCodePointArray s` or
-- | `Data.String.CodePoints._toCodePointArray _ _ s`.
matchCodePointsSource :: TcoExpr -> Maybe TcoExpr
matchCodePointsSource (TcoExpr _ syn) = case syn of
  App (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.String.CodePoints")) (Ident fn)))) bs ->
    case fn, NEA.toArray bs of
      "toCodePointArray", [ s ] -> Just s
      "_toCodePointArray", [ _, _, s ] -> Just s
      _, _ -> Nothing
  _ -> Nothing

-- | Streaming UTF-16 code-point loop producer for `ArrayLoops.buildForwardPipeline`.
buildCodePointsPipe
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
buildCodePointsPipe genFresh codegenExpr env0 sTco =
  let
    Tuple sId env1 = genFresh "cps" env0
    Tuple iId env2 = genFresh "cpi" env1
    Tuple lId env3 = genFresh "cpl" env2
    Tuple cpId env4 = genFresh "cp" env3
    sVar = JsVar (Qualified Nothing sId)
    iVar = JsVar (Qualified Nothing iId)
    lVar = JsVar (Qualified Nothing lId)
    cpVar = JsVar (Qualified Nothing cpId)
    buildLoop mkBody =
      [ JsWhile (JsBinary JsLt iVar lVar)
          ([ mkConst cpId (cpAt sVar iVar), stepCp iVar cpVar ] <> mkBody env4 cpVar Nothing)
      ]
  in
    Tuple
      { setup:
          [ mkConst sId (codegenExpr env0 sTco)
          , JsLet (NEA.singleton (Tuple iId (Just (JsInt 0))))
          , mkConst lId (JsProp sVar "length")
          ]
      , lenExpr: Nothing
      , buildLoop
      }
      env4

tryCodePointsApp :: forall env. StringsCtx env -> String -> Array TcoExpr -> Maybe JsExpr
tryCodePointsApp ctx fn args = case fn, args of
  "length", [ s ] -> Just (emitCodePointsLength ctx.genFresh ctx.codegenExpr ctx.env s)
  "toCodePointArray", [ s ] -> Just (emitToCodePointArray ctx s)
  "_toCodePointArray", [ _, _, s ] -> Just (emitToCodePointArray ctx s)
  "take", [ n, s ] -> Just (emitCodePointsSlice true ctx n s)
  "_take", [ _, n, s ] -> Just (emitCodePointsSlice true ctx n s)
  "drop", [ n, s ] -> Just (emitCodePointsSlice false ctx n s)
  "countPrefix", [ p, s ] -> Just (emitCountPrefix ctx p s)
  "_countPrefix", [ _, _, p, s ] -> Just (emitCountPrefix ctx p s)
  "codePointAt", [ n, s ] -> Just (emitCodePointAt ctx n s)
  "_codePointAt", [ _, justFn, nothingVal, _, n, s ]
    | isMaybeJust justFn && isMaybeNothing nothingVal ->
        Just (emitCodePointAt ctx n s)
  "fromCodePointArray", [ cps ] -> Just (emitFromCodePointArray ctx cps)
  "_fromCodePointArray", [ _, cps ] -> Just (emitFromCodePointArray ctx cps)
  "singleton", [ cp ] -> Just (fromCp [ JsArrayVal (ctx.codegenExpr ctx.env cp) ])
  "_singleton", [ _, cp ] -> Just (fromCp [ JsArrayVal (ctx.codegenExpr ctx.env cp) ])
  "unsafeCodePointAt0", [ s ] -> Just (cpAt (ctx.codegenExpr ctx.env s) (JsInt 0))
  "_unsafeCodePointAt0", [ _, s ] -> Just (cpAt (ctx.codegenExpr ctx.env s) (JsInt 0))
  _, _ -> Nothing

emitCodePointsLength
  :: forall env
   . (String -> env -> Tuple JsIdent env)
  -> (env -> TcoExpr -> JsExpr)
  -> env
  -> TcoExpr
  -> JsExpr
emitCodePointsLength genFresh codegenExpr env0 sTco =
  let
    Tuple sId env1 = genFresh "cps" env0
    Tuple nId env2 = genFresh "cpn" env1
    Tuple iId env3 = genFresh "cpi" env2
    Tuple lId _ = genFresh "cpl" env3
    sVar = JsVar (Qualified Nothing sId)
    nVar = JsVar (Qualified Nothing nId)
    iVar = JsVar (Qualified Nothing iId)
    lVar = JsVar (Qualified Nothing lId)
  in
    JsCall
      ( JsArrow []
          [ mkConst sId (codegenExpr env0 sTco)
          , JsLet (NEA.singleton (Tuple nId (Just (JsInt 0))))
          , JsFor
              { initIdent: iId
              , initExpr: JsInt 0
              , endIdent: Just (Tuple lId (JsProp sVar "length"))
              , cond: JsBinary JsLt iVar lVar
              , step: incInt nVar
              , body: [ stepCp iVar (cpAt sVar iVar) ]
              }
          , JsReturn (Just nVar)
          ]
      )
      []

emitToCodePointArray :: forall env. StringsCtx env -> TcoExpr -> JsExpr
emitToCodePointArray ctx sTco =
  let
    Tuple sId env1 = ctx.genFresh "cps" ctx.env
    Tuple lId env2 = ctx.genFresh "cpl" env1
    Tuple rId env3 = ctx.genFresh "cpr" env2
    Tuple iId env4 = ctx.genFresh "cpi" env3
    Tuple cpId _ = ctx.genFresh "cp" env4
    sVar = JsVar (Qualified Nothing sId)
    lVar = JsVar (Qualified Nothing lId)
    rVar = JsVar (Qualified Nothing rId)
    iVar = JsVar (Qualified Nothing iId)
    cpVar = JsVar (Qualified Nothing cpId)
  in
    JsCall
      ( JsArrow []
          [ mkConst sId (ctx.codegenExpr ctx.env sTco)
          , mkConst lId (JsProp sVar "length")
          , mkConst rId (JsArray [])
          , JsLet (NEA.singleton (Tuple iId (Just (JsInt 0))))
          , JsWhile (JsBinary JsLt iVar lVar)
              [ mkConst cpId (cpAt sVar iVar)
              , JsExprStmt (JsCall (JsProp rVar "push") [ JsArrayVal cpVar ])
              , stepCp iVar cpVar
              ]
          , JsReturn (Just rVar)
          ]
      )
      []

emitCodePointsSlice :: forall env. Boolean -> StringsCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitCodePointsSlice isTake ctx nTco sTco =
  let
    Tuple nId env1 = ctx.genFresh "cpn" ctx.env
    Tuple sId env2 = ctx.genFresh "cps" env1
    Tuple iId env3 = ctx.genFresh "cpi" env2
    Tuple cId env4 = ctx.genFresh "cpc" env3
    Tuple lId _ = ctx.genFresh "cpl" env4
    nVar = JsVar (Qualified Nothing nId)
    sVar = JsVar (Qualified Nothing sId)
    iVar = JsVar (Qualified Nothing iId)
    cVar = JsVar (Qualified Nothing cId)
    lVar = JsVar (Qualified Nothing lId)
    earlyRes = if isTake then JsString "" else sVar
    fullRes = if isTake then sVar else JsString ""
    sliceArgs = if isTake then [ JsArrayVal (JsInt 0), JsArrayVal iVar ] else [ JsArrayVal iVar ]
  in
    JsCall
      ( JsArrow []
          [ mkConst nId (ctx.codegenExpr ctx.env nTco)
          , mkConst sId (ctx.codegenExpr ctx.env sTco)
          , JsIf (JsBinary JsLte nVar (JsInt 0)) [ JsReturn (Just earlyRes) ] []
          , JsLet (NEA.cons' (Tuple iId (Just (JsInt 0))) [ Tuple cId (Just (JsInt 0)) ])
          , mkConst lId (JsProp sVar "length")
          , JsWhile (JsBinary JsAnd (JsBinary JsLt iVar lVar) (JsBinary JsLt cVar nVar))
              [ stepCp iVar (cpAt sVar iVar), JsExprStmt (incInt cVar) ]
          , JsReturn
              ( Just
                  ( JsTernary (JsBinary JsGte iVar lVar) fullRes
                      (JsCall (JsProp sVar "slice") sliceArgs)
                  )
              )
          ]
      )
      []

emitCountPrefix :: forall env. StringsCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitCountPrefix ctx pTco sTco =
  let
    Tuple pHoist env1 = ctx.hoistFn1 ctx.env "cpp" pTco
    Tuple sId env2 = ctx.genFresh "cps" env1
    Tuple iId env3 = ctx.genFresh "cpi" env2
    Tuple lId env4 = ctx.genFresh "cpl" env3
    Tuple cId env5 = ctx.genFresh "cpc" env4
    Tuple cpId env6 = ctx.genFresh "cp" env5
    sVar = JsVar (Qualified Nothing sId)
    iVar = JsVar (Qualified Nothing iId)
    lVar = JsVar (Qualified Nothing lId)
    cVar = JsVar (Qualified Nothing cId)
    cpVar = JsVar (Qualified Nothing cpId)
    ap = pHoist.call1 env6 cpVar
  in
    JsCall
      ( JsArrow []
          ( pHoist.setup
              <>
                [ mkConst sId (ctx.codegenExpr ctx.env sTco)
                , JsLet (NEA.singleton (Tuple cId (Just (JsInt 0))))
                , JsFor
                    { initIdent: iId
                    , initExpr: JsInt 0
                    , endIdent: Just (Tuple lId (JsProp sVar "length"))
                    , cond: JsBinary JsLt iVar lVar
                    , step: incInt cVar
                    , body:
                        [ mkConst cpId (cpAt sVar iVar) ]
                          <> ap.prefix
                          <> [ JsIf ap.expr [ stepCp iVar cpVar ] [ JsReturn (Just cVar) ] ]
                    }
                , JsReturn (Just cVar)
                ]
          )
      )
      []

emitCodePointAt :: forall env. StringsCtx env -> TcoExpr -> TcoExpr -> JsExpr
emitCodePointAt ctx nTco sTco =
  let
    Tuple nId env1 = ctx.genFresh "cpn" ctx.env
    Tuple sId env2 = ctx.genFresh "cps" env1
    Tuple iId env3 = ctx.genFresh "cpi" env2
    Tuple cId env4 = ctx.genFresh "cpc" env3
    Tuple lId env5 = ctx.genFresh "cpl" env4
    Tuple cpId env6 = ctx.genFresh "cp" env5
    nVar = JsVar (Qualified Nothing nId)
    sVar = JsVar (Qualified Nothing sId)
    iVar = JsVar (Qualified Nothing iId)
    cVar = JsVar (Qualified Nothing cId)
    lVar = JsVar (Qualified Nothing lId)
    cpVar = JsVar (Qualified Nothing cpId)
  in
    JsCall
      ( JsArrow []
          [ mkConst nId (ctx.codegenExpr ctx.env nTco)
          , mkConst sId (ctx.codegenExpr ctx.env sTco)
          , JsIf (JsBinary JsLt nVar (JsInt 0)) [ JsReturn (Just ctx.ctorNothing) ] []
          , JsLet (NEA.singleton (Tuple cId (Just (JsInt 0))))
          , JsFor
              { initIdent: iId
              , initExpr: JsInt 0
              , endIdent: Just (Tuple lId (JsProp sVar "length"))
              , cond: JsBinary JsLt iVar lVar
              , step: incInt cVar
              , body:
                  [ mkConst cpId (cpAt sVar iVar)
                  , JsIf (JsBinary JsEq cVar nVar)
                      [ JsReturn (Just (ctx.ctorJust env6 cpVar)) ]
                      []
                  , stepCp iVar cpVar
                  ]
              }
          , JsReturn (Just ctx.ctorNothing)
          ]
      )
      []

emitFromCodePointArray :: forall env. StringsCtx env -> TcoExpr -> JsExpr
emitFromCodePointArray ctx cpsTco =
  let
    Tuple aId env1 = ctx.genFresh "cpa" ctx.env
    Tuple lId env2 = ctx.genFresh "cpl" env1
    Tuple rId env3 = ctx.genFresh "cpr" env2
    Tuple iId _ = ctx.genFresh "cpi" env3
    aVar = JsVar (Qualified Nothing aId)
    lVar = JsVar (Qualified Nothing lId)
    rVar = JsVar (Qualified Nothing rId)
    iVar = JsVar (Qualified Nothing iId)
    chunkCall = fromCp
      [ JsArraySpread
          ( JsCall (JsProp aVar "slice")
              [ JsArrayVal iVar, JsArrayVal (JsBinary JsAdd iVar (JsInt 4096)) ]
          )
      ]
  in
    JsCall
      ( JsArrow []
          [ mkConst aId (ctx.codegenExpr ctx.env cpsTco)
          , mkConst lId (JsProp aVar "length")
          , JsIf (JsBinary JsLt lVar (JsInt 4096))
              [ JsReturn (Just (fromCp [ JsArraySpread aVar ])) ]
              []
          , JsLet (NEA.singleton (Tuple rId (Just (JsString ""))))
          , JsFor
              { initIdent: iId
              , initExpr: JsInt 0
              , endIdent: Nothing
              , cond: JsBinary JsLt iVar lVar
              , step: JsAssign iVar (JsBinary JsAdd iVar (JsInt 4096))
              , body: [ JsExprStmt (JsAssign rVar (JsBinary JsAdd rVar chunkCall)) ]
              }
          , JsReturn (Just rVar)
          ]
      )
      []

tryShowApp :: forall env. StringsCtx env -> String -> Array TcoExpr -> Maybe JsExpr
tryShowApp ctx fn args = case fn, args of
  "showIntImpl", [ n ] ->
    Just (JsBinary JsAdd (JsString "") (ctx.codegenExpr ctx.env n))
  "showNumberImpl", [ n ] ->
    let
      Tuple nId env1 = ctx.genFresh "sn" ctx.env
      Tuple sId _ = ctx.genFresh "ss" env1
      nVar = JsVar (Qualified Nothing nId)
      sVar = JsVar (Qualified Nothing sId)
      isIntInRange = JsBinary JsAnd
        (JsCall (JsProp (JsGlobal "Number") "isInteger") [ JsArrayVal nVar ])
        ( JsBinary JsAnd (JsBinary JsGt nVar (JsNumber (-1.0e21)))
            (JsBinary JsLt nVar (JsNumber 1.0e21))
        )
    in
      Just
        ( JsCall
            ( JsArrow []
                [ mkConst nId (ctx.codegenExpr ctx.env n)
                , mkConst sId (JsBinary JsAdd (JsString "") nVar)
                , JsReturn
                    (Just (JsTernary isIntInRange (JsBinary JsAdd sVar (JsString ".0")) sVar))
                ]
            )
            []
        )
  _, _ -> Nothing

fromCp :: Array JsArrayElem -> JsExpr
fromCp = JsCall (JsProp (JsGlobal "String") "fromCodePoint")

cpAt :: JsExpr -> JsExpr -> JsExpr
cpAt sVar iVar = JsCall (JsProp sVar "codePointAt") [ JsArrayVal iVar ]

incInt :: JsExpr -> JsExpr
incInt v = JsAssign v (JsBinary JsBitOr (JsBinary JsAdd v (JsInt 1)) (JsInt 0))

stepCp :: JsExpr -> JsExpr -> JsStmt
stepCp iVar cpExpr = JsExprStmt
  ( JsAssign iVar
      ( JsBinary JsBitOr
          ( JsBinary JsAdd iVar
              (JsTernary (JsBinary JsGt cpExpr (JsInt 65535)) (JsInt 2) (JsInt 1))
          )
          (JsInt 0)
      )
  )

isMaybeJust :: TcoExpr -> Boolean
isMaybeJust (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Just")))) = true
isMaybeJust _ = false

isMaybeNothing :: TcoExpr -> Boolean
isMaybeNothing (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.Maybe")) (Ident "Nothing")))) =
  true
isMaybeNothing _ = false

mkConst :: JsIdent -> JsExpr -> JsStmt
mkConst id e = JsConst (NEA.singleton (Tuple id e))
