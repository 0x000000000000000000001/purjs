-- | Streaming UTF-16 code-unit loop producer for `Data.String.CodeUnits.toCharArray`
-- | in `Purjs.CodeGen.ArrayLoops`, avoiding intermediate `s.split("")` allocations
-- | and enabling downstream `toCharCode (charAt i s)` -> `s.charCodeAt(i)` fusion.
module Purjs.CodeGen.ArrayLoops.Chars
  ( matchCharsSource
  , buildCharsPipe
  ) where

import Data.Array.NonEmpty as NEA
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsBinaryOp(..)
  , JsExpr(..)
  , JsIdent
  , JsIntrinsicOp(..)
  , JsStmt(..)
  )
import PureScript.Backend.Optimizer.Codegen.Tco (TcoExpr(..))
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))
import PureScript.Backend.Optimizer.Syntax (BackendSyntax(..))

matchCharsSource :: TcoExpr -> Maybe TcoExpr
matchCharsSource (TcoExpr _ syn) = case syn of
  App
    (TcoExpr _ (Var (Qualified (Just (ModuleName "Data.String.CodeUnits")) (Ident "toCharArray"))))
    bs
    | [ s ] <- NEA.toArray bs -> Just s
  _ -> Nothing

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
