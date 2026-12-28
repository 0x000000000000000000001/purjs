-- | Single-buffer `STArray String` JS statement and expression emitter.
-- | Avoids quadratic string concatenation and per-node array allocations while
-- | preserving byte-for-byte identical ES2022+ formatting.
module Purjs.Printer.Emit
  ( buildModVarMap
  , printModuleSections
  , printStmtWith
  , module OpsReExport
  ) where

import Prelude

import Control.Monad.ST (ST, run)
import Data.Array as Array
import Data.Array.NonEmpty as NonEmptyArray
import Data.Array.ST (STArray)
import Data.Array.ST as STArray
import Data.Foldable (foldl, for_)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.Tuple (Tuple(..))
import Purjs.JsAst
  ( JsArrayElem
  , JsExpr(..)
  , JsIdent
  , JsObjElem(..)
  , JsStmt(..)
  , JsUnaryOp(..)
  , identToString
  )
import Purjs.JsAst.Names (escapeModuleIdent, escapeProp, escapeString, formatNumber)
import Purjs.Printer.EmitOps
  ( accessProp
  , binPrec
  , binSymbol
  , emitArrayElemWith
  , emitSwitchStmt
  , formatObjKey
  , indentStr
  , intrinsicToExpr
  , needsArrowBodyParens
  , startsWithBrace
  , startsWithMinus
  , startsWithPlus
  , unaryPrefix
  )
import Purjs.Printer.EmitOps (accessProp, formatObjKey, indentStr) as OpsReExport
import Purjs.RuntimeNames as RN
import PureScript.Backend.Optimizer.CoreFn (Ident(..), ModuleName(..), Qualified(..))

type EmitCtx r =
  { buf :: STArray r String
  , modVars :: Map String String
  }

buildModVarMap :: Array ModuleName -> Map String String
buildModVarMap = foldl (\m (ModuleName mn) -> Map.insert mn (escapeModuleIdent mn) m) Map.empty

push :: forall r. EmitCtx r -> String -> ST r Unit
push ctx s = void (STArray.push s ctx.buf)

lookupModVar :: forall r. EmitCtx r -> String -> String
lookupModVar ctx mn = case Map.lookup mn ctx.modVars of
  Just v -> v
  Nothing -> escapeModuleIdent mn

-- | Render a complete ESM module (`header`, `stmts`, `footer`) into one `STArray`
-- | and join once at the end.
printModuleSections
  :: Map String String -> Array String -> Array JsStmt -> Array String -> String
printModuleSections modVars headerLines bodyStmts footerLines = run do
  buf <- STArray.new
  let ctx = { buf, modVars }
  let hasHeader = not (Array.null headerLines)
  let hasBody = not (Array.null bodyStmts)
  let hasFooter = not (Array.null footerLines)
  when hasHeader (emitSep ctx "\n" (push ctx) headerLines)
  when hasBody do
    when hasHeader (push ctx "\n\n")
    emitSep ctx "\n" (emitStmtBuf ctx 0) bodyStmts
  when hasFooter do
    when (hasHeader || hasBody) (push ctx "\n\n")
    emitSep ctx "\n" (push ctx) footerLines
  push ctx "\n"
  arr <- STArray.unsafeFreeze buf
  pure (String.joinWith "" arr)

-- | Render a single statement into one `STArray` buffer using a precomputed module map.
printStmtWith :: Map String String -> Int -> JsStmt -> String
printStmtWith modVars ind stmt = run do
  buf <- STArray.new
  emitStmtBuf { buf, modVars } ind stmt
  arr <- STArray.unsafeFreeze buf
  pure (String.joinWith "" arr)

emitSep :: forall r a. EmitCtx r -> String -> (a -> ST r Unit) -> Array a -> ST r Unit
emitSep ctx sep f xs = go 0
  where
  n = Array.length xs
  go i
    | i >= n = pure unit
    | otherwise = do
        when (i > 0) (push ctx sep)
        for_ (Array.index xs i) f
        go (i + 1)

emitBlock :: forall r. EmitCtx r -> Int -> Array JsStmt -> ST r Unit
emitBlock ctx ind body = do
  push ctx " {\n"
  emitSep ctx "\n" (emitStmtBuf ctx (ind + 2)) body
  push ctx "\n"
  push ctx (indentStr ind)
  push ctx "}"

emitStmtBuf :: forall r. EmitCtx r -> Int -> JsStmt -> ST r Unit
emitStmtBuf ctx ind stmt = do
  push ctx (indentStr ind)
  case stmt of
    JsConst bs -> do
      push ctx "const "
      emitSep ctx ", " (emitConstBind ctx ind) (NonEmptyArray.toArray bs)
      push ctx ";"
    JsLet bs -> do
      push ctx "let "
      emitSep ctx ", " (emitLetBind ctx ind) (NonEmptyArray.toArray bs)
      push ctx ";"
    JsExprStmt e -> do
      let parens = startsWithBrace 0 e
      when parens (push ctx "(")
      emitExprBuf ctx ind 0 e
      when parens (push ctx ")")
      push ctx ";"
    JsReturn Nothing -> push ctx "return;"
    JsReturn (Just e) -> do
      push ctx "return "
      emitExprBuf ctx ind 0 e
      push ctx ";"
    JsIf cond thenStmts elseStmts -> emitIfTail ctx ind cond thenStmts elseStmts
    other -> emitControlStmt ctx ind other

emitConstBind :: forall r. EmitCtx r -> Int -> Tuple JsIdent JsExpr -> ST r Unit
emitConstBind ctx ind (Tuple id e) = do
  push ctx (identToString id)
  push ctx " = "
  emitExprBuf ctx ind 0 e

emitLetBind :: forall r. EmitCtx r -> Int -> Tuple JsIdent (Maybe JsExpr) -> ST r Unit
emitLetBind ctx ind (Tuple id mb) = do
  push ctx (identToString id)
  for_ mb \e -> do
    push ctx " = "
    emitExprBuf ctx ind 0 e

emitControlStmt :: forall r. EmitCtx r -> Int -> JsStmt -> ST r Unit
emitControlStmt ctx ind = case _ of
  JsWhile cond body -> do
    push ctx "while ("
    emitExprBuf ctx ind 0 cond
    push ctx ")"
    emitBlock ctx ind body
  JsFor r -> emitForStmt ctx ind r
  JsForIn r -> do
    push ctx "for (const "
    push ctx (identToString r.keyIdent)
    push ctx " in "
    emitExprBuf ctx ind 0 r.objExpr
    push ctx ")"
    emitBlock ctx ind r.body
  JsContinue -> push ctx "continue;"
  JsBreak -> push ctx "break;"
  JsLabeled label body -> do
    push ctx label
    push ctx ":"
    emitBlock ctx ind body
  JsBreakLabel label -> do
    push ctx "break "
    push ctx label
    push ctx ";"
  JsSwitch scrut cases def ->
    emitSwitchStmt (push ctx) (\i e -> emitExprBuf ctx i 0 e) (emitStmtBuf ctx) (emitBlock ctx) ind
      scrut
      cases
      def
  _ -> pure unit

emitIfTail :: forall r. EmitCtx r -> Int -> JsExpr -> Array JsStmt -> Array JsStmt -> ST r Unit
emitIfTail ctx ind cond thenStmts elseStmts = do
  push ctx "if ("
  emitExprBuf ctx ind 0 cond
  push ctx ")"
  emitBlock ctx ind thenStmts
  if Array.null elseStmts then pure unit
  else case elseStmts of
    [ JsIf c2 t2 e2 ] -> do
      push ctx " else "
      emitIfTail ctx ind c2 t2 e2
    _ -> do
      push ctx " else"
      emitBlock ctx ind elseStmts

emitForStmt
  :: forall r
   . EmitCtx r
  -> Int
  -> { initIdent :: JsIdent
     , initExpr :: JsExpr
     , endIdent :: Maybe (Tuple JsIdent JsExpr)
     , cond :: JsExpr
     , step :: JsExpr
     , body :: Array JsStmt
     }
  -> ST r Unit
emitForStmt ctx ind r = do
  push ctx "for (let "
  push ctx (identToString r.initIdent)
  push ctx " = "
  emitExprBuf ctx ind 0 r.initExpr
  for_ r.endIdent \(Tuple endId endExpr) -> do
    push ctx ", "
    push ctx (identToString endId)
    push ctx " = "
    emitExprBuf ctx ind 0 endExpr
  push ctx "; "
  emitExprBuf ctx ind 0 r.cond
  push ctx "; "
  emitExprBuf ctx ind 0 r.step
  push ctx ")"
  emitBlock ctx ind r.body

emitWrapped :: forall r. EmitCtx r -> Int -> Int -> ST r Unit -> ST r Unit
emitWrapped ctx minPrec actual inner =
  if actual < minPrec then do
    push ctx "("
    inner
    push ctx ")"
  else inner

emitExprBuf :: forall r. EmitCtx r -> Int -> Int -> JsExpr -> ST r Unit
emitExprBuf ctx ind minPrec = case _ of
  JsVar (Qualified Nothing id) -> push ctx (identToString id)
  JsVar (Qualified (Just (ModuleName mn)) id) -> do
    push ctx (lookupModVar ctx mn)
    push ctx "."
    push ctx (identToString id)
  JsForeignVar (Ident raw) -> push ctx (RN.foreignNamespace <> accessProp raw)
  JsRuntimeRef helper -> emitWrapped ctx minPrec 13 do
    push ctx RN.runtimeNamespace
    push ctx "."
    push ctx helper
  JsRuntimeCall helper args -> emitWrapped ctx minPrec 13 do
    push ctx RN.runtimeNamespace
    push ctx "."
    push ctx helper
    push ctx "("
    emitSep ctx ", " (emitExprBuf ctx ind 0) args
    push ctx ")"
  JsGlobal name -> push ctx name
  JsInt n ->
    if n < 0 then emitWrapped ctx minPrec 12 (push ctx (show n))
    else push ctx (show n)
  JsNumber n ->
    let
      s = formatNumber n
    in
      if SCU.take 1 s == "-" then emitWrapped ctx minPrec 12 (push ctx s)
      else push ctx s
  JsString str -> push ctx (escapeString str)
  JsBool true -> push ctx "true"
  JsBool false -> push ctx "false"
  JsNull -> push ctx "null"
  JsUndefined -> push ctx "undefined"
  other -> emitComplexExpr ctx ind minPrec other

emitComplexExpr :: forall r. EmitCtx r -> Int -> Int -> JsExpr -> ST r Unit
emitComplexExpr ctx ind minPrec = case _ of
  JsArray elems -> do
    push ctx "["
    emitSep ctx ", " (emitArrayElem ctx ind) elems
    push ctx "]"
  JsObject elems ->
    if Array.null elems then push ctx "{}"
    else do
      push ctx "{ "
      emitSep ctx ", " (emitObjElem ctx ind) elems
      push ctx " }"
  JsProp obj prop -> emitWrapped ctx minPrec 13 do
    case obj of
      JsInt _ -> emitParenExpr ctx ind obj
      JsNumber _ -> emitParenExpr ctx ind obj
      _ -> emitExprBuf ctx ind 13 obj
    push ctx (accessProp prop)
  JsIndex obj ix -> emitWrapped ctx minPrec 13 do
    emitExprBuf ctx ind 13 obj
    push ctx "["
    emitExprBuf ctx ind 0 ix
    push ctx "]"
  JsCall fn args -> emitWrapped ctx minPrec 13 do
    case fn of
      JsArrow _ _ -> emitParenExpr ctx ind fn
      _ -> emitExprBuf ctx ind 13 fn
    push ctx "("
    emitSep ctx ", " (emitArrayElem ctx ind) args
    push ctx ")"
  JsNew fn args -> emitWrapped ctx minPrec 13 do
    push ctx "new "
    emitExprBuf ctx ind 13 fn
    push ctx "("
    emitSep ctx ", " (emitArrayElem ctx ind) args
    push ctx ")"
  JsArrow params body -> emitArrowExpr ctx ind minPrec params body
  other -> emitOpExpr ctx ind minPrec other

emitParenExpr :: forall r. EmitCtx r -> Int -> JsExpr -> ST r Unit
emitParenExpr ctx ind e = do
  push ctx "("
  emitExprBuf ctx ind 0 e
  push ctx ")"

emitOpExpr :: forall r. EmitCtx r -> Int -> Int -> JsExpr -> ST r Unit
emitOpExpr ctx ind minPrec = case _ of
  JsUnary op e -> emitWrapped ctx minPrec 12 do
    push ctx (unaryPrefix op)
    when ((op == JsNegate && startsWithMinus e) || (op == JsPlus && startsWithPlus e))
      (push ctx " ")
    emitExprBuf ctx ind 12 e
  JsBinary op a b ->
    let
      p = binPrec op
    in
      emitWrapped ctx minPrec p do
        emitExprBuf ctx ind p a
        push ctx " "
        push ctx (binSymbol op)
        push ctx " "
        emitExprBuf ctx ind (p + 1) b
  JsTernary c t f -> emitWrapped ctx minPrec 1 do
    emitExprBuf ctx ind 2 c
    push ctx " ? "
    emitExprBuf ctx ind 1 t
    push ctx " : "
    emitExprBuf ctx ind 1 f
  JsAssign lhs rhs -> emitWrapped ctx minPrec 1 do
    emitExprBuf ctx ind 13 lhs
    push ctx " = "
    emitExprBuf ctx ind 1 rhs
  JsSeq es -> do
    push ctx "("
    emitSep ctx ", " (emitExprBuf ctx ind 1) es
    push ctx ")"
  JsPure e -> do
    push ctx "/*#__PURE__*/ "
    emitExprBuf ctx ind minPrec e
  JsIntrinsic op args -> emitComplexExpr ctx ind minPrec (intrinsicToExpr op args)
  JsComment label e -> do
    emitExprBuf ctx ind minPrec e
    push ctx " /* "
    push ctx label
    push ctx " */"
  _ -> pure unit

emitArrowExpr :: forall r. EmitCtx r -> Int -> Int -> Array JsIdent -> Array JsStmt -> ST r Unit
emitArrowExpr ctx ind minPrec params body = emitWrapped ctx minPrec 1 do
  push ctx "("
  emitSep ctx ", " (\id -> push ctx (identToString id)) params
  push ctx ")"
  case body of
    [ JsReturn (Just e) ] -> do
      push ctx " => "
      let wrap = needsArrowBodyParens e
      when wrap (push ctx "(")
      emitExprBuf ctx ind 1 e
      when wrap (push ctx ")")
    [] -> push ctx " => {}"
    _ -> do
      push ctx " => {\n"
      emitSep ctx "\n" (emitStmtBuf ctx (ind + 2)) body
      push ctx "\n"
      push ctx (indentStr ind)
      push ctx "}"

emitArrayElem :: forall r. EmitCtx r -> Int -> JsArrayElem -> ST r Unit
emitArrayElem ctx = emitArrayElemWith (push ctx) (emitExprBuf ctx)

emitObjElem :: forall r. EmitCtx r -> Int -> JsObjElem -> ST r Unit
emitObjElem ctx ind = case _ of
  JsObjSpread e -> do
    push ctx "..."
    emitExprBuf ctx ind 0 e
  JsObjProp k e -> case e of
    JsVar (Qualified Nothing id)
      | identToString id == k && escapeProp k == Nothing && k /= "__proto__" -> push ctx k
    _ -> do
      push ctx (formatObjKey k)
      push ctx ": "
      emitExprBuf ctx ind 0 e
