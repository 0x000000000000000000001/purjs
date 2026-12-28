-- | Canonical alpha-equivalent structural key for closed pure `NeutralExpr`
-- | arguments, allowing `Purjs.TastPass.StaticSpec.RecSpec` to deduplicate
-- | identical specializations across closed lambda and record arguments.
module Purjs.TastPass.StaticSpec.AlphaKey
  ( alphaExprKey
  ) where

import Prelude

import Control.Monad.State (State, evalState, get, modify_)
import Data.Array as A
import Data.Array.NonEmpty as NEA
import Data.Foldable (foldM)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.Newtype (unwrap)
import Data.Number as Number
import Data.Traversable (sequence, traverse)
import Data.Tuple (Tuple(..))
import Purjs.TastPass.Common.NeutralExpr (Binder, peel)
import PureScript.Backend.Optimizer.CoreFn (Ident, Literal(..), Prop(..), Qualified(..))
import PureScript.Backend.Optimizer.Semantics (NeutralExpr)
import PureScript.Backend.Optimizer.Syntax
  ( BackendAccessor(..)
  , BackendOperator(..)
  , BackendOperator1(..)
  , BackendOperator2(..)
  , BackendOperatorNum(..)
  , BackendOperatorOrd(..)
  , BackendSyntax(..)
  , Level
  , Pair(..)
  )

type KeyM a = State Int (Maybe a)

alphaExprKey :: NeutralExpr -> Maybe String
alphaExprKey expr = evalState (goExpr Map.empty expr) 0

freshIdx :: State Int Int
freshIdx = do
  n <- get
  modify_ (_ + 1)
  pure n

bindOne :: Map Level Int -> Level -> State Int (Tuple (Map Level Int) Int)
bindOne env lvl = do
  idx <- freshIdx
  pure (Tuple (Map.insert lvl idx env) idx)

bindParams :: Map Level Int -> Array Binder -> State Int (Tuple (Map Level Int) (Array Int))
bindParams env0 = foldM step (Tuple env0 [])
  where
  step (Tuple env acc) (Tuple _ lvl) = do
    Tuple env' idx <- bindOne env lvl
    pure (Tuple env' (A.snoc acc idx))

goList :: Map Level Int -> Array NeutralExpr -> KeyM (Array String)
goList env xs = sequence <$> traverse (goExpr env) xs

goExpr :: Map Level Int -> NeutralExpr -> KeyM String
goExpr env expr = case peel expr of
  Var q -> pure (Just ("V(" <> showQual q <> ")"))
  Local _ lvl -> pure (map (\i -> "L" <> show i) (Map.lookup lvl env))
  Lit lit -> goLit env lit
  App fn args -> combine2 "A" <$> goExpr env fn <*> goList env (NEA.toArray args)
  UncurriedApp fn args -> combine2 "UA" <$> goExpr env fn <*> goList env args
  Abs params body -> do
    Tuple env' idxs <- bindParams env (NEA.toArray params)
    mbB <- goExpr env' body
    pure (map (\b -> "F(" <> showIdxs idxs <> "=>" <> b <> ")") mbB)
  UncurriedAbs params body -> do
    Tuple env' idxs <- bindParams env params
    mbB <- goExpr env' body
    pure (map (\b -> "UF(" <> showIdxs idxs <> "=>" <> b <> ")") mbB)
  Accessor target acc -> map (\t -> "X(" <> t <> showAcc acc <> ")") <$> goExpr env target
  Update target props -> combine2 "U" <$> goExpr env target <*> goProps env props
  CtorSaturated q _ _ _ fs ->
    map (\xs -> "CS(" <> showQual q <> "," <> A.intercalate "," xs <> ")")
      <$> goNamedFields env fs
  Let _ lvl val body -> do
    mbV <- goExpr env val
    Tuple env' idx <- bindOne env lvl
    mbB <- goExpr env' body
    pure ((\v b -> "Let(" <> show idx <> "=" <> v <> ";" <> b <> ")") <$> mbV <*> mbB)
  Branch pairs def -> do
    mbPs <- sequence <$> traverse (goPair env) (NEA.toArray pairs)
    mbD <- goExpr env def
    pure ((\ps d -> "Br(" <> A.intercalate ";" ps <> "|" <> d <> ")") <$> mbPs <*> mbD)
  PrimOp op -> goOp env op
  PrimUndefined -> pure (Just "Undef")
  Fail msg -> pure (Just ("Fail(" <> show msg <> ")"))
  _ -> pure Nothing

goLit :: Map Level Int -> Literal NeutralExpr -> KeyM String
goLit env = case _ of
  LitInt n -> pure (Just ("I" <> show n))
  LitNumber n -> pure (Just ("N" <> showNum n))
  LitString s -> pure (Just ("S" <> show s))
  LitChar c -> pure (Just ("C" <> show c))
  LitBoolean b -> pure (Just (if b then "T" else "F"))
  LitArray xs -> map (\ks -> "[" <> A.intercalate "," ks <> "]") <$> goList env xs
  LitRecord ps -> map (\ks -> "{" <> A.intercalate "," ks <> "}") <$> goProps env ps

goProps :: Map Level Int -> Array (Prop NeutralExpr) -> KeyM (Array String)
goProps env ps = sequence <$> traverse
  (\(Prop k v) -> map (\sv -> show k <> ":" <> sv) <$> goExpr env v)
  ps

goNamedFields :: Map Level Int -> Array (Tuple String NeutralExpr) -> KeyM (Array String)
goNamedFields env fs = sequence <$> traverse
  (\(Tuple k v) -> map (\sv -> k <> ":" <> sv) <$> goExpr env v)
  fs

goPair :: Map Level Int -> Pair NeutralExpr -> KeyM String
goPair env (Pair c b) = do
  mbC <- goExpr env c
  mbB <- goExpr env b
  pure ((\sc sb -> sc <> "?" <> sb) <$> mbC <*> mbB)

goOp :: Map Level Int -> BackendOperator NeutralExpr -> KeyM String
goOp env = case _ of
  Op1 op a -> map (\sa -> "O1(" <> showOp1 op <> "," <> sa <> ")") <$> goExpr env a
  Op2 op a b -> do
    mbA <- goExpr env a
    mbB <- goExpr env b
    pure ((\sa sb -> "O2(" <> showOp2 op <> "," <> sa <> "," <> sb <> ")") <$> mbA <*> mbB)

combine2 :: String -> Maybe String -> Maybe (Array String) -> Maybe String
combine2 tag mbH mbAs = (\h as -> tag <> "(" <> h <> ";" <> A.intercalate "," as <> ")") <$> mbH <*>
  mbAs

showIdxs :: Array Int -> String
showIdxs = A.intercalate "," <<< map show

showQual :: Qualified Ident -> String
showQual (Qualified mbM i) = maybe "" (\m -> unwrap m <> ".") mbM <> unwrap i

showNum :: Number -> String
showNum n
  | Number.isNaN n = "NaN"
  | n == 0.0 = if 1.0 / n < 0.0 then "-0" else "0"
  | otherwise = show n

showAcc :: BackendAccessor -> String
showAcc = case _ of
  GetProp p -> ".p:" <> show p
  GetIndex i -> ".i:" <> show i
  GetCtorField q _ _ _ f i -> ".c:" <> showQual q <> ":" <> f <> ":" <> show i

showOp1 :: BackendOperator1 -> String
showOp1 = case _ of
  OpBooleanNot -> "!"
  OpIntBitNot -> "~"
  OpIntNegate -> "-i"
  OpNumberNegate -> "-n"
  OpArrayLength -> "len"
  OpIsTag q -> "tag:" <> showQual q

showOp2 :: BackendOperator2 -> String
showOp2 = case _ of
  OpArrayIndex -> "idx"
  OpBooleanAnd -> "&&"
  OpBooleanOr -> "||"
  OpBooleanOrd o -> "bo" <> showOrd o
  OpCharOrd o -> "co" <> showOrd o
  OpIntBitAnd -> "&"
  OpIntBitOr -> "|"
  OpIntBitShiftLeft -> "<<"
  OpIntBitShiftRight -> ">>"
  OpIntBitXor -> "^"
  OpIntBitZeroFillShiftRight -> ">>>"
  OpIntNum n -> "in" <> showNumOp n
  OpIntOrd o -> "io" <> showOrd o
  OpNumberNum n -> "nn" <> showNumOp n
  OpNumberOrd o -> "no" <> showOrd o
  OpStringAppend -> "++"
  OpStringOrd o -> "so" <> showOrd o

showNumOp :: BackendOperatorNum -> String
showNumOp = case _ of
  OpAdd -> "+"
  OpDivide -> "/"
  OpMultiply -> "*"
  OpSubtract -> "-"
  OpMod -> "%"

showOrd :: BackendOperatorOrd -> String
showOrd = case _ of
  OpEq -> "=="
  OpNotEq -> "!="
  OpGt -> ">"
  OpGte -> ">="
  OpLt -> "<"
  OpLte -> "<="
