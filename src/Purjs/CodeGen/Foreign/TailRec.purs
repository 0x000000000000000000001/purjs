-- | PBO foreign evaluation semantics for `Control.Monad.Rec.Class` (`tailRec`,
-- | `monadRecEffect`, `monadRecIdentity`, `monadRecEither`, `monadRecMaybe`)
-- | and `Control.Monad.ST.Internal.monadRecST`.
-- |
-- | Rewrites `tailRec` / `tailRecM` calls into `$purjs` loop intrinsics lowered
-- | directly by `Purjs.CodeGen.TailRec` into flat `while (true)` loops without
-- | intermediate `Loop`/`Done`/`Right`/`Just` closure wrappers.
module Purjs.CodeGen.Foreign.TailRec
  ( tailRecSemantics
  ) where

import Prelude

import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import PureScript.Backend.Optimizer.Semantics
  ( BackendSemantics(..)
  , Env
  , ExternSpine(..)
  , evalApp
  , makeLet
  )
import PureScript.Backend.Optimizer.Semantics.Foreign
  ( ForeignEval
  , ForeignSemantics
  , qualified
  )
import PureScript.Backend.Optimizer.Syntax (BackendAccessor(..))

tailRecSemantics :: Array ForeignSemantics
tailRecSemantics =
  [ Tuple (qualified "Control.Monad.ST.Internal" "monadRecST") tailRecMEffect
  , Tuple (qualified "Control.Monad.Rec.Class" "monadRecEffect") tailRecMEffect
  , Tuple (qualified "Control.Monad.Rec.Class" "tailRec") (tailRecPureFn "tailRecPure")
  , Tuple (qualified "Control.Monad.Rec.Class" "monadRecIdentity") (tailRecDictPure "tailRecPure")
  , Tuple (qualified "Control.Monad.Rec.Class" "monadRecEither") (tailRecDictPure "tailRecMEither")
  , Tuple (qualified "Control.Monad.Rec.Class" "monadRecMaybe") (tailRecDictPure "tailRecMMaybe")
  ]

tailRecMEffect :: ForeignEval
tailRecMEffect env _ = case _ of
  [ ExternAccessor (GetProp "tailRecM") ] ->
    Just (SemLam Nothing 0 mkTailRec)
  [ ExternAccessor (GetProp "tailRecM"), ExternApp [ fn ] ] ->
    Just (mkTailRec fn)
  [ ExternAccessor (GetProp "tailRecM"), ExternApp [ fn, init ] ] ->
    Just (evalApp env (mkTailRec fn) [ init ])
  _ ->
    Nothing
  where
  intr = NeutStop (qualified "$purjs" "tailRecMEffect")

  mkTailRec = case _ of
    SemLam ident w body ->
      SemLam Nothing 0 \init ->
        makeLet Nothing init \init' ->
          SemEffectDefer $ evalApp env intr
            [ SemLam ident w (SemEffectDefer <<< body), init' ]
    fn ->
      makeLet Nothing fn \fn' ->
        SemLam Nothing 0 \init ->
          makeLet Nothing init \init' ->
            SemEffectDefer $ evalApp env intr
              [ SemLam Nothing 0 (SemEffectDefer <<< evalApp env fn' <<< pure), init' ]

tailRecDictPure :: String -> ForeignEval
tailRecDictPure intrName env _ = case _ of
  [ ExternAccessor (GetProp "tailRecM") ] ->
    Just (SemLam Nothing 0 (mkPureTailRec env intrName))
  [ ExternAccessor (GetProp "tailRecM"), ExternApp [ fn ] ] ->
    Just (mkPureTailRec env intrName fn)
  [ ExternAccessor (GetProp "tailRecM"), ExternApp [ fn, init ] ] ->
    Just (evalApp env (mkPureTailRec env intrName fn) [ init ])
  _ ->
    Nothing

tailRecPureFn :: String -> ForeignEval
tailRecPureFn intrName env _ = case _ of
  [ ExternApp [ fn ] ] ->
    Just (mkPureTailRec env intrName fn)
  [ ExternApp [ fn, init ] ] ->
    Just (evalApp env (mkPureTailRec env intrName fn) [ init ])
  _ ->
    Nothing

mkPureTailRec :: Env -> String -> BackendSemantics -> BackendSemantics
mkPureTailRec env intrName = case _ of
  SemLam ident w body ->
    SemLam Nothing 0 \init ->
      makeLet Nothing init \init' ->
        evalApp env intr [ SemLam ident w body, init' ]
  fn ->
    makeLet Nothing fn \fn' ->
      SemLam Nothing 0 \init ->
        makeLet Nothing init \init' ->
          evalApp env intr [ fn', init' ]
  where
  intr = NeutStop (qualified "$purjs" intrName)
