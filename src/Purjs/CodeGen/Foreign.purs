-- | JavaScript-specific PBO foreign evaluation semantics.
module Purjs.CodeGen.Foreign
  ( jsForeignSemantics
  ) where

import Prelude

import Data.Array.NonEmpty as NonEmptyArray
import Data.Enum (fromEnum)
import Data.Lazy as Lazy
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import PureScript.Backend.Optimizer.CoreFn (Ident, Literal(..), Qualified)
import PureScript.Backend.Optimizer.Semantics
  ( BackendSemantics(..)
  , ExternSpine(..)
  , SemConditional(..)
  , evalAccessor
  , evalApp
  , evalPrimOp
  , liftInt
  , makeEffectBind
  , makeLet
  )
import PureScript.Backend.Optimizer.Semantics.Foreign
  ( ForeignEval
  , ForeignSemantics
  , coreForeignSemantics
  , qualified
  )
import PureScript.Backend.Optimizer.Syntax
  ( BackendAccessor(..)
  , BackendEffect(..)
  , BackendOperator(..)
  , BackendOperator1(..)
  , BackendOperator2(..)
  , BackendOperatorOrd(..)
  )
import PureScript.Backend.Optimizer.Utils (foldr1Array)

-- | Full foreign semantics table for purjs (core PBO semantics + JS semantics).
-- | Note: do not inline ST thaw functions to an unsafe coercion because the
-- | optimizer may treat the result as immutable.
jsForeignSemantics :: Map (Qualified Ident) ForeignEval
jsForeignSemantics = Map.union esSpecificSemantics coreForeignSemantics

esSpecificSemantics :: Map (Qualified Ident) ForeignEval
esSpecificSemantics = Map.fromFoldable
  [ control_monad_st_internal_for
  , control_monad_st_internal_foreach
  , control_monad_st_internal_while
  , control_monad_st_internal_monadRecST
  , control_monad_rec_class_monadRecEffect
  , data_array_indexImpl
  , data_array_st_unsafeFreeze
  , data_bounded_topInt
  , data_bounded_bottomInt
  , data_bounded_topChar
  , data_bounded_bottomChar
  , data_bounded_topNumber
  , data_bounded_bottomNumber
  , data_enum_toCharCode
  , data_show_showCharImpl
  , data_show_showIntImpl
  , data_show_showNumberImpl
  , data_show_showStringImpl
  , data_show_showArrayImpl
  , data_show_generic_intercalate
  , data_unit_unit
  , effect_forE
  , effect_foreachE
  , effect_untilE
  , effect_whileE
  , effect_ref_new
  , effect_ref_read
  , effect_ref_write
  , effect_ref_modifyImpl
  , foreign_object_copyST
  , foreign_object_member
  , foreign_object_st_delete
  , foreign_object_st_poke
  , foreign_object_st_unsafe_unsafeFreeze
  ]

data_array_indexImpl :: ForeignSemantics
data_array_indexImpl = Tuple (qualified "Data.Array" "indexImpl") go
  where
  go env _ = case _ of
    [ ExternUncurriedApp [ just, nothing, arr, ix ] ] ->
      Just $ makeLet Nothing arr \arr' ->
        makeLet Nothing ix \ix' ->
          SemBranch
            ( NonEmptyArray.singleton $ SemConditional
                ( Lazy.defer \_ ->
                    evalPrimOp env $ Op2 OpBooleanAnd
                      (evalPrimOp env (Op2 (OpIntOrd OpGte) ix' (liftInt 0)))
                      ( evalPrimOp env
                          (Op2 (OpIntOrd OpLt) ix' (evalPrimOp env (Op1 OpArrayLength arr')))
                      )
                )
                ( Lazy.defer \_ ->
                    evalApp env just
                      [ evalPrimOp env (Op2 OpArrayIndex arr' ix') ]
                )
            )
            (pure nothing)
    _ ->
      Nothing

data_array_st_unsafeFreeze :: ForeignSemantics
data_array_st_unsafeFreeze = Tuple (qualified "Data.Array.ST" "unsafeFreeze") unsafeSTCoerce

unsafeSTCoerce :: ForeignEval
unsafeSTCoerce _ _ = case _ of
  [ ExternApp [ ref ] ] ->
    Just $ makeLet Nothing ref \nextRef ->
      SemEffectPure nextRef
  _ ->
    Nothing

data_bounded_topInt :: ForeignSemantics
data_bounded_topInt = Tuple (qualified "Data.Bounded" "topInt") \_ _ _ -> Just
  (NeutLit (LitInt top))

data_bounded_bottomInt :: ForeignSemantics
data_bounded_bottomInt = Tuple (qualified "Data.Bounded" "bottomInt") \_ _ _ -> Just
  (NeutLit (LitInt bottom))

data_bounded_topNumber :: ForeignSemantics
data_bounded_topNumber = Tuple (qualified "Data.Bounded" "topNumber") \_ _ _ -> Just
  (NeutLit (LitNumber top))

data_bounded_bottomNumber :: ForeignSemantics
data_bounded_bottomNumber = Tuple (qualified "Data.Bounded" "bottomNumber") \_ _ _ -> Just
  (NeutLit (LitNumber bottom))

data_bounded_topChar :: ForeignSemantics
data_bounded_topChar = Tuple (qualified "Data.Bounded" "topChar") \_ _ _ -> Just
  (NeutLit (LitChar top))

data_bounded_bottomChar :: ForeignSemantics
data_bounded_bottomChar = Tuple (qualified "Data.Bounded" "bottomChar") \_ _ _ -> Just
  (NeutLit (LitChar bottom))

data_enum_toCharCode :: ForeignSemantics
data_enum_toCharCode = Tuple (qualified "Data.Enum" "toCharCode") go
  where
  go _ _ = case _ of
    [ ExternApp [ NeutLit (LitChar c) ] ] ->
      Just (NeutLit (LitInt (fromEnum c)))
    _ ->
      Nothing

data_show_showStringImpl :: ForeignSemantics
data_show_showStringImpl = Tuple (qualified "Data.Show" "showStringImpl") $ showLit case _ of
  NeutLit (LitString n) -> Just n
  _ -> Nothing

data_show_showIntImpl :: ForeignSemantics
data_show_showIntImpl = Tuple (qualified "Data.Show" "showIntImpl") $ showLit case _ of
  NeutLit (LitInt n) -> Just n
  _ -> Nothing

data_show_showNumberImpl :: ForeignSemantics
data_show_showNumberImpl = Tuple (qualified "Data.Show" "showNumberImpl") $ showLit case _ of
  NeutLit (LitNumber n) -> Just n
  _ -> Nothing

data_show_showCharImpl :: ForeignSemantics
data_show_showCharImpl = Tuple (qualified "Data.Show" "showCharImpl") $ showLit case _ of
  NeutLit (LitChar n) -> Just n
  _ -> Nothing

data_show_showArrayImpl :: ForeignSemantics
data_show_showArrayImpl = Tuple (qualified "Data.Show" "showArrayImpl") go
  where
  go env _ = case _ of
    [ ExternApp [ showDict, NeutLit (LitArray arr) ] ] ->
      Just case NonEmptyArray.fromArray arr of
        Nothing ->
          NeutLit (LitString "[]")
        Just nea -> do
          let appendStrings l r = evalPrimOp env (Op2 OpStringAppend l r)
          let showVal val = evalApp env showDict [ val ]
          let
            foldFn next acc = appendStrings (showVal next)
              (appendStrings (NeutLit (LitString ",")) acc)
          appendStrings (NeutLit (LitString "["))
            ( foldr1Array foldFn (\last -> appendStrings (showVal last) (NeutLit (LitString "]")))
                nea
            )
    _ ->
      Nothing

data_unit_unit :: ForeignSemantics
data_unit_unit = Tuple (qualified "Data.Unit" "unit") go
  where
  go _ _ = case _ of
    [] -> Just NeutPrimUndefined
    _ -> Nothing

data_show_generic_intercalate :: ForeignSemantics
data_show_generic_intercalate = Tuple (qualified "Data.Show.Generic" "intercalate") go
  where
  go env _ = case _ of
    [ ExternApp [ NeutLit (LitString sep), NeutLit (LitArray arr) ] ] ->
      Just case NonEmptyArray.fromArray arr of
        Nothing ->
          NeutLit (LitString "")
        Just nea ->
          let
            appendStrings l r = evalPrimOp env (Op2 OpStringAppend l r)
            foldFn next acc =
              appendStrings next (appendStrings (NeutLit (LitString sep)) acc)
          in
            foldr1Array foldFn identity nea
    _ ->
      Nothing

effect_untilE :: ForeignSemantics
effect_untilE = Tuple (qualified "Effect" "untilE") go
  where
  go env qual = case _ of
    [ ExternApp [ f ] ] ->
      Just $
        makeLet Nothing f \f' ->
          SemEffectDefer $ evalApp env (NeutStop qual) [ SemEffectDefer f' ]
    _ ->
      Nothing

-- | Lower `Effect.Ref` operations to PBO `PrimEffect` so non-escaping refs
-- | unbox cleanly into local `let` variables while escaping refs keep the
-- | exact `{ value }` JS representation expected by `Effect.Ref/foreign.js`.
effect_ref_new :: ForeignSemantics
effect_ref_new = Tuple (qualified "Effect.Ref" "_new") go
  where
  go _ _ = case _ of
    [ ExternApp [ val ] ] ->
      Just $ makeLet Nothing val \val' ->
        NeutPrimEffect (EffectRefNew val')
    _ -> Nothing

effect_ref_read :: ForeignSemantics
effect_ref_read = Tuple (qualified "Effect.Ref" "read") go
  where
  go _ _ = case _ of
    [ ExternApp [ ref ] ] ->
      Just $ makeLet Nothing ref \ref' ->
        NeutPrimEffect (EffectRefRead ref')
    _ -> Nothing

effect_ref_write :: ForeignSemantics
effect_ref_write = Tuple (qualified "Effect.Ref" "write") go
  where
  go _ _ = case _ of
    [ ExternApp [ val, ref ] ] ->
      Just $ makeLet Nothing val \val' ->
        makeLet Nothing ref \ref' ->
          makeEffectBind Nothing (NeutPrimEffect (EffectRefWrite ref' val')) \_ ->
            SemEffectPure NeutPrimUndefined
    _ -> Nothing

effect_ref_modifyImpl :: ForeignSemantics
effect_ref_modifyImpl = Tuple (qualified "Effect.Ref" "modifyImpl") go
  where
  go env _ = case _ of
    [ ExternApp [ fn, ref ] ] ->
      Just $ makeLet Nothing fn \fn' ->
        makeLet Nothing ref \ref' ->
          makeEffectBind Nothing (NeutPrimEffect (EffectRefRead ref')) \val ->
            makeLet Nothing (evalApp env fn' [ val ]) \res ->
              makeEffectBind Nothing
                (NeutPrimEffect (EffectRefWrite ref' (evalAccessor env res (GetProp "state"))))
                \_ -> SemEffectPure (evalAccessor env res (GetProp "value"))
    _ -> Nothing

showLit :: forall a. Show a => (BackendSemantics -> Maybe a) -> ForeignEval
showLit match _ _ = case _ of
  [ ExternApp [ sem ] ] | Just val <- match sem ->
    Just (NeutLit (LitString (show val)))
  _ ->
    Nothing

control_monad_st_internal_for :: ForeignSemantics
control_monad_st_internal_for = Tuple (qualified "Control.Monad.ST.Internal" "for") forRangeLoop

control_monad_st_internal_foreach :: ForeignSemantics
control_monad_st_internal_foreach = Tuple (qualified "Control.Monad.ST.Internal" "foreach")
  foreachLoop

control_monad_st_internal_while :: ForeignSemantics
control_monad_st_internal_while = Tuple (qualified "Control.Monad.ST.Internal" "while") whileLoop

control_monad_st_internal_monadRecST :: ForeignSemantics
control_monad_st_internal_monadRecST =
  Tuple (qualified "Control.Monad.ST.Internal" "monadRecST") tailRecMEffect

control_monad_rec_class_monadRecEffect :: ForeignSemantics
control_monad_rec_class_monadRecEffect =
  Tuple (qualified "Control.Monad.Rec.Class" "monadRecEffect") tailRecMEffect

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

effect_forE :: ForeignSemantics
effect_forE = Tuple (qualified "Effect" "forE") forRangeLoop

effect_foreachE :: ForeignSemantics
effect_foreachE = Tuple (qualified "Effect" "foreachE") foreachLoop

effect_whileE :: ForeignSemantics
effect_whileE = Tuple (qualified "Effect" "whileE") whileLoop

foreign_object_copyST :: ForeignSemantics
foreign_object_copyST = Tuple (qualified "Foreign.Object" "_copyST") go
  where
  go env qual = case _ of
    [ ExternApp [ obj ] ] ->
      Just $
        makeLet Nothing obj \nextObj ->
          SemEffectDefer $ evalApp env (NeutStop qual) [ nextObj ]
    _ ->
      Nothing

foreign_object_member :: ForeignSemantics
foreign_object_member = Tuple (qualified "Foreign.Object" "member") go
  where
  go _ qual = case _ of
    [] -> Just (NeutStop qual)
    _ -> Nothing

foreign_object_st_delete :: ForeignSemantics
foreign_object_st_delete = Tuple (qualified "Foreign.Object.ST" "delete") go
  where
  go env qual = case _ of
    [ ExternApp [ a ] ] ->
      Just $
        makeLet Nothing a \a' ->
          SemLam Nothing 0 \b ->
            makeEffectBind Nothing (evalApp env (NeutStop qual) [ a', b ]) \_ ->
              SemEffectPure b
    _ ->
      Nothing

foreign_object_st_poke :: ForeignSemantics
foreign_object_st_poke = Tuple (qualified "Foreign.Object.ST" "poke") go
  where
  go env qual = case _ of
    [ ExternApp [ a, b ] ] ->
      Just $
        makeLet Nothing a \a' ->
          makeLet Nothing b \b' ->
            SemLam Nothing 0 \c ->
              makeEffectBind Nothing (evalApp env (NeutStop qual) [ a', b', c ]) \_ ->
                SemEffectPure c
    _ ->
      Nothing

foreign_object_st_unsafe_unsafeFreeze :: ForeignSemantics
foreign_object_st_unsafe_unsafeFreeze =
  Tuple (qualified "Foreign.Object.ST.Unsafe" "unsafeFreeze") unsafeSTCoerce

forRangeLoop :: ForeignEval
forRangeLoop env qual = case _ of
  [ ExternApp [ a, b, SemLam ident w c ] ] ->
    Just $
      makeLet Nothing a \a' ->
        makeLet Nothing b \b' ->
          SemEffectDefer $ evalApp env (NeutStop qual)
            [ a', b', SemLam ident w (SemEffectDefer <<< c) ]
  [ ExternApp [ a, b, c ] ] ->
    Just $
      makeLet Nothing a \a' ->
        makeLet Nothing b \b' ->
          makeLet Nothing c \c' ->
            SemEffectDefer $ evalApp env (NeutStop qual)
              [ a', b', SemLam Nothing 0 (SemEffectDefer <<< evalApp env c' <<< pure) ]
  _ ->
    Nothing

foreachLoop :: ForeignEval
foreachLoop env qual = case _ of
  [ ExternApp [ a, SemLam ident w b ] ] ->
    Just $ makeLet Nothing a \a' ->
      SemEffectDefer $ evalApp env (NeutStop qual)
        [ a', SemLam ident w (SemEffectDefer <<< b) ]
  [ ExternApp [ a, b ] ] ->
    Just $
      makeLet Nothing a \a' ->
        makeLet Nothing b \b' ->
          SemEffectDefer $ evalApp env (NeutStop qual)
            [ a', SemLam Nothing 0 (SemEffectDefer <<< evalApp env b' <<< pure) ]
  _ ->
    Nothing

whileLoop :: ForeignEval
whileLoop env qual = case _ of
  [ ExternApp [ a, b ] ] ->
    Just $
      makeLet Nothing a \a' ->
        makeLet Nothing b \b' ->
          SemEffectDefer $ evalApp env (NeutStop qual) [ a', SemEffectDefer b' ]
  _ ->
    Nothing
