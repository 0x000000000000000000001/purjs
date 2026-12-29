-- | CoreFn declaration-reference extraction, JS FFI target scanning, and
-- | codegen/stdlib policy tables for `Purjs.Analysis.PurlogDemand`.
module Purjs.Analysis.PurlogDemand.Facts
  ( intrinsicWholeOnReachMods
  , conditionalStdlibHelpers
  , conditionalCodegenTargets
  , extractModuleFacts
  , scanJsFfiTargetMods
  ) where

import Prelude

import Data.Array as Array
import Data.Foldable (foldl)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Newtype (unwrap)
import Data.Set (Set)
import Data.Set as Set
import Data.String as String
import Data.String.CodeUnits as SCU
import Data.String.Pattern (Pattern(..))
import Data.Tuple (Tuple(..))
import Purjs.Foreign.JsFiles (extractForeignModuleRefs)
import PureScript.Backend.Optimizer.CoreFn
  ( Ann
  , Bind(..)
  , Binder(..)
  , Binding(..)
  , CaseAlternative(..)
  , CaseGuard(..)
  , Expr(..)
  , Guard(..)
  , Ident(..)
  , Module(..)
  , ModuleName(..)
  , Prop(..)
  , Qualified(..)
  , ReExport(..)
  )
import Purlog.Demand (DeclRef, ModuleFacts)

-- | Core stdlib/runtime modules whose helpers may be synthesized directly by
-- | `purjs` codegen, TAST passes, or PBO when the module itself becomes reachable.
intrinsicWholeOnReachMods :: Set String
intrinsicWholeOnReachMods = Set.fromFoldable
  [ "Control.Applicative"
  , "Control.Apply"
  , "Control.Bind"
  , "Control.Category"
  , "Control.Monad"
  , "Control.Monad.Rec.Class"
  , "Control.Monad.ST.Internal"
  , "Control.Monad.ST.Ref"
  , "Control.Semigroupoid"
  , "Data.Array.ST"
  , "Data.Array.ST.Partial"
  , "Data.Boolean"
  , "Data.Bounded"
  , "Data.Char"
  , "Data.Either"
  , "Data.Eq"
  , "Data.EuclideanRing"
  , "Data.Function"
  , "Data.Functor"
  , "Data.HeytingAlgebra"
  , "Data.Int"
  , "Data.Int.Bits"
  , "Data.Lazy"
  , "Data.Maybe"
  , "Data.Number"
  , "Data.Ord"
  , "Data.Ordering"
  , "Data.Ring"
  , "Data.Semigroup"
  , "Data.Semiring"
  , "Data.Show"
  , "Data.String.CodeUnits"
  , "Data.String.Common"
  , "Data.Tuple"
  , "Data.Unit"
  , "Effect"
  , "Effect.Aff"
  , "Effect.Exception"
  , "Effect.Ref"
  , "Effect.Uncurried"
  , "Effect.Unsafe"
  , "Partial.Unsafe"
  , "Record.Unsafe"
  , "Record.Unsafe.Union"
  , "Unsafe.Coerce"
  ]

-- | Specific helpers synthesized or referenced by codegen/opt passes when a
-- | larger stdlib module becomes reachable (without disabling pruning of its
-- | other unused bindings).
conditionalStdlibHelpers :: Map String (Array String)
conditionalStdlibHelpers = Map.fromFoldable
  [ Tuple "Data.Enum" [ "charToEnum", "fromEnum", "toEnum", "enumFromTo", "enumInt", "toCharCode" ]
  , Tuple "Data.Foldable"
      [ "foldM", "foldl", "foldr", "foldMap", "foldableArray", "foldlArray", "foldrArray" ]
  , Tuple "Data.FunctorWithIndex" [ "mapWithIndex", "mapWithIndexArray", "functorWithIndexArray" ]
  , Tuple "Data.Traversable" [ "traverse", "sequence", "traverseArrayImpl", "traversableArray" ]
  , Tuple "Data.TraversableWithIndex" [ "traverseWithIndex", "traversableWithIndexArray" ]
  ]

-- | Cross-module targets whose constructors or foreign primitives may be
-- | synthesized by TAST passes (`GenericDeforest`) or `ContractIntrinsics`
-- | whenever the source module is reachable.
conditionalCodegenTargets :: Array { fromMod :: String, toMod :: String }
conditionalCodegenTargets =
  [ { fromMod: "Data.Ord.Generic", toMod: "Data.Ordering" }
  , { fromMod: "Data.Show.Generic", toMod: "Data.Show" }
  , { fromMod: "Data.Int", toMod: "Data.Maybe" }
  , { fromMod: "Data.String.CodeUnits", toMod: "Data.Maybe" }
  , { fromMod: "Data.String.CodePoints", toMod: "Data.Maybe" }
  , { fromMod: "Data.Argonaut.Core", toMod: "Data.Maybe" }
  , { fromMod: "Foreign.Object", toMod: "Data.Maybe" }
  , { fromMod: "Foreign.Object", toMod: "Data.Either" }
  ]

extractModuleFacts :: Module Ann -> ModuleFacts
extractModuleFacts (Module m) =
  let
    selfMod = unwrap m.name
    foreignNames = map unwrap (Array.fromFoldable (Map.keys m.foreign))
    foreignSet = Set.fromFoldable foreignNames
    baseRefs = foldl (addBind selfMod) Map.empty m.decls
    declRefs = foldl (addReExport foreignSet) baseRefs m.reExports
  in
    { name: selfMod
    , exports: map unwrap m.exports
    , foreignNames
    , declRefs
    }

addReExport
  :: Set String -> Map String (Array DeclRef) -> ReExport -> Map String (Array DeclRef)
addReExport foreignSet acc (ReExport (ModuleName reMod) (Ident reIdent)) =
  if Map.member reIdent acc || Set.member reIdent foreignSet then acc
  else Map.insert reIdent [ { mod: reMod, ident: reIdent } ] acc

addBind :: String -> Map String (Array DeclRef) -> Bind Ann -> Map String (Array DeclRef)
addBind selfMod acc = case _ of
  NonRec (Binding _ (Ident nm) expr) ->
    Map.insert nm (Array.fromFoldable (collectExprRefs selfMod Set.empty expr)) acc
  Rec bs ->
    foldl
      ( \m (Binding _ (Ident nm) expr) ->
          Map.insert nm (Array.fromFoldable (collectExprRefs selfMod Set.empty expr)) m
      )
      acc
      bs

collectExprRefs :: String -> Set String -> Expr Ann -> Set DeclRef
collectExprRefs selfMod = go
  where
  go loc = case _ of
    ExprVar _ (Qualified (Just (ModuleName mn)) (Ident id_)) ->
      Set.singleton { mod: mn, ident: id_ }
    ExprVar _ (Qualified Nothing (Ident id_)) ->
      if Set.member id_ loc then Set.empty
      else Set.singleton { mod: selfMod, ident: id_ }
    ExprLit _ lit ->
      foldl (\acc e -> Set.union acc (go loc e)) Set.empty lit
    ExprConstructor _ _ _ _ -> Set.empty
    ExprAccessor _ e _ -> go loc e
    ExprUpdate _ e ps ->
      foldl (\acc (Prop _ v) -> Set.union acc (go loc v)) (go loc e) ps
    ExprAbs _ (Ident p) body -> go (Set.insert p loc) body
    ExprTypeApp _ e _ -> go loc e
    ExprApp _ f x -> Set.union (go loc f) (go loc x)
    ExprLet _ binds body -> collectLetRefs go loc binds body
    ExprCase _ scs alts -> collectCaseRefs selfMod go loc scs alts

collectLetRefs
  :: (Set String -> Expr Ann -> Set DeclRef)
  -> Set String
  -> Array (Bind Ann)
  -> Expr Ann
  -> Set DeclRef
collectLetRefs go loc binds body =
  let
    step st = case _ of
      NonRec (Binding _ (Ident nm) e) ->
        { loc: Set.insert nm st.loc, refs: Set.union st.refs (go st.loc e) }
      Rec bs ->
        let
          recLoc = foldl (\s (Binding _ (Ident nm) _) -> Set.insert nm s) st.loc bs
          recRefs = foldl (\a (Binding _ _ e) -> Set.union a (go recLoc e)) st.refs bs
        in
          { loc: recLoc, refs: recRefs }
    res = foldl step { loc, refs: Set.empty } binds
  in
    Set.union res.refs (go res.loc body)

collectCaseRefs
  :: String
  -> (Set String -> Expr Ann -> Set DeclRef)
  -> Set String
  -> Array (Expr Ann)
  -> Array (CaseAlternative Ann)
  -> Set DeclRef
collectCaseRefs selfMod go loc scs alts =
  let
    scRefs = foldl (\acc s -> Set.union acc (go loc s)) Set.empty scs
  in
    foldl
      ( \acc (CaseAlternative bs g) ->
          let
            bRes = foldl (collectBinder selfMod) { loc, refs: Set.empty } bs
            gRefs = case g of
              Unconditional e -> go bRes.loc e
              Guarded gs -> foldl
                (\a (Guard c e) -> Set.union a (Set.union (go bRes.loc c) (go bRes.loc e)))
                Set.empty
                gs
          in
            Set.unions [ acc, bRes.refs, gRefs ]
      )
      scRefs
      alts

collectBinder
  :: String
  -> { loc :: Set String, refs :: Set DeclRef }
  -> Binder Ann
  -> { loc :: Set String, refs :: Set DeclRef }
collectBinder selfMod st = case _ of
  BinderNull _ -> st
  BinderVar _ (Ident nm) -> st { loc = Set.insert nm st.loc }
  BinderNamed _ (Ident nm) b -> collectBinder selfMod (st { loc = Set.insert nm st.loc }) b
  BinderLit _ lit -> foldl (collectBinder selfMod) st lit
  BinderConstructor _ (Qualified mbTypeMod _) (Qualified mbCtorMod (Ident ctorId)) bs ->
    let
      targetMod = case mbCtorMod of
        Just (ModuleName mn) -> mn
        Nothing -> case mbTypeMod of
          Just (ModuleName mn) -> mn
          Nothing -> selfMod
      refs' = Set.insert { mod: targetMod, ident: ctorId } st.refs
    in
      foldl (collectBinder selfMod) (st { refs = refs' }) bs

-- | Scan a JS FFI source for relative references to sibling PureScript modules
-- | (`../Mod/index.js`, `../Mod/foreign.js`, `./index.js`, or dynamic template
-- | imports of `../${...}/index.js`).
scanJsFfiTargetMods :: Set String -> String -> String -> Array String
scanJsFfiTargetMods knownMods selfMod src
  | String.null src = []
  | String.contains (Pattern "`../") src && String.contains (Pattern "/index.js`") src =
      Array.fromFoldable knownMods
  | otherwise =
      let
        indexRefs = extractForeignModuleRefs src
        foreignRefs = extractRelativeRefs "/foreign.js" src
        selfRef =
          if
            String.contains (Pattern "\"./index.js\"") src
              || String.contains (Pattern "'./index.js'") src then [ selfMod ]
          else []
      in
        Array.nub
          (Array.filter (\m -> Set.member m knownMods) (indexRefs <> foreignRefs <> selfRef))

extractRelativeRefs :: String -> String -> Array String
extractRelativeRefs suffixFile src =
  if not (String.contains (Pattern suffixFile) src) then []
  else scanQuote "\"" <> scanQuote "'"
  where
  scanQuote q =
    let
      prefix = q <> "../"
      suffix = suffixFile <> q
      parts = Array.drop 1 (String.split (Pattern prefix) src)
    in
      Array.mapMaybe
        ( \part -> case String.indexOf (Pattern suffix) part of
            Just idx | idx > 0 ->
              let
                mn = SCU.take idx part
              in
                if String.contains (Pattern "/") mn || String.contains (Pattern "\n") mn then
                  Nothing
                else Just mn
            _ -> Nothing
        )
        parts
