-- | Reachability selection from target main modules.
module Main.Selection
  ( selectTargetMains
  , selectModules
  ) where

import Prelude

import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl)
import Data.List (List(..))
import Data.List as List
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Newtype (unwrap)
import Data.Set (Set)
import Data.Set as Set
import PureScript.Backend.Optimizer.CoreFn (Ann, Ident(..), Module(..), importName)

exportsMain :: Module Ann -> Boolean
exportsMain (Module m) =
  Array.elem (Ident "main") m.exports

selectTargetMains :: Maybe String -> Array (Module Ann) -> Either String (Array String)
selectTargetMains mbMain modules = case mbMain of
  Just target ->
    case Array.find (\(Module m) -> unwrap m.name == target) modules of
      Nothing -> Left ("Module not found: " <> target)
      Just mod
        | exportsMain mod -> Right [ target ]
        | otherwise -> Left ("Module " <> target <> " does not export `main`")
  Nothing ->
    Right
      ( Array.mapMaybe
          (\(Module m) -> if exportsMain (Module m) then Just (unwrap m.name) else Nothing)
          modules
      )

selectModules :: Map String (Array String) -> Array String -> List (Module Ann) -> List (Module Ann)
selectModules extraDeps targetMains modules
  | Array.null targetMains = modules
  | otherwise =
      let
        depMap :: Map String (Array String)
        depMap = foldl
          ( \acc (Module m) ->
              let
                mn = unwrap m.name
                psDeps = map (unwrap <<< importName) m.imports
                ffiDeps = case Map.lookup mn extraDeps of
                  Nothing -> []
                  Just xs -> xs
              in
                Map.insert mn (psDeps <> ffiDeps) acc
          )
          Map.empty
          modules
        keep = collectReachable depMap Set.empty (List.fromFoldable targetMains)
      in
        List.filter (\(Module m) -> Set.member (unwrap m.name) keep) modules

collectReachable :: Map String (Array String) -> Set String -> List String -> Set String
collectReachable depMap = go
  where
  go visited = case _ of
    Nil -> visited
    Cons cur rest ->
      if Set.member cur visited then go visited rest
      else
        let
          visited' = Set.insert cur visited
          next = case Map.lookup cur depMap of
            Nothing -> rest
            Just ds -> foldl (\q d -> if Set.member d visited' then q else Cons d q) rest ds
        in
          go visited' next
