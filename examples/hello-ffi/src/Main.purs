module Main where

foreign import data Effect :: Type -> Type

type Config = { name :: String, version :: Int }

foreign import defaultConfig :: Config
foreign import addInts :: Int -> Int -> Int
foreign import formatConfig :: String -> Config -> String
foreign import formatSum :: Int -> String
foreign import log :: String -> Effect Unit
foreign import bindEff :: forall a b. Effect a -> (a -> Effect b) -> Effect b

main :: Effect Unit
main =
  let
    updated = defaultConfig { name = "purjs-es2022", version = addInts defaultConfig.version 1 }
  in
    bindEff (log (formatConfig "default" defaultConfig)) \_ ->
      bindEff (log (formatConfig "updated" updated)) \_ ->
        log (formatSum (addInts 19 23))
