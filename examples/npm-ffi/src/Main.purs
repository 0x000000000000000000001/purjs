module Main where

foreign import data Effect :: Type -> Type

foreign import sha256Prefix :: String -> Int -> String
foreign import extractHost :: String -> String
foreign import log :: String -> Effect Unit
foreign import concat :: String -> String -> String
foreign import bindEff :: forall a b. Effect a -> (a -> Effect b) -> Effect b

main :: Effect Unit
main =
  bindEff (log (concat "sha256(purjs) = " (sha256Prefix "purjs" 16))) \_ ->
    log (concat "host = " (extractHost "https://example.com/docs/purjs"))
