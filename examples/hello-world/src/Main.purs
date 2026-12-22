module Main where

foreign import data Effect :: Type -> Type

foreign import log :: String -> Effect Unit
foreign import add :: Int -> Int -> Int
foreign import sub :: Int -> Int -> Int
foreign import eqInt :: Int -> Int -> Boolean
foreign import showInt :: Int -> String
foreign import appendStr :: String -> String -> String
foreign import bindEff :: forall a b. Effect a -> (a -> Effect b) -> Effect b

fib :: Int -> Int -> Int -> Int
fib n a b =
  if eqInt n 0 then a
  else fib (sub n 1) b (add a b)

main :: Effect Unit
main =
  bindEff (log "Hello from purjs!") \_ ->
    log (appendStr "fib(35) = " (showInt (fib 35 0 1)))
