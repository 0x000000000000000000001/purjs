module Main where

foreign import data Effect :: Type -> Type

data Action = Inc | Dec

foreign import add :: Int -> Int -> Int
foreign import showInt :: Int -> String
foreign import mountCounter :: Int -> (Int -> Action -> Int) -> (Int -> String) -> Action -> Action -> Effect Unit

step :: Int -> Action -> Int
step n action = case action of
  Inc -> add n 1
  Dec -> add n (-1)

main :: Effect Unit
main = mountCounter 0 step showInt Inc Dec
