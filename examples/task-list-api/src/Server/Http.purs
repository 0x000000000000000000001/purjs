module Server.Http where

import Task.Types (Effect, Request, Response)

foreign import envOr :: String -> String -> Effect String
foreign import serve :: String -> String -> (Request -> Effect Response) -> Effect Unit
foreign import pureEff :: forall a. a -> Effect a
foreign import bindEff :: forall a b. Effect a -> (a -> Effect b) -> Effect b
