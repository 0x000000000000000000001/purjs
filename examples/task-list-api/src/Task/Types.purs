module Task.Types where

foreign import data Effect :: Type -> Type

data Route
  = Health
  | ListTasks
  | CreateTask
  | MarkDone Int
  | DeleteTask Int
  | NotFound

type Request =
  { method :: String
  , path :: String
  , body :: String
  }

type Response =
  { status :: Int
  , body :: String
  }
