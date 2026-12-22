module Task.Store where

import Task.Types (Effect, Response)

foreign import listTasks :: String -> Effect Response
foreign import createTask :: String -> String -> Effect Response
foreign import markTaskDone :: String -> Int -> Effect Response
foreign import deleteTask :: String -> Int -> Effect Response
