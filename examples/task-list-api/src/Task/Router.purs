module Task.Router where

import Task.Types (Route(..))

foreign import eqStr :: String -> String -> Boolean
foreign import parseTaskDoneId :: String -> Int
foreign import parseTaskDeleteId :: String -> Int
foreign import isPositive :: Int -> Boolean

matchRoute :: String -> String -> Route
matchRoute method path =
  if eqStr method "GET" then
    if eqStr path "/health" then Health
    else if eqStr path "/tasks" then ListTasks
    else NotFound
  else if eqStr method "POST" then
    if eqStr path "/tasks" then CreateTask
    else NotFound
  else if eqStr method "PATCH" then
    let
      id = parseTaskDoneId path
    in
      if isPositive id then MarkDone id else NotFound
  else if eqStr method "DELETE" then
    let
      id = parseTaskDeleteId path
    in
      if isPositive id then DeleteTask id else NotFound
  else
    NotFound
