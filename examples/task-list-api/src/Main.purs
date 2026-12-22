module Main where

import Server.Http (bindEff, envOr, pureEff, serve)
import Task.Router (matchRoute)
import Task.Store (createTask, deleteTask, listTasks, markTaskDone)
import Task.Types (Effect, Request, Response, Route(..))

handleRequest :: String -> Request -> Effect Response
handleRequest dbPath req = case matchRoute req.method req.path of
  Health -> pureEff { status: 200, body: "{\"status\":\"ok\"}" }
  ListTasks -> listTasks dbPath
  CreateTask -> createTask dbPath req.body
  MarkDone id -> markTaskDone dbPath id
  DeleteTask id -> deleteTask dbPath id
  NotFound -> pureEff { status: 404, body: "{\"error\":\"not found\"}" }

main :: Effect Unit
main =
  bindEff (envOr "HOST" "127.0.0.1") \host ->
    bindEff (envOr "PORT" "8080") \port ->
      bindEff (envOr "DB_PATH" "tasks.json") \dbPath ->
        serve host port (handleRequest dbPath)
