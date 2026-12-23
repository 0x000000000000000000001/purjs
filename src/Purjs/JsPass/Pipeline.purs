-- | Orchestrated JS AST optimization pipeline (`Purjs.JsPass`).
-- | Runs before import/runtime usage collection so eliminated runtime helpers
-- | (e.g. dead `$runtime.fail()`, deforested `Data.Maybe` / `Data.Ord` / `Step`)
-- | are pruned from module imports automatically.
module Purjs.JsPass.Pipeline
  ( optimizeDecls
  ) where

import Prelude

import Purjs.JsAst (JsStmt)
import Purjs.JsPass.CtorRewrap as CtorRewrap
import Purjs.JsPass.DeadLocal as DeadLocal
import Purjs.JsPass.EitherUnbox as EitherUnbox
import Purjs.JsPass.IifeSimplify as IifeSimplify
import Purjs.JsPass.LoopClean as LoopClean
import Purjs.JsPass.MaybeDeforest as MaybeDeforest
import Purjs.JsPass.OrdDeforest as OrdDeforest
import Purjs.JsPass.ProductDeforest as ProductDeforest
import Purjs.JsPass.ScalarInduction as ScalarInduction
import Purjs.JsPass.TcoRecordOpt as TcoRecordOpt

optimizeDecls :: Array JsStmt -> Array JsStmt
optimizeDecls =
  LoopClean.run
    <<< DeadLocal.run
    <<< IifeSimplify.run
    <<< ProductDeforest.run
    <<< IifeSimplify.run
    <<< MaybeDeforest.run
    <<< CtorRewrap.run
    <<< EitherUnbox.run
    <<< CtorRewrap.run
    <<< LoopClean.run
    <<< ScalarInduction.run
    <<< TcoRecordOpt.run
    <<< DeadLocal.run
    <<< IifeSimplify.run
    <<< ProductDeforest.run
    <<< OrdDeforest.run
    <<< MaybeDeforest.run
    <<< IifeSimplify.run
    <<< MaybeDeforest.run
    <<< IifeSimplify.run
    <<< LoopClean.run
    <<< DeadLocal.run
