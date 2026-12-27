-- | Canonical JavaScript runtime symbol names emitted by purjs.
module Purjs.RuntimeNames
  ( runtimeModuleFile
  , runtimeNamespace
  , bindingHelper
  , intDivHelper
  , intModHelper
  , failHelper
  , leftClassHelper
  , fromCodePointArrayHelper
  , toCodePointArrayHelper
  , i32SliceToArrayHelper
  , foreignNamespace
  ) where

runtimeModuleFile :: String
runtimeModuleFile = "runtime.js"

runtimeNamespace :: String
runtimeNamespace = "$runtime"

bindingHelper :: String
bindingHelper = "binding"

intDivHelper :: String
intDivHelper = "intDiv"

intModHelper :: String
intModHelper = "intMod"

failHelper :: String
failHelper = "fail"

leftClassHelper :: String
leftClassHelper = "$Left"

fromCodePointArrayHelper :: String
fromCodePointArrayHelper = "fromCodePointArray"

toCodePointArrayHelper :: String
toCodePointArrayHelper = "toCodePointArray"

i32SliceToArrayHelper :: String
i32SliceToArrayHelper = "i32SliceToArray"

foreignNamespace :: String
foreignNamespace = "$foreign"
