import Lake
open System Lake DSL

package «quantumLib»

require "physlib" from git "https://github.com/leanprover-community/physlib.git"
  @ "f7644b690644e549734a8eb5c08b5d13c16c8970"

@[default_target]
lean_lib QuantumLib
