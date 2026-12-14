import Lake
open Lake DSL

package r3UpperBound

-- Mathlib commit used for the verified build (Lean 4.36.0).
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

-- All modules are flat files AE*.lean; building the root builds the whole proof.
@[default_target]
lean_lib AEInterval where
  roots := #[`AEInterval]
