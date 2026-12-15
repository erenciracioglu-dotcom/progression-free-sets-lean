import Lake
open Lake DSL

package erdos142LeanResults

-- Mathlib commit used for the verified builds (Lean 4.36.0).
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

-- Upper bounds for 3-AP-free sets (exponents 2/11, 1/5, 1/4) and the ratio theorem.
-- Building these roots builds every module they depend on.
@[default_target]
lean_lib UpperBound where
  srcDir := "upper-bound"
  roots := #[`AEInterval, `AGInterval, `AHInterval, `AJRatio]

-- The constructions in constructions/ use one native_decide over a compiled certificate;
-- build them with the scripts in those folders (see constructions/README.md).
