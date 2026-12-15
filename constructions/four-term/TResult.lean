import TBlock
import TNative
namespace DropFour
open Num

theorem numerical : TrialOK (trial 26) (fast (mkPrefix (trial 26))) :=
  valid test_true
theorem blocks : Supply := supply numerical

#print Supply
#print axioms numerical
#print axioms blocks
end DropFour
