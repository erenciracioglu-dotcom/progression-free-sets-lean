import SSumRows
noncomputable section
namespace DropThree
open Finset Num
variable {d x y A q i : ℕ} {η : ℝ}
variable {v : Profile} {S : Sums} {T : Pack (Vec d)}

lemma rate_step {n r t : ℕ} (h : 538150*n ≤ 4*r) (k : x*r ≤ y*t) :
    538150*x*n ≤ 4*y*t := by
  calc
    _ = x*(538150*n) := by ring
    _ ≤ x*(4*r) := Nat.mul_le_mul_left _ h
    _ = 4*(x*r) := by ring
    _ ≤ 4*(y*t) := Nat.mul_le_mul_left _ k
    _ = _ := by ring

theorem next_below (he : η ≤ 1/2) (c : TrialOK v S) (l : Below v x y T) :
    Below (d:=d+1) v (538150*x) (4*y) (step η T) := by
  constructor
  · intro A i ha hi
    obtain ⟨a,b⟩ := low_range ha hi
    have e : loStart (lCut A i) ≤ 60000 := by unfold loStart loEnd; omega
    refine rate_step (c.low_bound _ a b).2 ?_
    exact le_trans (low_count he c.toCorrect l (from_low b).1 e
      (show loEnd (lCut A i) ≤ 120000 from min_le_left _ _))
      (Nat.mul_le_mul_left _ (main_low_row he T ha hi))
  · intro A i ha hi hu
    have b := high_range ha hu
    refine rate_step (c.high_bound _ b).2 ?_
    exact le_trans (high_count c.toCorrect l (from_high b).1 _)
      (Nat.mul_le_mul_left _ (main_high_row he T ha hi hu))
  · exact rate_step (by rw [← mul_assoc]; exact c.free_bound.2.2.2.1) l.free
  · refine rate_step ?_ (aux_count he c.toCorrect l)
    rw [← mul_assoc]
    exact c.free_bound.2.2.2.2

#print axioms next_below
end DropThree

