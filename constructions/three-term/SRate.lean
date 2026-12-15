import SGrow
import SStart
noncomputable section
namespace DropThree
open Finset Num
variable {η : ℝ} {v : Profile} {S : Sums}

lemma small_start {m n : ℕ} (h : m ≤ 7200000000000) (p : 0 < n) :
    1*m ≤ 7200000000000*n := by omega

lemma seed (he : η ≤ 1/2) (c : TrialOK v S) :
    Below v 1 7200000000000 (tower η 2) := by
  obtain ⟨pl,ph,pf,pg⟩ := second he
  constructor
  · intro A i ha hi
    obtain ⟨a,b⟩ := low_range ha hi
    have u := (c.low_bound _ a b).1
    exact small_start (by omega) (ready_stepL he pl pf A ha i hi)
  · intro A i ha hi hu
    have u := (c.high_bound _ (high_range ha hu)).1
    refine small_start (by omega) (ready_stepH he (by decide) ph hi hu ?_ A ha)
    intro B hb
    have h := high_range hb hu
    omega
  · exact small_start (c.free_bound.1.trans (by decide)) pg
  · exact small_start (Nat.mul_le_mul_left 240000 c.free_bound.2.2.1)
      (ready_free he (by decide) ph)

theorem dominate (he : η ≤ 1/2) (c : TrialOK v S) (n : ℕ) :
    Below v (538150^n) (4^n * 7200000000000) (tower η (n+2)) := by
  induction n with
  | zero => simpa using seed he c
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc]
    exact next_below he c ih

theorem growth (he : η ≤ 1/2) (c : TrialOK v S) (n : ℕ) :
    538150^n ≤ 4^n * 7200000000000 * total η (n+2) := by
  refine le_trans ?_ (dominate he c n).free
  have h := c.free_bound.2.1
  exact Nat.le_mul_of_pos_right _ (by positivity)

#print axioms growth
#check pow_unbounded_of_one_lt
#check exists_pow_lt_of_lt_one
end DropThree

