import AIResult
import AGControl
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
variable {L a g : ℝ}
def budget (L : ℝ) := 10^300*L^2
def increment (L : ℝ) := 10^520*L^2

lemma accounting (sc : Scale L a) (ha : 10^450 ≤ a) : Plan L (budget L) := by
  rw [←sc.sq]
  exact ⟨by linarith only [pow_le_pow_left₀ (by norm_num) ha 2],rfl⟩

lemma room (sc : Scale L a) (ha : 10^450 ≤ a) :
    10^530*L^3 ≤ 10^80*(a^12)^9 := by
  have hp := sc.pos
  have big : 10^450 ≤ a^102 := ha.trans (le_self_pow₀ (by linarith) (by decide))
  rw [←sc.sq,show (a^12)^9 = a^102*a^6 by ring]
  linarith only [mul_le_mul_of_nonneg_right big (pow_pos hp 6).le]

lemma num_characters (sc : Scale L a) (ha : 10^450 ≤ a) (hg : 1 ≤ g) (gl : g ≤ L) :
    ∃ m : ℕ, 1 ≤ (m:ℝ) ∧ 10^22*(maxCost L g+2+3) ≤ (m:ℝ) ∧
    (m:ℝ) ≤ increment L * max 1 (g/2) ∧ 100000*(m:ℝ) ≤ 10^80*(a^12)^9 := by
  have h : 1 ≤ L^2*g := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [sc.large])) hg
  unfold maxCost increment
  obtain ⟨m,_,l,r⟩ := ceil_cost (b:=1) (a:=10^22*(10^490*L^2*g+2+3))
    (by norm_num) (by linarith only [h])
  rw [mul_one] at l r
  have t : 0 ≤ L^2 := sq_nonneg _
  refine ⟨m,by linarith only [h,l],l,?_,?_⟩
  · linarith only [r,h,mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (g/2)) t]
  · linarith only [r,h,mul_le_mul_of_nonneg_left gl t,room sc ha]

#print axioms accounting
end ShiftRoth.Pair.Optimize.Levels
