import AIGlobal
import AEEmbed
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem odd_group (h : Odd (Fintype.card G)) (E : Finset G) {a : ℝ} (ha : 10^450 ≤ a)
    (hd : 2*exp (-(a^2)) ≤ size E / (Fintype.card G:ℝ)) :
    (Fintype.card G:ℝ)^2 * exp (-(10^541*a^8*log a)) ≤
      ∑ z ∈ E, ∑ y ∈ E, flag (z+z-y ∈ E) := by
  obtain ⟨e,dbl⟩ := double_odd h
  have sc : Scale (a^2) a := ⟨by linarith only [ha],rfl⟩
  rw [mul_comm]
  have u : size (univ : Finset G) = (Fintype.card G:ℝ) := by simp [size]
  rw [←u] at hd ⊢
  rw [show a^8 = (a^2)^4 by ring]
  exact Paid.neg_bound.mp (supersaturation sc ha dbl hd)

#print axioms odd_group
lemma diagonal_bound (odd : Odd (Fintype.card G)) {X : Finset G} {a : ℝ} (ha : 10^450 ≤ a)
    (den : 2*exp (-(a^2)) ≤ size X / (Fintype.card G:ℝ)) (diag : triples X = size X) :
    (Fintype.card G:ℝ) ≤ exp (10^541*a^8*log a) := by
  have h : exp (-(10^541*a^8*log a))*(Fintype.card G:ℝ)^2 ≤ triples X := by
    rw [mul_comm]
    exact odd_group odd X ha den
  rw [diag] at h
  have b := size_mono (subset_univ X)
  rw [show size (univ : Finset G) = (Fintype.card G:ℝ) by simp [size]] at b
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card G:ℝ) by positivity)
  rw [←sq]
  exact Paid.neg_bound.mpr (h.trans b)

theorem interval_raw {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ} (bd : ∀ x ∈ A, x ≤ n)
    (h : NoThree A) {a : ℝ} (ha : 10^450 ≤ a)
    (den : 6*exp (-(a^2))*(n:ℝ) ≤ size A) :
    log (n:ℝ) ≤ 10^541*a^8*log a := by
  obtain ⟨X,e,d⟩ := embed_interval A bd h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have o : Odd (Fintype.card (ZMod (2*n+1))) := by rw [ZMod.card]; exact ⟨n,rfl⟩
  have t : 2*exp (-(a^2)) ≤ size X / (Fintype.card (ZMod (2*n+1)):ℝ) := by
    rw [e,ZMod.card,le_div_iff₀ (by positivity)]
    push_cast
    linarith only [den,mul_le_mul_of_nonneg_left hn' (exp_pos (-(a^2))).le]
  have z := diagonal_bound o ha t d
  rw [ZMod.card] at z
  push_cast at z
  exact (log_le_iff_le_exp (by linarith : 0 < (n:ℝ))).mpr (by linarith)

#print axioms interval_raw
end ShiftRoth.Pair.Optimize.Levels
