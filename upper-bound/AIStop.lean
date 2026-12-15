import AIMath
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
def idx (i : ℕ) : ℝ := (10^16:ℝ)^i

lemma idx_one (i : ℕ) : 1 ≤ idx i := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10^16)
lemma idx_p (i : ℕ) : 0 < idx i := by linarith only [idx_one i]
lemma idx_zero : idx 0 = 1 := by simp [idx]
lemma idx_step (i : ℕ) : idx (i+1) = idx i * 10^16 := pow_succ _ _
lemma idx_mono {i j : ℕ} (le : i ≤ j) : idx i ≤ idx j :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10^16) le

set_option maxRecDepth 4096
variable {L s : ℝ}
theorem stopping (f : ℕ → ℝ) (lo : ∀ i, 1 ≤ f i) (hi : ∀ i, f i ≤ L)
    (c : s ≤ 10 * f 0) :
    ∃ n, s * idx (n+1)^4 ≤ 10*(10^64*f n) ∧
      ∀ i ≤ n+1, f i * idx (n+1) ≤ 10^64*f n * idx i := by
  have ex : ∃ n, f (n+1) ≤ 10^64*f n := by
    by_contra! bad
    have h : ∀ n : ℕ, (n:ℝ) ≤ f n := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero]; linarith only [lo 0]
      | succ n ih =>
        push_cast
        linarith only [ih,lo n,bad n]
    obtain ⟨n,t⟩ := exists_nat_gt L
    linarith only [h n,hi n,t]
  obtain ⟨n,ok,prev⟩ : ∃ n, f (n+1) ≤ 10^64*f n ∧ ∀ i < n, ¬f (i+1) ≤ 10^64*f i :=
    ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min ex h⟩
  have step (i : ℕ) (l : i < n) : 10^64*f i < f (i+1) :=
    lt_of_not_ge (prev i l)
  have upper : ∀ i ≤ n, s * idx i^4 ≤ 10*f i := by
    intro i
    induction i with
    | zero => intro; rw [idx_zero]; simpa using c
    | succ i ih =>
      intro k
      rw [idx_step]
      linarith only [ih (by omega),step i k]
  refine ⟨n,?_,?_⟩
  · rw [idx_step]
    linarith only [upper n le_rfl]
  intro i k
  rcases k.eq_or_lt with e|l
  · subst i
    exact mul_le_mul_of_nonneg_right ok (idx_p _).le
  have aux : ∀ j : ℕ, i ≤ j → j ≤ n → f i * idx j ≤ f j * idx i := by
    intro j u
    induction j, u using Nat.le_induction with
    | base => intro; exact le_rfl
    | succ j ij ih =>
      intro v
      rw [idx_step]
      have m : 10^16 * f j ≤ f (j+1) := by linarith only [step j v,lo j]
      linarith only [ih (by omega),mul_le_mul_of_nonneg_right m (idx_p i).le]
  rw [idx_step]
  linarith only [aux n (by omega) le_rfl,mul_pos (show 0 < f n by linarith only [lo n]) (idx_p i)]

#print axioms stopping
end ShiftRoth.Pair.Optimize.Levels
