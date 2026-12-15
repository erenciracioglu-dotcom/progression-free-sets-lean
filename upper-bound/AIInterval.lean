import AIOdd
import Mathlib.Order.Interval.Finset.Nat
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxRecDepth 16384

lemma log_big {n : ℝ} (h : 100 ≤ n) : 2 ≤ log n := by
  have q : exp (1/2) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans
      (by norm_num)
  rw [le_log_iff_exp_le (by linarith)]
  have t := pow_le_pow_left₀ (exp_pos _).le q 4
  rw [←exp_nat_mul] at t
  norm_num at t
  linarith

lemma choose_a {x : ℝ} (hx : 2 ≤ x) :
    ∃ a : ℝ, 0 < a ∧ (x/(log x)) ^ ((1:ℝ)/4) = 10^138 * a^2 ∧
      (10^450 ≤ a → 10^541 * a^8 * log a < x) := by
  have px : 0 < x := by linarith
  have hl : 1/2 ≤ log x := by
    rw [le_log_iff_exp_le px]
    exact (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).trans (by linarith)
  have lp : 0 < log x := by linarith
  let y := x/(log x)
  have py : 0 < y := div_pos px lp
  let u := y ^ ((1:ℝ)/8)
  have pu : 0 < u := rpow_pos_of_pos py _
  have eq : u^8 = y := by
    dsimp only [u]
    rw [←rpow_mul_natCast py.le]
    norm_num
  let a := u/10^69
  have pa : 0 < a := by dsimp [a]; positivity
  have au : a^8 = y/10^552 := by
    dsimp only [a]
    rw [div_pow,eq]
    norm_num
  have bound : a^8 ≤ x := by
    rw [au]
    have z : y ≤ 16*x := (div_le_iff₀ lp).mpr
      (by linarith only [mul_le_mul_of_nonneg_left hl px.le,px])
    linarith only [z,px]
  have ax : a ≤ x := by
    by_contra! big
    have h := pow_le_pow_right₀ (by linarith : 1 ≤ a) (show 1 ≤ 8 by decide)
    rw [pow_one] at h
    linarith
  refine ⟨a,pa,?_,?_⟩
  · have e : y ^ ((1:ℝ)/4) = u^2 := by
      dsimp only [u]
      rw [←rpow_mul_natCast py.le]
      norm_num
    change y ^ ((1:ℝ)/4) = _
    rw [e]
    dsimp only [a]
    ring
  intro ha
  have b := mul_le_mul_of_nonneg_left (log_le_log pa ax)
    (show 0 ≤ 10^541*a^8 by positivity)
  rw [au] at b ⊢
  have v : y * (log x) = x := div_mul_cancel₀ _ lp.ne'
  refine lt_of_le_of_lt b ?_
  rw [show 10^541*(y/10^552)*(log x) = y*(log x)/10^11 by ring,v]
  linarith only [px]

/-- A three-term progression-free subset of [1,n]. The large absolute constant is
chosen to make the exponent simple. -/
theorem interval (n : ℕ) (hn : 100 ≤ n) (A : Finset ℕ)
    (bd : A ⊆ Icc 1 n) (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+y=z+z → y=z) :
    (A.card:ℝ) ≤ (n:ℝ) * exp (1 - (log (n:ℝ)/(log (log (n:ℝ)))) ^ ((1:ℝ)/4) / 10^1038) := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  obtain ⟨a,pa,eq,lt⟩ := choose_a (log_big hn')
  rw [eq,show 10^138*a^2/10^1038 = a^2/10^900 by ring]
  by_cases ha : 10^450 ≤ a
  · have t : size A < 6 * exp (-(a^2)) * (n:ℝ) := by
      by_contra! den
      have c := interval_raw (by omega : 1 ≤ n) (fun x hx => (mem_Icc.mp (bd hx)).2) h ha den
      exact (lt ha).not_ge c
    have b : 6 ≤ exp 6 := by linarith [add_one_le_exp 6]
    have w := mul_le_mul_of_nonneg_right b (exp_pos (-(a^2))).le
    rw [←exp_add] at w
    have s : 6 + -(a^2) ≤ 1 - a^2/10^900 := by nlinarith only [ha]
    rw [mul_comm (n:ℝ)]
    exact t.le.trans (mul_le_mul_of_nonneg_right (w.trans (exp_le_exp.mpr s)) np.le)
  have u : 1 ≤ exp (1 - a^2/10^900) := one_le_exp_iff.mpr (by nlinarith only [ha,pa])
  apply le_trans _ (le_mul_of_one_le_right np.le u)
  have d := card_le_card bd
  rw [Nat.card_Icc] at d
  exact_mod_cast (by omega : A.card ≤ n)

#check ShiftRoth.Pair.Optimize.Levels.odd_group
#check ShiftRoth.Pair.Optimize.Levels.interval
#print axioms odd_group
#print axioms interval
end ShiftRoth.Pair.Optimize.Levels
