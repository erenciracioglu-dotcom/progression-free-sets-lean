import AJCard
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
noncomputable section
namespace RankinAP
open Finset
open scoped Classical
open Real Erdos142
variable {k j N : ℕ} {x : ℝ}

lemma half_log : 1/2 ≤ log 2 := by
  rw [le_log_iff_exp_le (by norm_num)]
  exact (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).trans (by norm_num)

lemma grid_cover {t : ℕ} (p : 0 < N) (h : log (N:ℝ) ≤ (t:ℝ)^(j+1)) : N ≤ grid t j := by
  have np : 0 < (N:ℝ) := by exact_mod_cast p
  have w : (N:ℝ) ≤ (2:ℝ)^(8*t^(j+1)) := by
    apply (log_le_log_iff np (by positivity)).mp
    rw [log_pow]
    push_cast
    linarith only [h,mul_le_mul_of_nonneg_left half_log (show 0 ≤ (t:ℝ)^(j+1) by positivity),
      show 0 ≤ (t:ℝ)^(j+1) by positivity]
  unfold grid
  exact_mod_cast w

def loss (j : ℕ) := 8+j*(8*(2^j+1)+1)

theorem lower (len : 2^j < k) (p : 0 < N) (nn : 0 ≤ x)
    (ub : log (N:ℝ) ≤ x^(j+1)) :
    (N:ℝ) ≤ exp (1+(loss j:ℝ)*((2:ℝ)^j+2+x))*(r k N:ℝ) := by
  let t := 2^j+1+⌈x⌉₊
  have l : 2^j+1 ≤ t := by unfold t; omega
  have xt : x ≤ (t:ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast
    (show ⌈x⌉₊ ≤ t from Nat.le_add_left _ _))
  have y : (t:ℝ) ≤ (2:ℝ)^j+2+x := by
    unfold t
    push_cast
    linarith only [Nat.ceil_lt_add_one nn]
  have g := grid_cover p (ub.trans (pow_le_pow_left₀ nn xt (j+1)))
  have u : N ≤ 2^(loss j*t+1)*r k N := by
    rw [pow_succ']
    exact rankin len l p g
  have w : (N:ℝ) ≤ (2:ℝ)^(loss j*t+1)*(r k N:ℝ) := by exact_mod_cast u
  apply w.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [←log_le_iff_le_exp (by positivity),log_pow]
  push_cast
  have b : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) (loss j)),
    mul_le_mul_of_nonneg_left b (show 0 ≤ (loss j:ℝ)*t+1 by positivity)]

theorem real_rankin (len : 2^j < k) (p : 0 < N) :
    (N:ℝ) ≤ exp (1+(loss j:ℝ)*((2:ℝ)^j+2+
      log (N:ℝ) ^ ((1:ℝ)/((j:ℝ)+1))))*(r k N:ℝ) := by
  have lp : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast p)
  apply lower len p (rpow_nonneg lp _)
  rw [←rpow_mul_natCast lp]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity),rpow_one]

#print axioms real_rankin
end RankinAP
