import AJRoots
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import AIInterval
noncomputable section
namespace RankinAP
open Finset
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxRecDepth 16384
open Real Erdos142 Filter

variable {k N : ℕ} {x : ℝ}

def scale (N : ℕ) := log (N:ℝ) ^ ((1:ℝ)/40)
def speed (N : ℕ) := (log (N:ℝ)/log (log (N:ℝ))) ^ ((1:ℝ)/4)

lemma scale_eq (p : 0 < N) : scale N ^ 40 = log (N:ℝ) := by
  have h := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast p)
  unfold scale
  rw [←rpow_mul_natCast h]
  norm_num

lemma speed_ge (e : log (N:ℝ) = x^40) (hx : 10 ≤ x) :
    x^9 ≤ speed N := by
  have xp : 0 < x := by linarith
  have v : 2 ≤ x^40 := by
    linarith only [le_self_pow₀ (show 1 ≤ x by linarith) (by decide : 40 ≠ 0),hx]
  have hp : 0 < log (x^40) := log_pos (by linarith)
  have y : log (x^40) ≤ x^4 := by
    rw [log_pow]
    norm_num
    have a : 40 ≤ x^3 := by linarith only [pow_le_pow_left₀ (by norm_num) hx 3]
    linarith only [log_le_sub_one_of_pos xp,mul_le_mul_of_nonneg_right a xp.le]
  unfold speed
  rw [e]
  have nn := div_nonneg (pow_pos xp 40).le hp.le
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (rpow_nonneg nn _)
  rw [←rpow_mul_natCast nn,show (1:ℝ)/4*((4:ℕ):ℝ) = 1 by norm_num, rpow_one]
  rw [le_div_iff₀ hp]
  exact le_trans (mul_le_mul_of_nonneg_left y (by positivity)) (by apply le_of_eq;ring)

lemma scale_grows : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/40)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma lower17 (p : 0 < N) (len : 17 ≤ k) (e : log (N:ℝ) = x^40) :
    (N:ℝ) ≤ exp (1+556*(18+x^8))*(r k N:ℝ) := by
  have w : log (N:ℝ) ≤ (x^8)^(4+1) := by rw [e,←pow_mul]
  have v := lower (j:=4) (by omega : 2^4 < k) p (by positivity) w
  norm_num [loss] at v
  exact v

lemma upper3 (hn : 100 ≤ N) : (r 3 N:ℝ) ≤ (N:ℝ) * exp (1-speed N/10^1038) := by
  obtain ⟨A,bd,free,eq⟩ := exists_card_eq_r (by decide : 0 < 3) N
  rw [←eq]
  apply ShiftRoth.Pair.Optimize.Levels.interval _ hn _ bd
  intro x hx y hy z hz e
  exact (apFree_three_iff A).mp free (mem_coe.mpr hy) (mem_coe.mpr hz) (mem_coe.mpr hx)
    (by omega)

#print axioms upper3
end RankinAP
