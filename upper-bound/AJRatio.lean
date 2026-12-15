import AJRates
noncomputable section
namespace RankinAP
open Finset
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxRecDepth 16384
open Real Erdos142 Filter

variable {k N : ℕ}

lemma balance (big : 10^1050 ≤ scale N) (pos : 0 < N) :
    speed N/10^1039 + (1-speed N/10^1038) + (1+556*(18+scale N^8)) ≤ 0 ∧
    scale N ≤ speed N/10^1039 := by
  have h : 10 ≤ scale N := by linarith only [big]
  have a := speed_ge (scale_eq pos).symm h
  have i := mul_le_mul_of_nonneg_right big (show 0 ≤ scale N^8 by positivity)
  have j := le_self_pow₀ (show 1 ≤ scale N by linarith) (by decide : 8 ≠ 0)
  constructor <;> linarith only [h,a,i,j]

/-- Uniform separation of the two extremal sizes, with an explicit threshold. -/
theorem gap (p : 100 ≤ N) (len : 17 ≤ k) (big : 10^1050 ≤ scale N) :
    exp (speed N/10^1039) * (r 3 N:ℝ) ≤ (r k N:ℝ) := by
  have hp : 0 < N := by omega
  have lower := lower17 hp len (scale_eq hp).symm
  have up := upper3 p
  rw [mul_comm] at up
  apply le_trans (mul_le_mul_of_nonneg_left up (exp_pos _).le)
  rw [←mul_assoc,←exp_add]
  apply le_trans (mul_le_mul_of_nonneg_left lower (exp_pos _).le)
  rw [←mul_assoc,←exp_add]
  exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (balance big hp).1)

theorem gap_eventually :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 17 ≤ k →
      exp (speed N/10^1039) * (r 3 N:ℝ) ≤ (r k N:ℝ) := by
  filter_upwards [eventually_ge_atTop 100,scale_grows.eventually (eventually_ge_atTop (10^1050))]
    with N hn hx k len
  exact gap hn len hx

/-- The length can vary with the interval. -/
theorem ratio (f : ℕ → ℕ) (hk : ∀ᶠ N in atTop, 17 ≤ f N) :
    Tendsto (fun N => (r 3 N:ℝ)/(r (f N) N:ℝ)) atTop (nhds 0) := by
  have high : ∀ᶠ N in atTop, (r 3 N:ℝ)/(r (f N) N:ℝ) ≤ (scale N)⁻¹ := by
    filter_upwards [eventually_ge_atTop 100,hk,
      scale_grows.eventually (eventually_ge_atTop (10^1050))] with N hn len big
    have hp : 0 < N := by omega
    have a := (balance big hp).2
    have b := gap hn len big
    have ps : 0 < scale N := by linarith only [big]
    have e : scale N ≤ exp (speed N/10^1039) := by
      linarith only [a,add_one_le_exp (speed N/10^1039)]
    have pr : 0 < (r (f N) N:ℝ) := by
      have u := lower17 hp len (scale_eq hp).symm
      by_contra! no
      exact (not_le.mpr (show 0 < (N:ℝ) by exact_mod_cast hp))
        (u.trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le no))
    rw [←one_div,div_le_div_iff₀ pr ps,one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right e (by positivity)).trans b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp scale_grows) (Eventually.of_forall (fun _ => by positivity)) high

theorem fixed (hk : 17 ≤ k) :
    Tendsto (fun N => (r 3 N:ℝ)/(r k N:ℝ)) atTop (nhds 0) :=
  ratio (fun _ => k) (Eventually.of_forall fun _ => hk)

#check RankinAP.real_rankin
#check RankinAP.gap
#check RankinAP.ratio
#print axioms real_rankin
#print axioms ShiftRoth.Pair.Optimize.Levels.odd_group
#print axioms ShiftRoth.Pair.Optimize.Levels.interval
#print axioms gap
#print axioms gap_eventually
#print axioms ratio
#print axioms fixed
end RankinAP
