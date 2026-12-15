import AIPlane
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {L D g z s R J T K v B C c r j : ℝ}

def fee (j v : ℝ) := 10^4*j*(1+1/v)
def charge (C B : ℝ) := 1000*C^2/B

namespace Level
variable (p : Level L D g z s R J T K v B r j)
include p
lemma kp : 0 < K := p.tp.trans_le p.lower
lemma big : 10^160*L ≤ K := by linarith only [p.lower,p.toPlane.tall,p.toPlan.lp]
lemma huge : 10^80 ≤ K := by linarith only [p.big,p.toPlan.ge]
lemma jp' : 0 < j := by linarith only [p.gl']
lemma bign : 10^8 ≤ B := by linarith only [p.bq,p.ro]
lemma bp : 0 < B := by linarith only [p.bign]
lemma bg : 10^30*B ≤ K := by
  linarith only [p.lower,p.bcost,mul_le_mul_of_nonneg_left p.one p.bp.le]

lemma frac : 10^6*v ≤ 1+z := by
  apply le_of_mul_le_mul_right _ p.toPlan.dp
  linarith only [p.ve,p.upper]

lemma vz : 10*v ≤ z := by
  linarith only [p.frac,p.zl]

lemma inv_q : 1+1/v ≤ 10^20*R := by
  rw [←le_sub_iff_add_le',div_le_iff₀ p.vp]
  linarith only [p.vr,mul_le_mul_of_nonneg_left p.within p.vp.le,
    mul_le_mul_of_nonneg_left p.ro p.vp.le,p.vp]

lemma fee_pos : 0 ≤ fee j v :=
  mul_nonneg (by linarith only [p.gl']) (add_nonneg zero_le_one (one_div_nonneg.mpr p.vp.le))

lemma budget_step : 10^20*(fee j v + 10*B)*r ≤ T := by
  have a : (1+1/v)*r ≤ 10^20*R^2 := by
    have n : 0 ≤ r := by linarith only [p.one]
    linarith only [mul_le_mul p.inv_q p.within n (show 0 ≤ 10^20*R by linarith only [p.ro])]
  have b := mul_le_mul a p.gu' p.jp'.le (by positivity)
  unfold fee
  linarith only [p.bcost,p.toPlane.room,b,p.tp]

lemma reserve : fee j v + 10*B ≤ T/10^20 := by
  have h : 0 ≤ fee j v + 10*B := by linarith only [p.fee_pos,p.bp]
  linarith only [mul_le_mul_of_nonneg_left p.one h,p.budget_step]

end Level
#print axioms Level.budget_step
end ShiftRoth.Pair.Optimize.Levels
