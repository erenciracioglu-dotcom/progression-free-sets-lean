import AIStart
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t : ℝ} {W : ℝ → Finset G} {U : Finset G}


structure Opt (A U : Finset G) (W : ℝ → Finset G) (b L D g z s t : ℝ)
    (h : G → ℝ) (P : Finset G) : Prop where
  best : Best A U W b L D g t h P
  pars : Point L D g z s
  val : self h b P = exp z

namespace Opt
variable (o : Opt A U W b L D g z s t h P)
include o

lemma price (p : P.Nonempty) {a : ℝ} (sub : Y ⊆ P) (cost : Paid (size P) (size Y) a)
    (ha : 0 ≤ a) (cap : 2*s*a ≤ D*(1+z)) :
    self h b Y ≤ exp z * exp (2*s*a/D) := by
  have m := o.pars
  have d := m.toPlan.dp
  rw [←exp_add]
  by_cases hY : 1 ≤ self h b Y
  · have k := o.best
    have y := size_pos.mp (cost.pos (size_pos.mpr p))
    have f : Fits A U W b L g t h Y :=
      ⟨k.blend,k.bound,k.gl,k.gu,k.tn,sub.trans k.inU,sub.trans k.inW,y,hY⟩
    have e := k.exactP Y f
    unfold score at e
    rw [o.val,log_exp] at e
    have v : phi g (log (self h b Y)) ≤ phi g z + a/D := by
      apply le_of_mul_le_mul_left _ d
      rw [mul_add,mul_div_cancel₀ _ d.ne']
      linarith only [e,(price_log (size_pos.mpr p) (size_pos.mpr y)).mp cost]
    rw [←log_le_iff_le_exp (by linarith only [hY]),mul_div_assoc]
    exact m.above (div_nonneg ha d.le) (by rw [←mul_div_assoc]; exact (div_le_iff₀ d).mpr (by linarith only [cap])) (log_nonneg hY) v
  · apply (le_of_not_ge hY).trans
    exact one_le_exp_iff.mpr (add_nonneg m.zp.le (div_nonneg
      (mul_nonneg (by linarith only [m.sp]) ha) d.le))

lemma no_growth {K v : ℝ} (lo : 100 ≤ K) (hi : 100*s*K ≤ D*(1+z))
    (ve : 10000*v*D = s*K)
    (sub : Y ⊆ U) (w : Y ⊆ W (t+1)) (growth : Paid (size P) (size Y) (-(K/2)))
    (e : exp (z-9*v) ≤ self h b Y) : False := by
  have m := o.pars
  have d := m.toPlan.dp
  have a := m.sp
  have k := o.best
  have vp : 0 < v := by
    have g0 := mul_pos a (show 0 < K by linarith)
    by_contra! h1
    linarith only [ve,g0,mul_nonpos_of_nonpos_of_nonneg h1 d.le]
  have v1 : 10^6*v ≤ 1+z := by
    apply le_of_mul_le_mul_right _ d
    linarith only [ve,hi]
  have pos : 0 ≤ z-9*v := by linarith only [m.zl,v1]
  have yn := size_pos.mp (growth.pos (size_pos.mpr k.ne))
  have f : Fits A U W b L g (t+1) h Y :=
    ⟨k.blend,k.bound,k.gl,k.gu,by linarith only [k.tn],sub,w,yn,(one_le_exp_iff.mpr pos).trans e⟩
  have wide := k.wide _ _ _ _ f
  unfold score at wide
  rw [o.val,log_exp] at wide
  have up := (price_log (size_pos.mpr k.ne) (size_pos.mpr yn)).mp growth
  have low := m.below (by linarith only [vp] : 0 ≤ 9*v)
    (by linarith only [v1,m.zl,vp]) pos
  have t' : phi g (z-9*v) ≤ phi g (log (self h b Y)) := by
    have r := (le_log_iff_exp_le (by linarith only [f.high])).mpr e
    exact phi_le pos r m.gp
  have a1 : D*(2*(9*v)/s) = 18*K/10000 := by
    rw [←mul_div_assoc,div_eq_iff a.ne']
    linarith only [ve]
  linarith only [a1,wide,up,lo,mul_le_mul_of_nonneg_left t' d.le,mul_le_mul_of_nonneg_left low d.le]

end Opt
#print axioms Opt.no_growth
end ShiftRoth.Pair.Optimize.Levels

