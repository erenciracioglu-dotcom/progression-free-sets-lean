import AIChoose
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t r j : ℝ} {W : ℝ → Finset G} {U Q X V : Finset G}

lemma keep_log (pr : 1 ≤ r) (z : ℝ) :
    exp (z-1/10^6) ≤ exp z * (1-1/(10^20*r)) := by
  have a : 0 < r := by linarith
  have d : 1/(10^20*r) ≤ 1/10^20 := (div_le_iff₀ (by positivity)).mpr (by linarith only [pr])
  rw [exp_sub,div_le_iff₀ (exp_pos _),mul_assoc]
  apply le_mul_of_one_le_right (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (1/10^6)) (by linarith))
  linarith

lemma choice_cap (o : Opt A U W b L D g z s t h P) (pr : 1 ≤ r)
    (a : Choice h P b z r j) (jl : j ≤ L) : s ≤ 10*j := by
  obtain ⟨V,⟨vn,hv⟩,cap⟩ := a.witness
  have u := o.pars
  have gp := u.gp
  have sp := u.sp
  have dp := u.toPlan.dp
  let y := z-1/10^6
  have yp : 1/1000 ≤ y := by unfold y; linarith only [u.zl]
  have yn : 0 < y := by linarith
  have l : exp y ≤ self (smooth h V) b P := (keep_log pr z).trans hv
  have c : Fits A U W b L j t (smooth h V) P :=
    ⟨o.best.blend.smooth vn,cap,a.jl,jl,o.best.tn,o.best.inU,o.best.inW,o.best.ne,
       (one_le_exp_iff.mpr yn.le).trans l⟩
  have h1 := o.best.wide _ _ _ _ c
  unfold score at h1
  rw [o.val,log_exp] at h1
  have jp : 0 < j := by linarith only [a.jl]
  have v := phi_le yn.le ((le_log_iff_exp_le ((exp_pos _).trans_le l)).mpr l) jp
  have step : D*(phi j y - phi g z) ≤ 1 := by
    linarith only [h1,mul_le_mul_of_nonneg_left v dp.le]
  have w : phi g z - phi g y ≤ 2*(1/10^6)/s :=
    u.below (by norm_num) (by linarith only [u.zl]) yn.le
  have p : s*(phi g z - phi g y) ≤ 2*(1/10^6) := by
    linarith only [(le_div_iff₀ sp).mp w]
  have n : s*(phi j y - phi g z) ≤ 1/10^6 := by
    apply le_of_mul_le_mul_left _ dp
    linarith only [mul_le_mul_of_nonneg_left step sp.le,u.toPlan.room,u.sl,u.toPlan.lp]
  have b1 : s*(y/g) ≤ y := by
    rw [←mul_div_assoc,div_le_iff₀ gp]
    linarith only [mul_le_mul_of_nonneg_right u.sg yn.le]
  have b2 : s*(y/j) ≤ 10*y := by
    unfold phi at n p
    linarith only [p,n,b1,yp]
  rw [←mul_div_assoc,div_le_iff₀ jp] at b2
  exact le_of_mul_le_mul_right (by linarith only [b2]) yn

#print axioms choice_cap
end ShiftRoth.Pair.Optimize.Levels
