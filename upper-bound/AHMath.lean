import AFBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical

structure Plan (L q D : ℝ) : Prop where
  large : 10^160 ≤ L
  one : 1 ≤ q
  small : 10^8*q ≤ L
  cube : q^3 ≤ L
  logL : log L ≤ 2*q
  budget : D = 10^80*L^2

variable {L q D z g s : ℝ}

lemma Plan.lp (c : Plan L q D) : 0 < L := by linarith only [c.large]
lemma Plan.qp (c : Plan L q D) : 0 < q := by linarith only [c.one]
lemma Plan.dp (c : Plan L q D) : 0 < D := by rw [c.budget]; have := c.lp; positivity
lemma Plan.room (c : Plan L q D) : 10^80*L ≤ D := by
  rw [c.budget]
  nlinarith only [c.large,c.lp]
lemma Plan.qL (c : Plan L q D) : q ≤ L := by linarith only [c.small,c.qp]

def phi (L q z : ℝ) := log (1+z) + q/L*z

structure Point (L q D g z s : ℝ) : Prop extends Plan L q D where
  gl : 1 ≤ g
  gu : g ≤ L
  zl : 15/1000 ≤ z
  zu : z ≤ g
  sp : 0 < s
  slope : s*(1/(1+z)+q/L) = 1

lemma Point.zp (u : Point L q D g z s) : 0 < z := by linarith only [u.zl]
lemma Point.gp (u : Point L q D g z s) : 0 < g := by linarith only [u.gl]

lemma Point.lo (u : Point L q D g z s) : 1/2 ≤ s := by
  have e : 1/(1+z) + q/L ≤ 2 := by
    have a : 1/(1+z) ≤ 1 := (div_le_iff₀ (by linarith [u.zp])).mpr (by linarith [u.zp])
    have b := div_le_one_of_le₀ u.toPlan.qL u.toPlan.lp.le
    linarith
  linarith only [mul_le_mul_of_nonneg_left e u.sp.le,u.slope]

lemma Point.hi (u : Point L q D g z s) : s ≤ 1+z := by
  have w : s*(1/(1+z)) ≤ 1 := by
    have t := mul_nonneg u.sp.le (div_nonneg u.toPlan.qp.le u.toPlan.lp.le)
    linarith only [t,u.slope]
  rwa [←mul_div_assoc,mul_one,div_le_iff₀ (by linarith [u.zp]),one_mul] at w

lemma Point.sg (u : Point L q D g z s) : s ≤ 2*g := by
  linarith only [u.hi,u.gl,u.zu]

lemma Point.sq (u : Point L q D g z s) : s*q ≤ L := by
  have w : s*(q/L) ≤ 1 := by
    have t := mul_nonneg u.sp.le (div_nonneg (show (0:ℝ)≤1 by norm_num)
      (show 0≤1+z by linarith [u.zp]))
    linarith only [t,u.slope]
  rwa [←mul_div_assoc,div_le_iff₀ u.toPlan.lp,one_mul] at w

lemma Point.sl (u : Point L q D g z s) : s ≤ L := by
  nlinarith only [u.sq,u.one,u.sp]

lemma phi_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (L q : ℝ) :
    phi L q y - phi L q x ≤ (y-x)*(1/(1+x)+q/L) := by
  have px : 0 < 1+x := by linarith
  have py : 0 < 1+y := by linarith
  have h := log_le_sub_one_of_pos (div_pos py px)
  rw [log_div py.ne' px.ne',show (1+y)/(1+x)-1=(y-x)*(1/(1+x)) by field_simp; ring] at h
  unfold phi
  linarith

lemma Point.above (u : Point L q D g z s) {y a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/10)
    (hy : 0 ≤ y) (h : phi L q y ≤ phi L q z + a) :
    y ≤ z + 2*s*a := by
  have pz : 0 < 1+z := by linarith only [u.zp]
  have w := u.toPlan
  let r := z+2*s*a
  have sr : 0 ≤ r := by dsimp [r]; have := u.zp; have := u.sp; positivity
  by_contra! ne
  change r < y at ne
  have e : 1/(1+z) + q/L ≤ 2*(1/(1+r)+q/L) := by
    have e1 : 1/(1+z) ≤ 2*(1/(1+r)) := by
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ pz (by linarith : 0 < 1+r)).mpr
      unfold r
      linarith only [u.hi,mul_le_mul_of_nonneg_left ha' u.sp.le,u.sp]
    linarith only [e1,div_nonneg w.qp.le w.lp.le]
  have aux := mul_le_mul_of_nonneg_left e (mul_nonneg u.sp.le ha)
  have b : 0 < 1/(1+y)+q/L :=
    add_pos (by positivity) (div_pos w.qp w.lp)
  have j : phi L q r < phi L q y := by
    linarith only [phi_step hy sr L q,mul_neg_of_neg_of_pos (sub_neg.mpr ne) b]
  have t := phi_step sr u.zp.le L q
  rw [show z-r= -(2*s*a) by dsimp [r];ring] at t
  linarith only [t,j,h,aux,congrArg (fun w => w*a) u.slope]

lemma Point.below (u : Point L q D g z s) {r : ℝ} (hr : 0 ≤ r)
    (small : 2*r ≤ 1+z) (pos : 0 ≤ z-r) :
    phi L q z - phi L q (z-r) ≤ 2*r/s := by
  have e : 1/(1+(z-r))+q/L ≤ 2*(1/(1+z)+q/L) := by
    have e1 : 1/(1+(z-r)) ≤ 2*(1/(1+z)) := by
      rw [←mul_div_assoc]
      exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
    linarith only [e1,div_nonneg u.toPlan.qp.le u.toPlan.lp.le]
  have a := phi_step pos u.zp.le L q
  rw [show z-(z-r)=r by ring] at a
  apply (a.trans (mul_le_mul_of_nonneg_left e hr)).trans_eq
  rw [eq_div_iff u.sp.ne']
  linarith only [congrArg (fun w => 2*r*w) u.slope]

end ShiftRoth.Pair.Optimize

