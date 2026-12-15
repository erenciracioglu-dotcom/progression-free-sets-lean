import AFBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical
set_option exponentiation.threshold 4096

structure Plan (L D : ℝ) : Prop where
  large : 10^900 ≤ L
  budget : D = 10^300*L^2

variable {L D z g s : ℝ}

lemma Plan.lp (c : Plan L D) : 0 < L := by linarith only [c.large]
lemma Plan.dp (c : Plan L D) : 0 < D := by rw [c.budget]; have := c.lp; positivity
lemma Plan.ge (c : Plan L D) : 100 ≤ L := by linarith only [c.large]
lemma Plan.room (c : Plan L D) : 10^300*L ≤ D := by
  rw [c.budget]
  nlinarith only [c.large,c.lp]

def phi (g z : ℝ) := z/(1+z) + z/g

structure Point (L D g z s : ℝ) : Prop extends Plan L D where
  gl : 1 ≤ g
  gu : g ≤ L
  zl : 11/1000 ≤ z
  zu : z ≤ g
  sp : 0 < s
  slope : s*(1/(1+z)^2+1/g) = 1

lemma Point.zp (u : Point L D g z s) : 0 < z := by linarith only [u.zl]
lemma Point.gp (u : Point L D g z s) : 0 < g := by linarith only [u.gl]

lemma Point.lo (u : Point L D g z s) : 1/2 ≤ s := by
  have a : 1/(1+z)^2 ≤ 1 := div_le_one_of_le₀ (by nlinarith only [u.zp]) (sq_nonneg _)
  have b : 1/g ≤ 1 := div_le_one_of_le₀ u.gl u.gp.le
  linarith only [mul_le_mul_of_nonneg_left (add_le_add a b) u.sp.le,u.slope]

lemma Point.hi (u : Point L D g z s) : s ≤ (1+z)^2 := by
  have w : s*(1/(1+z)^2) ≤ 1 := by
    linarith only [mul_nonneg u.sp.le (one_div_pos.mpr u.gp).le,u.slope]
  rwa [←mul_div_assoc,mul_one,div_le_iff₀ (by have := u.zp; positivity),one_mul] at w

lemma Point.sg (u : Point L D g z s) : s ≤ g := by
  have w : s*(1/g) ≤ 1 := by
    linarith only [mul_nonneg u.sp.le (one_div_nonneg.mpr (sq_nonneg (1+z))),u.slope]
  rwa [←mul_div_assoc,mul_one,div_le_iff₀ u.gp,one_mul] at w

lemma Point.sl (u : Point L D g z s) : s ≤ L := u.sg.trans u.gu

lemma phi_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (g : ℝ) :
    phi g y - phi g x = (y-x)*(1/((1+x)*(1+y))+1/g) := by
  have px : 0 < 1+x := by linarith
  have py : 0 < 1+y := by linarith
  unfold phi
  rw [add_sub_add_comm,←sub_div]
  have : y/(1+y)-x/(1+x) = (y-x)*(1/((1+x)*(1+y))) := by field_simp;ring
  rw [this]
  ring

lemma phi_le {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (gp : 0 < g) :
    phi g x ≤ phi g y := by
  apply sub_nonneg.mp
  rw [phi_sub hx (hx.trans hy)]
  exact mul_nonneg (sub_nonneg.mpr hy)
    (by have := hx.trans hy; positivity)

lemma Point.above (u : Point L D g z s) {y a : ℝ} (ha : 0 ≤ a)
    (ha' : 2*s*a ≤ 1+z) (hy : 0 ≤ y) (h : phi g y ≤ phi g z + a) :
    y ≤ z + 2*s*a := by
  by_contra! ne
  have zp := u.zp
  have sp := u.sp
  have gp := u.gp
  have r := phi_sub zp.le hy g
  have m : (1+z)*(1+y) ≤ 2*(1+z)^2 + (1+z)*(y-z-2*s*a) := by
    linarith only [mul_le_mul_of_nonneg_left ha' (show 0 ≤ 1+z by positivity)]
  have n : 1/(1+z)^2 ≤ 2*(1/((1+z)*(1+(z+2*s*a)))) := by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [m]
  have p : 0 ≤ z+2*s*a := by positivity
  have q : phi g (z+2*s*a) < phi g y := by
    apply sub_pos.mp
    rw [phi_sub p hy]
    exact mul_pos (sub_pos.mpr ne) (by positivity)
  have t := phi_sub zp.le p g
  rw [show z+2*s*a-z=2*s*a by ring] at t
  linarith only [t,h,q,mul_le_mul_of_nonneg_left n (mul_nonneg sp.le ha),
    congrArg (fun w => w*a) u.slope,mul_nonneg (mul_nonneg sp.le ha) (one_div_pos.mpr gp).le]

lemma Point.below (u : Point L D g z s) {r : ℝ} (hr : 0 ≤ r)
    (small : 2*r ≤ 1+z) (pos : 0 ≤ z-r) :
    phi g z - phi g (z-r) ≤ 2*r/s := by
  have zp := u.zp
  have n : 1/((1+(z-r))*(1+z)) ≤ 2*(1/(1+z)^2) := by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right small (show 0 ≤ 1+z by positivity)]
  rw [phi_sub pos zp.le,show z-(z-r)=r by ring]
  have p := (one_div_pos.mpr u.gp).le
  apply le_of_mul_le_mul_right _ u.sp
  rw [div_mul_cancel₀ _ u.sp.ne']
  linarith only [mul_le_mul_of_nonneg_left n (mul_nonneg hr u.sp.le),
    congrArg (fun w => r*w) u.slope,mul_nonneg (mul_nonneg hr u.sp.le) p]

#print axioms Point.above
end ShiftRoth.Pair.Optimize.Levels
