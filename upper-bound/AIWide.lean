import AIPlane
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {L D g z s R J T K v B C c r j : ℝ}

def broad (D s : ℝ) := D/(1000*√s)
def wideCost (D J : ℝ) := D/(10^100*J)
def width (D s r : ℝ) := D/(10^13*s*r)

namespace Plane
variable (p : Plane L D g z s R J T)
include p

lemma root : 1/2 ≤ √s ∧ √s ≤ 1+z := by
  have a := p.toPoint
  constructor
  · apply (le_sqrt (by norm_num) a.sp.le).mpr
    linarith only [a.lo]
  · exact (sqrt_le_iff.mpr ⟨by linarith only [a.zl],a.hi⟩)

lemma rp' : 0 < √s := Real.sqrt_pos.mpr p.sp

lemma finish : width D s R = T := by
  unfold width
  rw [div_eq_iff (mul_pos (mul_pos (by norm_num) p.sp) p.rp).ne']
  linarith only [p.stop]

lemma width_le (pr : 1 ≤ r) (le : r ≤ R) : T ≤ width D s r := by
  rw [←p.finish]
  exact div_le_div_of_nonneg_left p.toPlan.dp.le
    (mul_pos (by linarith only [p.sp] : (0:ℝ)<10^13*s) (by linarith only [pr]))
    (mul_le_mul_of_nonneg_left le (by linarith only [p.sp]))

lemma first_width : width D s 1 ≤ broad D s := by
  unfold width broad
  apply div_le_div_of_nonneg_left p.toPlan.dp.le (by linarith only [p.rp'])
  have a := mul_le_mul_of_nonneg_right p.root.1 p.rp'.le
  rw [←_root_.sq,sq_sqrt p.sp.le] at a
  linarith only [a,p.sp]

lemma broad_le : broad D s ≤ 3*D := by
  unfold broad
  apply (div_le_iff₀ (by linarith only [p.rp'])).mpr
  linarith only [mul_le_mul_of_nonneg_right p.root.1 p.toPlan.dp.le,p.toPlan.dp]

lemma wide {j : ℝ} (a : 1 ≤ j) (b : j ≤ L) (rate : j*R ≤ J*1) :
    Level L D g z s R J T (broad D s) (√s/10^7) (wideCost D J) 1 j := by
  have u := p.rp'
  have d := p.toPlan.dp
  have jp := p.jp
  have e : √s*√s = s := by rw [←_root_.sq,sq_sqrt p.sp.le]
  refine ⟨p,le_rfl,p.ro,a,b,rate,(p.width_le le_rfl p.ro).trans p.first_width,?_,
    by positivity,?_,?_,?_,?_,?_⟩
  · unfold broad
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have r : s ≤ (1+z)*√s := by linarith only [e,mul_le_mul_of_nonneg_right p.root.2 u.le]
    linarith only [mul_le_mul_of_nonneg_right r d.le,mul_pos p.sp d]
  · unfold broad
    rw [←mul_div_assoc s D,eq_div_iff (by positivity)]
    linarith only [congrArg (·*D) e]
  · linarith only [p.root.1]
  · unfold wideCost
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul p.rl p.jl jp.le p.toPlan.lp.le,p.budget,sq_nonneg L]
  · have y : broad D s * (√s/10^7) = D/10^10 := by unfold broad; field_simp; norm_num
    rw [y]
    unfold wideCost
    have le : j ≤ J := by
      linarith only [rate,mul_le_mul_of_nonneg_left p.ro (show 0 ≤ j by linarith only [a])]
    rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left le d.le,mul_pos d jp]
  · unfold wideCost
    rw [mul_one,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [p.stop,mul_le_mul_of_nonneg_left p.sr p.tp.le,mul_pos p.tp jp]

end Plane
#print axioms Plane.wide
end ShiftRoth.Pair.Optimize.Levels
