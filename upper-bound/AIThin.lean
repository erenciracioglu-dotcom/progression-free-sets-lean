import AIWide
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {L D g z s R J T K v B C c r j : ℝ}

def tune (r : ℝ) := 1/(10^17*r)
def price (D s R J r : ℝ) := D*R/(10^100*J*s*r^3)

namespace Plane
variable (p : Plane L D g z s R J T)
include p
lemma large_B (a : 1 ≤ r) (b : r ≤ R) :
    10^8*R ≤ price D s R J r := by
  have rp : 0 < r := by linarith only [a]
  have sp := p.sp
  have jp := p.jp
  have l := p.toPlan.lp
  have t := p.rp
  have x := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ rp.le b 3).trans (pow_le_pow_right₀ p.ro (by decide : 3 ≤ 4))) sp.le
  have y := x.trans p.power
  have z := mul_le_mul p.jl (y.trans (mul_le_mul_of_nonneg_left p.jl (by norm_num : (0:ℝ)≤10)))
    (mul_nonneg sp.le (by positivity)) (by positivity)
  unfold price
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right z t.le,congrArg (·*R) p.budget,mul_pos (sq_pos_of_pos l) t]

lemma prices (a : 1 ≤ r) :
    10^30*price D s R J r*r ≤ T := by
  have rp : 0 < r := by linarith
  have sp := p.sp
  have jp := p.jp
  have h : R^2 ≤ 20*J*r^2 := by
    have u := mul_le_mul_of_nonneg_left (one_le_pow₀ a (n:=2)) jp.le
    linarith only [p.sq,u]
  unfold price
  rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [congrArg (fun w => w*R*r) p.stop,
    mul_le_mul_of_nonneg_left h (show 0 ≤ T*s*r by have := p.tp; positivity),
    show 0 < T*J*s*r^3 by have := p.tp; positivity]

lemma price_v (a : 1 ≤ r) (rate : j*R ≤ J*r) :
    10^36* price D s R J r*j ≤ width D s r*tune r := by
  have rp : 0 < r := by linarith
  have sp := p.sp
  have jp := p.jp
  have dp := p.toPlan.dp
  unfold price width tune
  field_simp
  linarith only [rate,mul_pos jp rp]

lemma thin (a : 1 ≤ r) (b : r ≤ R)
    (jl : 1 ≤ j) (ju : j ≤ L) (rate : j*R ≤ J*r) :
    Level L D g z s R J T (width D s r) (tune r) (price D s R J r) r j := by
  have rp : 0 < r := by linarith only [a]
  have sp := p.sp
  have d := p.toPlan.dp
  refine ⟨p,a,b,jl,ju,rate,p.width_le a b,?_,by unfold tune; positivity,?_,?_,
    p.large_B a b,p.price_v a rate,p.prices a⟩
  · unfold width
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left a (mul_pos d sp).le,
      mul_pos (mul_pos (mul_pos d sp) rp) p.toPoint.zp,mul_pos d sp]
  · unfold width tune
    field_simp
    norm_num
  · unfold tune
    field_simp
    norm_num
end Plane

#print axioms Plane.thin
end ShiftRoth.Pair.Optimize.Levels
