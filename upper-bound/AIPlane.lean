import AIMath
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {L D g z s R J T K v B C c r j : ℝ}

structure Plane (L D g z s R J T : ℝ) : Prop extends Point L D g z s where
  ro : 1 ≤ R
  jp : 0 < J
  jl : J ≤ 10^64*L
  power : s*R^4 ≤ 10*J
  tp : 0 < T
  stop : 10^13*T*s*R = D

lemma plane (p : Point L D g z s) (ro : 1 ≤ R) (jp : 0 < J)
    (jl : J ≤ 10^64*L) (a : s*R^4 ≤ 10*J) : ∃ T, Plane L D g z s R J T := by
  have sp := p.sp
  have d := p.toPlan.dp
  have rp : 0 < R := by linarith
  exact ⟨D/(10^13*s*R),p,ro,jp,jl,a,by positivity,by field_simp⟩

namespace Plane
variable (p : Plane L D g z s R J T)
include p
lemma rp : 0 < R := by linarith only [p.ro]
lemma fourth : R^4 ≤ 20*J := by
  linarith only [p.power,mul_le_mul_of_nonneg_right p.toPoint.lo (sq_nonneg (R^2))]

lemma rj : R ≤ 20*J :=
  (le_self_pow₀ p.ro (by decide : 4 ≠ 0)).trans p.fourth

lemma rl : R ≤ L := by
  by_contra! h
  have e : L^2 ≤ R^4 := (pow_le_pow_left₀ p.toPlan.lp.le h.le 2).trans
    (pow_le_pow_right₀ p.ro (by decide))
  nlinarith only [p.toPlan.large,e,p.fourth,p.jl,p.toPlan.lp]

lemma sr : s*R ≤ 10*J := by
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ p.ro (by decide : 4 ≠ 0)) p.sp.le).trans p.power

lemma sq : R^2 ≤ 20*J :=
  (pow_le_pow_right₀ p.ro (by decide : 2 ≤ 4)).trans p.fourth

lemma bigT : 10^200 * L * R^3 ≤ T := by
  apply le_of_mul_le_mul_right _ (mul_pos p.sp p.rp)
  have h := mul_le_mul_of_nonneg_left p.power p.toPlan.lp.le
  linarith only [p.stop,p.budget,h,mul_le_mul_of_nonneg_left p.jl p.toPlan.lp.le,sq_nonneg L]

lemma room : 10^200*L*R^2 ≤ T := by
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.ro (by decide : 2 ≤ 3))
    (show 0 ≤ 10^200*L by linarith only [p.toPlan.lp])
  exact a.trans p.bigT

lemma tall : 10^200*L ≤ T := by
  have a := mul_le_mul_of_nonneg_left (one_le_pow₀ p.ro (n:=2))
    (show 0 ≤ 10^200*L by linarith only [p.toPlan.lp])
  linarith only [p.room,a]

lemma small : 10^13*s*T ≤ D := by
  linarith only [p.stop,mul_le_mul_of_nonneg_left p.ro (mul_pos p.tp p.sp).le]

lemma ts : 10^12*T ≤ D := by
  linarith only [p.small,mul_le_mul_of_nonneg_left p.toPoint.lo p.tp.le,p.tp]
end Plane

structure Level (L D g z s R J T K v B r j : ℝ) : Prop extends Plane L D g z s R J T where
  one : 1 ≤ r
  within : r ≤ R
  gl' : 1 ≤ j
  gu' : j ≤ L
  rate : j*R ≤ J*r
  lower : T ≤ K
  upper : 100*s*K ≤ D*(1+z)
  vp : 0 < v
  ve : 10000*v*D = s*K
  vr : 1 ≤ 10^17*v*r
  bq : 10^8*R ≤ B
  bpv : 10^36*B*j ≤ K*v
  bcost : 10^30*B*r ≤ T

#print axioms Plane.tall
end ShiftRoth.Pair.Optimize.Levels
