import AHMath
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {L q D g z s T K v B C c : ℝ}


structure Plane (L q D g z s T : ℝ) : Prop extends Point L q D g z s where
  tp : 0 < T
  stop : 10^13*T*(s+q)=D

structure Level (L q D g z s T K v B : ℝ) : Prop extends Plane L q D g z s T where
  lower : T ≤ 2*K
  upper : K ≤ D/100
  vp : 0 < v
  ve : 10000*v*D = s*K
  bp : 0 < B
  be : 10^36*B*(g+q)*(1+1/v)=K

lemma plane (p : Point L q D g z s) : ∃ T, Plane L q D g z s T := by
  have a := p.sp
  have b := p.toPlan.qp
  have d := p.toPlan.dp
  refine ⟨D/(10^13*(s+q)),p,by positivity,?_⟩
  field_simp

namespace Plane
variable (p : Plane L q D g z s T)
include p
lemma ts : 10^13*T ≤ D := by
  linarith only [p.stop,mul_pos p.tp p.sp,mul_le_mul_of_nonneg_left p.one p.tp.le]

lemma room : 10^65*L*q ≤ T := by
  have u := p.toPoint
  have a : q^2 ≤ L := by
    linarith only [p.cube,mul_le_mul_of_nonneg_left p.one (sq_nonneg q)]
  have l : (s+q)*q ≤ 2*L := by nlinarith only [u.sq,a]
  apply le_of_mul_le_mul_right _ (show 0 < 10^13*(s+q) by linarith only [u.sp,p.one])
  linarith only [p.stop,p.budget,mul_le_mul_of_nonneg_left l u.toPlan.lp.le,sq_nonneg L]

lemma tall : 10^65*L ≤ T := by
  linarith only [p.room,mul_le_mul_of_nonneg_left p.one p.toPoint.toPlan.lp.le]

lemma init (lo : T ≤ 2*K) (hi : K ≤ D/100) :
    ∃ v B, Level L q D g z s T K v B := by
  have hp := p.toPoint
  have d := hp.toPlan.dp
  have k : 0 < K := by linarith only [lo,p.tp]
  have sp := hp.sp
  let v := s*K/(10000*D)
  have vp : 0 < v := by unfold v; positivity
  have b : 0 < g+q := by linarith only [p.gl,p.one]
  refine ⟨v,K/(10^36*(g+q)*(1+1/v)),p,lo,hi,vp,?_,by positivity,?_⟩
  · unfold v; field_simp
  · field_simp

end Plane
namespace Level
variable (p : Level L q D g z s T K v B)
include p
lemma kp : 0 < K := by linarith only [p.tp,p.lower]
lemma big : 10^60*L ≤ K := by linarith only [p.toPlane.tall,p.lower,p.toPlan.lp]
lemma huge : 10^80 ≤ K := by linarith only [p.big,p.toPlan.large]
lemma frac : 10^6*v ≤ s := by
  apply le_of_mul_le_mul_right _ p.toPlan.dp
  linarith only [p.ve,mul_le_mul_of_nonneg_left p.upper p.sp.le]

lemma vz : 10*v ≤ z := by
  linarith only [p.frac,p.toPoint.hi,p.zl]

lemma inv : 1/v ≤ 10^18*(s+q)/s := by
  have m : T*(s+q) ≤ 2*K*(s+q) := mul_le_mul_of_nonneg_right p.lower
    (by linarith only [p.one,p.sp])
  rw [div_le_div_iff₀ p.vp p.sp]
  apply le_of_mul_le_mul_right _ p.toPlan.dp
  have e := congrArg (fun w => w*(s+q)) p.ve
  have a := congrArg (fun w => s*w) p.stop
  linarith only [e,a,mul_le_mul_of_nonneg_left m p.sp.le,
    mul_pos p.sp p.toPlan.dp]

lemma inv_q : 1+1/v ≤ 10^20*q := by
  have e : 10^18*(s+q)/s ≤ 3*10^18*q := by
    apply (div_le_iff₀ p.sp).mpr
    linarith only [mul_le_mul_of_nonneg_right p.one p.sp.le,
      mul_le_mul_of_nonneg_left p.toPoint.lo p.toPlan.qp.le]
  linarith only [p.inv,e,p.one]

lemma room : (1+1/v)*q*(s+q) ≤ 10^20*L := by
  have h := p.toPoint
  have n := p.toPlan.qp
  have a : q^2 ≤ L := by
    linarith only [p.cube,mul_le_mul_of_nonneg_left p.one (sq_nonneg q)]
  have u : q*(s+q) ≤ 2*L := by linarith only [h.sq,a]
  have m : 10^18*(s+q)/s*q*(s+q) ≤ 10^19*L := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ h.sp]
    have y := mul_le_mul_of_nonneg_right h.sq h.sp.le
    have w := mul_le_mul_of_nonneg_left a h.sp.le
    have t := mul_le_mul_of_nonneg_right h.lo p.toPlan.lp.le
    linarith only [y,w,p.cube,t,mul_pos p.toPlan.lp h.sp]
  have c := mul_le_mul_of_nonneg_right p.inv
    (show 0 ≤ q*(s+q) from mul_nonneg n.le (add_nonneg p.sp.le n.le))
  linarith only [m,c,u,p.toPlan.lp]

end Level
end ShiftRoth.Pair.Optimize

