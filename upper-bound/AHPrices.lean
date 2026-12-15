import AHPlane
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {L q D g z s T K v B C c : ℝ}

def fee (g v : ℝ) := 10^4*g*(1+1/v)
def reserve (q D T K : ℝ) := K*T/(10^17*D) + T/(10^15*q)*(1+log K)

namespace Level
variable (p : Level L q D g z s T K v B)
include p
lemma scale : 10^36*B*(g+q) ≤ K := by
  have c : 0 < 10^36*B*(g+q) := mul_pos (by linarith only [p.bp])
    (by linarith only [p.gl,p.one])
  linarith only [p.be,mul_pos c (one_div_pos.mpr p.vp)]

lemma bg : 10^36*B ≤ K := by
  linarith only [p.scale,mul_le_mul_of_nonneg_left p.gl p.bp.le,mul_pos p.bp p.toPlan.qp]

lemma bq : 10^8*q ≤ B := by
  have u := mul_le_mul_of_nonneg_left p.room
    (show 0 ≤ B*(g+q) from mul_nonneg p.bp.le (by linarith only [p.gl,p.one]))
  have r := mul_le_mul_of_nonneg_left p.lower
    (show 0 ≤ q*(s+q) from mul_nonneg p.toPlan.qp.le (by linarith only [p.sp,p.one]))
  have t := congrArg (fun w => w*q*(s+q)) p.be
  have a := congrArg (fun w => w*q) p.stop
  have h := congrArg (fun w => w*q) p.budget
  have f := mul_le_mul_of_nonneg_left (add_le_add p.gu p.toPlan.qL)
    (mul_nonneg p.bp.le p.toPlan.lp.le)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p.toPlan.lp)
  linarith only [u,r,t,a,h,f,mul_pos (sq_pos_of_pos p.toPlan.lp) p.toPlan.qp]

lemma bign : 10^8 ≤ B := by linarith only [p.bq,p.one]
lemma bpv : 10^36*B*g ≤ K*v := by
  have eq := congrArg (fun w => w*v) p.be
  rw [mul_assoc (10^36*B*(g+q)),add_mul,one_div_mul_cancel p.vp.ne'] at eq
  have a : 0 < B*(g+q)*v := mul_pos (mul_pos p.bp (by linarith only [p.gl,p.one])) p.vp
  linarith only [eq,a,mul_pos p.bp p.toPlan.qp]

lemma fee_pos : 0 ≤ fee g v :=
  mul_nonneg (by linarith only [p.gl]) (add_nonneg zero_le_one (one_div_nonneg.mpr p.vp.le))

lemma fee_bound : fee g v ≤ T/(10^17*q) := by
  apply (le_div_iff₀ (by linarith only [p.one])).mpr
  apply le_of_mul_le_mul_right _ (show 0 < s+q by linarith only [p.one,p.sp])
  unfold fee
  have e := mul_le_mul_of_nonneg_left p.room p.toPoint.gp.le
  linarith only [e,p.stop,p.budget,mul_le_mul_of_nonneg_left p.gu p.toPlan.lp.le,sq_nonneg L]

lemma b_bound : 10*B ≤ (K*T/(10^17*D))/2 := by
  have h : s+q ≤ 2*(g+q) := by linarith only [p.toPoint.sg,p.one]
  have u := mul_le_mul_of_nonneg_left h p.bp.le
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by linarith only [p.toPlan.dp])]
  rw [←p.stop]
  linarith only [mul_le_mul_of_nonneg_right p.scale p.tp.le,
    mul_le_mul_of_nonneg_right u p.tp.le,mul_pos p.kp p.tp]

lemma reserve_step :
    fee g v + 10*B + reserve q D T (K/2) ≤ reserve q D T K := by
  have u := p.toPlan
  have a : 1/2 ≤ log 2 := by
    rw [le_log_iff_exp_le (by norm_num)]
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have t := p.tp
  have qp := u.qp
  have y : T/(10^15*q)/100 = T/(10^17*q) := by field_simp; ring
  unfold reserve
  rw [log_div p.kp.ne' (by norm_num),show K/2*T/(10^17*D) = K*T/(10^17*D)/2 by ring]
  linarith only [mul_le_mul_of_nonneg_left a
    (show 0 ≤ T/(10^15*q) by positivity),p.b_bound,p.fee_bound,y,
    show 0 < T/(10^15*q) by positivity]

lemma reserve_end :
    fee g v + 10*B ≤ reserve q D T K := by
  have d := p.toPlan.dp
  have q0 := p.toPlan.qp
  have k := p.kp
  have t := p.tp
  have y : T/(10^15*q)/100 = T/(10^17*q) := by field_simp; ring
  unfold reserve
  linarith only [mul_nonneg (show 0 ≤ T/(10^15*q) by positivity)
    (log_nonneg (by linarith only [p.huge] : 1 ≤ K)),p.b_bound,p.fee_bound,y,
    show 0 < T/(10^15*q) by positivity,show 0 < K*T/(10^17*D) by positivity]

end Level
end ShiftRoth.Pair.Optimize

