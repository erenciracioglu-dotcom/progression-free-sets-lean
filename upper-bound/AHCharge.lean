import AHPrices
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {L q D g z s T K v B C c : ℝ}

def charge (C B : ℝ) := 1000*C^2/B
def tailCost (D g q K : ℝ) := 10^50*D*g*q*(1+log K)

namespace Level
variable (p : Level L q D g z s T K v B)
include p

lemma base_price : K^2 ≤ 10^42*D*(g+q)*B := by
  have e : K*(1+1/v) ≤ 10^5*D := by
    rw [mul_add,mul_one,←mul_div_assoc,mul_one,←le_sub_iff_add_le']
    apply (div_le_iff₀ p.vp).mpr
    have h := mul_le_mul_of_nonneg_right p.toPoint.lo p.kp.le
    linarith only [h,p.ve,mul_le_mul_of_nonneg_right p.upper p.vp.le,p.kp]
  have h := mul_le_mul_of_nonneg_left e
    (mul_nonneg p.bp.le (show 0 ≤ g+q by linarith only [p.gl,p.one]))
  linarith only [congrArg (·*K) p.be,h,sq_nonneg K]

lemma first_price (k : K = D/100) (h1 : C ≤ 10*D*q) (h2 : C ≤ 10*D*g)
    (c0 : 0 ≤ C) : charge C B ≤ 10^54 * D*g*q^2 := by
  have d := p.toPlan.dp
  have a := p.base_price
  rw [k] at a
  have i : D ≤ 10^46*(g+q)*B := by
    apply le_of_mul_le_mul_left _ d
    linarith only [a]
  have u := mul_le_mul h1 h1 c0 (c0.trans h1)
  have v1 := mul_le_mul h1 h2 c0 (c0.trans h1)
  have m := mul_le_mul_of_nonneg_left u p.toPoint.gp.le
  have n := mul_le_mul_of_nonneg_left v1 p.toPlan.qp.le
  unfold charge
  apply (div_le_iff₀ p.bp).mpr
  apply le_of_mul_le_mul_left _ d
  have aux := mul_le_mul_of_nonneg_left i (sq_nonneg C)
  linarith only [aux,mul_le_mul_of_nonneg_right m p.bp.le,
    mul_le_mul_of_nonneg_right n p.bp.le,mul_nonneg d.le (sq_nonneg C)]

lemma recurrent : charge (2*K) B ≤ 10^48*D*g*q := by
  have e : g+q ≤ 2*g*q := by
    nlinarith only [p.one,p.gl]
  unfold charge
  apply (div_le_iff₀ p.bp).mpr
  linarith only [mul_le_mul_of_nonneg_right e (mul_pos p.toPlan.dp p.bp).le,p.base_price,sq_nonneg K]

lemma consume :
    charge K (B/4) + tailCost D g q (K/2) ≤ tailCost D g q K := by
  have a : 1/2 ≤ log 2 := by
    rw [le_log_iff_exp_le (by norm_num)]
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  unfold tailCost
  rw [log_div p.kp.ne' (by norm_num),show charge K (B/4) = charge (2*K) B by unfold charge; ring]
  linarith only [p.recurrent,mul_le_mul_of_nonneg_left a
    (mul_pos (mul_pos p.toPlan.dp p.toPoint.gp) p.toPlan.qp).le,
    mul_pos (mul_pos p.toPlan.dp p.toPoint.gp) p.toPlan.qp]

lemma log_bound : log K ≤ 100*q := by
  have kp := p.kp
  have d := p.toPlan.dp
  have a := log_le_log kp (show K ≤ D by linarith only [p.upper,d])
  have h : log (10:ℝ) ≤ 9 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have qh : 100 ≤ q := by
    have j := log_le_log (by norm_num : (0:ℝ)<10^160) p.toPlan.large
    rw [log_pow] at j
    have k : 3/2 ≤ log 10 := by
      rw [le_log_iff_exp_le (by norm_num)]
      have u : exp (1/2) ≤ 2 := (exp_bound_div_one_sub_of_interval
        (by norm_num) (by norm_num)).trans (by norm_num)
      have r := pow_le_pow_left₀ (exp_pos _).le u 3
      rw [←exp_nat_mul] at r
      norm_num at r
      exact r.trans (by norm_num)
    norm_num at j
    linarith only [p.logL,j,k]
  rw [p.budget,log_mul (by norm_num) (pow_pos p.toPlan.lp 2).ne',log_pow,log_pow] at a
  norm_num at a
  linarith only [a,p.logL,h,qh]

lemma reserve_bound : reserve q D T K ≤ T/10^9 := by
  have u := p.toPlan
  have a : K*T/(10^17*D) ≤ T/10^17 := by
    apply (div_le_iff₀ (by linarith only [u.dp])).mpr
    linarith only [mul_le_mul_of_nonneg_right p.upper p.tp.le,mul_pos p.tp u.dp]
  have c : T/(10^15*q)*(1+log K) ≤ T/10^12 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith only [p.one])).mpr
    linarith only [mul_le_mul_of_nonneg_left p.log_bound p.tp.le,
      mul_le_mul_of_nonneg_left p.one p.tp.le,p.tp]
  unfold reserve
  linarith only [a,c,p.tp]

end Level
end ShiftRoth.Pair.Optimize

