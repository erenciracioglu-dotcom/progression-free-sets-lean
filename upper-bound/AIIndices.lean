import AIPrices
import AHFine
import AIDelete
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {L D g z s R J T K v B C c r j : ℝ}


lemma tiny {q v : ℝ} {n : ℕ} (hq : 1 ≤ q) (h : 200+q ≤ (n:ℝ)*v) :
    40000000000*(10^12*(10^20*q))*exp (-v)^n ≤ 1 := by
  have a : (2:ℝ)^200 ≤ exp 200 := by
    have m := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
      (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) 200
    rwa [←exp_nat_mul,Nat.cast_ofNat,mul_one] at m
  have r : 40000000000*(10^12*(10^20*q)) ≤ exp (200+q) := by
    rw [exp_add]
    linarith only [mul_le_mul a (show q ≤ exp q by linarith [add_one_le_exp q])
      (by linarith) (exp_pos _).le,hq]
  rw [←exp_nat_mul,mul_neg]
  apply (mul_le_mul_of_nonneg_right r (exp_pos _).le).trans
  rw [←exp_add]
  exact exp_le_one_iff.mpr (by linarith only [h])

lemma cancel_error {x v : ℝ} (vp : 0 < v) (h : x ≤ v/4) (k : x ≤ 1/1000000) :
    1 ≤ (1-x)*exp v := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp v) (by linarith : 0 ≤ 1-x))
  linarith only [h,mul_le_mul_of_nonneg_right k vp.le,vp]

namespace Level
variable (p : Level L D g z s R J T K v B r j)
include p

lemma self_n :
    ∃ n : ℕ, 40000000000*(10^12*((10:ℝ)^20*1))*exp (-(v/2))^n ≤ 1 ∧
      (n:ℝ)*j + 16 ≤ fee j v := by
  have vp := p.vp
  have gp := p.jp'
  obtain ⟨n,_,l,r⟩ := ceil_cost vp (show v ≤ 500*(1+v) by linarith)
  refine ⟨n,tiny (by norm_num) (by linarith only [l,vp]),?_⟩
  apply le_of_mul_le_mul_right _ vp
  unfold fee
  rw [add_mul,mul_assoc (10^4*j),add_mul,one_div_mul_cancel vp.ne']
  linarith only [mul_le_mul_of_nonneg_left r gp.le,
    mul_le_mul_of_nonneg_right p.gl' vp.le,gp,vp]

lemma growth_n :
    ∃ n : ℕ, 40000000000*(10^12*(10^20*R))*exp (-v)^n ≤ 1 ∧
      (exp (z-2*v))^n ≤ exp (-(2*B))*(exp (z-v))^n ∧
      (n:ℝ)*j + 2*B + 16 ≤ K/10^9 := by
  have vp := p.vp
  have gp := p.jp'
  obtain ⟨n,_,l,r⟩ := ceil_cost vp (show v ≤ 2*B+v by linarith only [p.bp])
  refine ⟨n,tiny p.ro (by linarith only [p.bq,p.ro,l,vp]),?_,?_⟩
  · rw [←exp_nat_mul,←exp_nat_mul,←exp_add,exp_le_exp]
    linarith only [l,vp]
  have c : (n:ℝ)*j ≤ K/10^15 := by
    apply le_of_mul_le_mul_right _ vp
    linarith only [mul_le_mul_of_nonneg_left r gp.le,p.bpv,
      mul_le_mul_of_nonneg_right p.big vp.le,mul_le_mul_of_nonneg_right p.gu' vp.le,
      mul_pos p.kp vp]
  linarith only [p.bg,c,p.huge]

lemma fine_mean : exp (z-4*v) ≤ exp (z-3*v)*(1-eps (10^20*R)) := by
  have pr := p.toPlane.rp
  have pv := p.vp
  have h : eps (10^20*R) ≤ v/4 := by
    have a := p.inv_q
    rw [←le_sub_iff_add_le',div_le_iff₀ pv] at a
    unfold eps
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [a,pv]
  have k := eps_lim (by linarith only [p.ro] : 1 ≤ 10^20*R)
  rw [show z-4*v=z-3*v-v by ring,exp_sub,div_le_iff₀ (exp_pos _),mul_assoc]
  apply le_mul_of_one_le_right (exp_pos _).le
  exact cancel_error pv h k

end Level
end ShiftRoth.Pair.Optimize.Levels

