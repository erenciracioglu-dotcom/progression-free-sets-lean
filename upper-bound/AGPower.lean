import AGBlock
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {L J H t q k v : ℝ} {n : ℕ}

lemma decay_sq (hq : 1 ≤ q) (hv : 0 ≤ v) (cost : 200+2*q ≤ n*(1-v)) :
    40000000000*(10^8*q^2)*v^n ≤ 1 := by
  have a : v ≤ exp (-(1-v)) := by linarith [add_one_le_exp (-(1-v))]
  have b : 40000000000*(10^8*q^2) ≤ exp (100+100+(q+q)) := by
    rw [exp_add,exp_add,exp_add]
    have u : 10^10 ≤ exp 100 := by linarith only [big_exp]
    have g : q ≤ exp q := by linarith only [add_one_le_exp q]
    have z := mul_le_mul (mul_le_mul u u (by norm_num) (exp_pos _).le)
      (mul_le_mul g g (by linarith) (exp_pos _).le) (by positivity) (by positivity)
    linarith only [z,sq_nonneg q]
  apply le_trans (mul_le_mul b (pow_le_pow_left₀ hv a n) (by positivity) (exp_pos _).le)
  rw [←exp_nat_mul,←exp_add,exp_le_one_iff]
  linarith

lemma high_power (p : Block L J H t q) (hk : 1 ≤ k) (kt : k ≤ t)
    (hn : 10^9*q*t*k ≤ (n:ℝ)) :
    40000000000*(10^8*q^2)*(lossFrac t k)^n ≤ 1 ∧
      (lossFrac t k)^n ≤ exp (-(100*charge q k)) := by
  have pt := p.pt
  have a := le_mul_of_one_le_right p.pq.le (one_le_pow₀ (n:=2) hk)
  have f := (fraction hk kt).1
  have h : 1000000*q*k^2 ≤ n*(1-lossFrac t k) := by
    unfold lossFrac
    rw [sub_sub_cancel,←mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ k by linarith)]
  have v0 : 0 ≤ lossFrac t k := by linarith
  refine ⟨decay_sq (by linarith [p.oq]) v0 (by linarith [p.oq]),?_⟩
  have g := add_one_le_exp (-(1-lossFrac t k))
  apply le_trans (pow_le_pow_left₀ v0 (by linarith : lossFrac t k ≤ exp (-(1-lossFrac t k))) n)
  rw [←exp_nat_mul,exp_le_exp]
  unfold charge
  linarith [p.oq]

end ShiftRoth.Pair.Moving
