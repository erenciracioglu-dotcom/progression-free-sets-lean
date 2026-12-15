import AHResult
import AGControl
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {L a g : ℝ}
def budget (L : ℝ) := 10^80*L^2
def increment (L a : ℝ) := 10^162*L^2*(log a)^2

lemma rate_bound (sc : Scale L a) : (log a)^2 ≤ 4*a := by
  have u : log a/2 ≤ exp (log a/2) := by linarith [add_one_le_exp (log a/2)]
  have h := mul_self_le_mul_self (by linarith only [sc.log_nn] : 0 ≤ log a/2) u
  rw [←exp_add,show log a/2+log a/2=log a by ring,exp_log sc.pos] at h
  linarith

lemma accounting (sc : Scale L a) (ha : 10^80 ≤ a) : Plan L (log a) (budget L) := by
  have x := rate_bound sc
  have y : 4*log a ≤ a := by
    by_contra! g
    have z : 100 ≤ log a := by linarith only [ha,g]
    nlinarith only [z,g,x]
  have le : 10^160 ≤ L := by
    rw [←sc.sq]
    nlinarith only [pow_le_pow_left₀ (by norm_num) ha 2]
  refine ⟨le,?_,?_,?_,?_,rfl⟩
  · rw [le_log_iff_exp_le sc.pos,show (1:ℝ)=2*(1/2) by norm_num,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,
      exp_nat_mul]
    have c : exp (1/2) ≤ 2 := (exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num)).trans (by norm_num)
    push_cast
    exact (pow_le_pow_left₀ (exp_pos _).le c 2).trans (by linarith)
  · linarith only [sc.sq,y,ha,mul_le_mul_of_nonneg_right ha sc.pos.le]
  · linarith only [mul_le_mul_of_nonneg_right x sc.log_nn,
      mul_le_mul_of_nonneg_left y sc.pos.le,sc.sq]
  · rw [←sc.sq,log_pow]
    norm_num

lemma room (sc : Scale L a) :
    10^168*L^3*(log a)^2 ≤ 10^80*(a^12)^9 := by
  have ha := sc.pos
  apply le_trans (mul_le_mul_of_nonneg_left (rate_bound sc)
    (show 0 ≤ 10^168*L^3 by have := sc.lp; positivity))
  rw [←sc.sq,show (a^12)^9 = a^101*a^7 by ring]
  have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) sc.big 101
  linarith only [mul_le_mul_of_nonneg_right v (show 0 ≤ a^7 by positivity),
    show 0 ≤ a^7 by positivity]

lemma num_characters (sc : Scale L a) (ha : 10^80 ≤ a) (hg : 1 ≤ g) (gl : g ≤ L) :
    ∃ m : ℕ, 1 ≤ (m:ℝ) ∧ 10^22*(maxCost L (log a) g+2+3) ≤ (m:ℝ) ∧
    (m:ℝ) ≤ increment L a * max 1 (g/2) ∧ 100000*(m:ℝ) ≤ 10^80*(a^12)^9 := by
  have p := accounting sc ha
  have lp := sc.lp
  have h : 1 ≤ L^2*(log a)^2*g := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [sc.large]))
      (one_le_pow₀ p.one)) hg
  unfold maxCost increment
  obtain ⟨m,_,l,r⟩ := ceil_cost (b:=1) (a:=10^22*(10^136*L^2*(log a)^2*g+2+3))
    (by norm_num) (by linarith only [h])
  rw [mul_one] at l r
  have t : 0 ≤ L^2*(log a)^2 := by positivity
  refine ⟨m,by linarith only [h,l],l,?_,?_⟩
  · linarith only [r,h,mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (g/2)) t]
  · linarith only [r,h,mul_le_mul_of_nonneg_left gl t,room sc]

#print axioms accounting
end ShiftRoth.Pair.Optimize

