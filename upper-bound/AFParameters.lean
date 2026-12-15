import AFOpen
import AFClose
import AEState
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical


variable {L J H t k c : ℝ}

structure Block (L J H t : ℝ) : Prop where
  ot : 1 ≤ t
  tl : t^6 ≤ L
  eq : J = 10^30*L^2
  hh : H*t^2 = 20*J

lemma Block.pt (p : Block L J H t) : 0 < t := by linarith [p.ot]
lemma Block.lt1 (p : Block L J H t) : 1 ≤ L := (one_le_pow₀ p.ot).trans p.tl
lemma Block.lp (p : Block L J H t) : 0 < L := by linarith [p.lt1]
lemma Block.lb (p : Block L J H t) : 100 ≤ J := by
  rw [p.eq]
  linarith [one_le_pow₀ (n:=2) p.lt1]
lemma Block.hb (p : Block L J H t) : 10^30*L*t^4 ≤ H := by
  have pt := p.pt
  apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
  rw [p.hh,p.eq]
  linarith only [mul_le_mul_of_nonneg_right p.tl p.lp.le,sq_nonneg L]

lemma Block.h100 (p : Block L J H t) : 100 ≤ H := by
  linarith only [p.hb,one_le_mul_of_one_le_of_one_le p.lt1 (one_le_pow₀ (n:=4) p.ot)]

lemma Block.hp (p : Block L J H t) : 0 < H := by linarith [p.h100]

def weakCost (t k : ℝ) := 10*t^2*k^2
def tax (L t k : ℝ) := 10^9*L*t^4*k
def erosion (t k : ℝ) := 40000*(t^4-t^2*k^2)

lemma weak_range (hk : 1 ≤ k) (kt : k ≤ t) :
    t ≤ t^2*k^2 ∧ 1 ≤ weakCost t k ∧ weakCost t k ≤ 10*t^4 := by
  have ht := hk.trans kt
  have a : t ≤ t^2*k^2 := le_trans (by nlinarith : t ≤ t^2)
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hk))
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) kt 2) (sq_nonneg t)
  unfold weakCost
  exact ⟨a,by linarith,by linarith⟩

lemma erosion_range (hk : 1 ≤ k) (kt : k ≤ t) :
    0 ≤ erosion t k ∧ erosion t k + 3000*weakCost t k ≤ 40000*t^4 ∧
    erosion t k + 3000*weakCost t k ≤ erosion t (k/100000) := by
  have g := weak_range hk kt
  unfold weakCost at *
  unfold erosion
  constructor
  · linarith [g.2.2]
  constructor <;> linarith [g.1]

lemma Block.limit (p : Block L J H t) (hc : c ≤ 40000*t^4) :
    c ≤ J ∧ c*t^2 ≤ H ∧ c ≤ H := by
  have pt := p.pt
  have a : t^4 ≤ L := (pow_le_pow_right₀ p.ot (by decide : 4 ≤ 6)).trans p.tl
  have b : L ≤ L^2 := by nlinarith [p.lt1]
  have g : L ≤ L*t^4 := le_mul_of_one_le_right p.lp.le (one_le_pow₀ p.ot)
  have e : c*t^2 ≤ 40000*L := by
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg t),p.tl]
  exact ⟨by rw [p.eq]; linarith [p.lp],by linarith [p.hb,p.lp],by linarith [p.hb,p.lp]⟩

lemma Block.taxes (p : Block L J H t) (hk : 1 ≤ k) (kt : k ≤ t)
    (hc : c ≤ 40000*t^4) :
    c + 100*weakCost t k ≤ tax L t k ∧ 8*tax L t k ≤ H*k ∧ 1 ≤ tax L t k := by
  have a := (weak_range hk kt).2.2
  have g := mul_le_mul_of_nonneg_right p.hb (show 0 ≤ k by linarith)
  have l : t^4 ≤ L*t^4*k :=
    le_trans (le_mul_of_one_le_left (by positivity) p.lt1)
      (le_mul_of_one_le_right (mul_nonneg p.lp.le (by positivity)) hk)
  have e := one_le_pow₀ (n:=4) p.ot
  unfold tax
  constructor
  · linarith
  constructor <;> linarith

lemma decay {v : ℝ} {n : ℕ} (ht : 1 ≤ t) (hv : 0 ≤ v)
    (cost : 200+t ≤ n*(1-v)) :
    40000000000*(10^8*t)*v^n ≤ 1 := by
  have a : v ≤ exp (-(1-v)) := by linarith [add_one_le_exp (-(1-v))]
  have b : 40000000000*(10^8*t) ≤ exp (100+100+t) := by
    rw [exp_add,exp_add]
    have u : 10^10 ≤ exp 100 := by linarith only [big_exp]
    have z := mul_le_mul_of_nonneg_right (mul_le_mul u u (by norm_num) (exp_pos _).le)
      (show 0 ≤ t by linarith)
    have y := mul_le_mul_of_nonneg_left (add_one_le_exp t)
      (show 0 ≤ exp 100*exp 100 by positivity)
    linarith only [z,y,show 0 ≤ t by linarith,show 0 ≤ exp 100*exp 100 by positivity]
  apply le_trans (mul_le_mul b (pow_le_pow_left₀ hv a n) (by positivity) (exp_pos _).le)
  rw [←exp_nat_mul,←exp_add,exp_le_one_iff]
  linarith

lemma high_power {n : ℕ} (hk : 1 ≤ k) (kt : k ≤ t)
    (hn : 10^8*t^4*k ≤ (n:ℝ)) :
    let v := lossFrac (t^2) k
    40000000000*(10^8*t)*v^n ≤ 1 ∧ v^n ≤ exp (-(100*weakCost t k)) := by
  have pt : 0 < t := by linarith
  have ht := hk.trans kt
  have a := (weak_range hk kt).1
  have f := (fraction hk (show k ≤ t^2 by nlinarith)).1
  have h : 100000*t^2*k^2 ≤ n*(1-lossFrac (t^2) k) := by
    unfold lossFrac
    rw [sub_sub_cancel,←mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ k by linarith)]
  have v0 : 0 ≤ lossFrac (t^2) k := by linarith
  refine ⟨decay ht v0 (by linarith),?_⟩
  have g := add_one_le_exp (-(1-lossFrac (t^2) k))
  apply le_trans (pow_le_pow_left₀ v0 (by linarith : lossFrac (t^2) k ≤ exp (-(1-lossFrac (t^2) k))) n)
  rw [←exp_nat_mul,exp_le_exp]
  unfold weakCost
  linarith

end ShiftRoth.Pair
