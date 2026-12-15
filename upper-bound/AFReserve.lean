import AFParameters
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical


variable {L J H t k c C h : ℝ}

def fee (H k C c : ℝ) := 10*H*(C+c)/k^2
def reserve (H k : ℝ) := 10^30*H^2*(2-1/k)
def full (H : ℝ) := 10^31*H^2

lemma Block.width (p : Block L J H t) (hk : 1 ≤ k) (kt : k ≤ t) :
    ∃ m : ℕ, 0 < m ∧ 20*J ≤ (m:ℝ)*weakCost t k ∧
      weakCost t k ≤ m*eps k ∧ m*k^2 ≤ H := by
  have a := weak_range hk kt
  have pt := p.pt
  have pk : 0 < k := by linarith
  have x : t^4 ≤ L := (pow_le_pow_right₀ p.ot (by decide : 4 ≤ 6)).trans p.tl
  have lt : L ≤ L^2 := by nlinarith [p.lt1]
  have bp : 0 < weakCost t k := by linarith [a.2.1]
  obtain ⟨m,pm,l,r⟩ := ceil_cost (a:=20*J) bp
    (by rw [p.eq]; linarith [a.2.2,p.lp])
  refine ⟨m,pm,l,?_,?_⟩
  · have y : t^4*k^5 ≤ L^2 := calc
      _ ≤ t^4*t^5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pk.le kt _) (by positivity)
      _ = t^9 := by ring
      _ ≤ t^12 := pow_le_pow_right₀ p.ot (by decide)
      _ = (t^6)^2 := by ring
      _ ≤ L^2 := pow_le_pow_left₀ (by positivity) p.tl 2
    unfold eps
    rw [←mul_div_assoc,mul_one]
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ bp
    unfold weakCost at *
    rw [p.eq] at l
    linarith only [l,y,sq_nonneg L]
  · apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
    rw [p.hh]
    unfold weakCost at r
    linarith only [r,p.lb]

lemma fee_ok {m : ℕ} (hk : 1 ≤ k) (mh : m*k^2 ≤ H) (hn : 0 ≤ C+c) :
    m*((C+c)+(C+c)) ≤ fee H k C c := by
  have kp : 0 < k := by linarith
  apply (le_div_iff₀ (pow_pos kp 2)).mpr
  linarith only [mul_le_mul_of_nonneg_right mh hn,
    mul_nonneg (show 0 ≤ m*k^2 by positivity) hn]

lemma later_cost (p : Block L J H t) (hk : 100000 < k) (kt : k ≤ t)
    (cl : c ≤ H) :
    4 + fee H (k/100000) (H*k) c + reserve H (k/100000) ≤ reserve H k := by
  have kp : 0 < k := by linarith
  have hp := p.hp
  have a : 1 ≤ H^2 := one_le_pow₀ (by linarith [p.h100])
  have b : H*c ≤ H^2 := by nlinarith only [mul_le_mul_of_nonneg_left cl hp.le]
  have d : H^2 ≤ H^2*k := le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  have tv : t^1 ≤ t^4 := pow_le_pow_right₀ p.ot (by decide)
  rw [pow_one] at tv
  have g : k ≤ H := by linarith only [kt,tv,p.hb, mul_le_mul_of_nonneg_right p.lt1 (show 0 ≤ t^4 by positivity),show 0 ≤ t^4 by positivity]
  unfold fee reserve
  field_simp
  linarith only [a,b,d,mul_le_mul_of_nonneg_right g kp.le,show H*k ≤ H^2*k by
    nlinarith only [mul_le_mul_of_nonneg_right (by nlinarith [p.h100] : H ≤ H^2) kp.le]]

lemma last_cost (p : Block L J H t) (hk : 1 ≤ k) (ku : k ≤ 100000)
    (hc : c ≤ 40000*t^4) :
    8+2*10^15*(J*c+H*k*(H*k+c)) ≤ reserve H k := by
  have hp := p.hp
  have kp : 0 < k := by linarith
  have l := p.limit hc
  have j : J*c ≤ H^2 := by
    linarith only [mul_le_mul_of_nonneg_left l.2.1 hp.le,congrArg (·*c) p.hh,sq_nonneg H]
  have e : H*k*(H*k+c) ≤ 100000*H*(100001*H) := by
    have r : H*k ≤ 100000*H := by linarith only [mul_le_mul_of_nonneg_left ku hp.le]
    calc
      _ ≤ H*k*(100001*H) := mul_le_mul_of_nonneg_left (by linarith [l.2.2]) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right r (by positivity)
  have d : 1/k ≤ 1 := (div_le_iff₀ kp).mpr (by linarith)
  unfold reserve
  linarith only [j,e,mul_le_mul_of_nonneg_left d (sq_nonneg H),
    one_le_pow₀ (n:=2) (by linarith [p.h100] : 1 ≤ H)]

lemma first_cost (p : Block L J H t) :
    0+fee H t J 0+reserve H t ≤ full H := by
  have pt := p.pt
  have hp := p.hp
  have a : fee H t J 0 ≤ H^2 := by
    apply (div_le_iff₀ (pow_pos pt 2)).mpr
    linarith only [congrArg (H*·) p.hh, mul_nonneg hp.le (by linarith [p.lb] : 0 ≤ J)]
  unfold reserve full
  linarith only [a,mul_nonneg (sq_nonneg H) (show 0 ≤ 1/t by positivity),sq_nonneg H]

end ShiftRoth.Pair
