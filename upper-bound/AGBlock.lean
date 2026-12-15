import AGOpen
import AGGrow
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {L J H t q k θ c C : ℝ}

structure Block (L J H t q : ℝ) : Prop where
  oq : 1000 ≤ q
  ot : 1 ≤ t
  gap : 100*log t ≤ q
  tl : t^2*q^2 ≤ L
  eq : J = 10^30*L^2
  hh : H*t = 20*J

def unitErr (q : ℝ) := eps (q^2)
def charge (q k : ℝ) := q*k^2
def erosion (q t k : ℝ) := 400*q*(t^2-k^2)
def tax (L q t k : ℝ) := 10^10*L*q*t*k
def reserve (H k : ℝ) := 10^20*H^2*(1+log k)
def full (H t : ℝ) := reserve H t

lemma Block.pt (p : Block L J H t q) : 0 < t := by linarith [p.ot]
lemma Block.pq (p : Block L J H t q) : 0 < q := by linarith [p.oq]
lemma Block.tt (p : Block L J H t q) : t^2*q ≤ L := by
  have h : q ≤ q^2 := by nlinarith [p.oq]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg t)).trans p.tl

lemma Block.lt1 (p : Block L J H t q) : 1 ≤ L :=
  (one_le_mul_of_one_le_of_one_le (one_le_pow₀ p.ot) (by linarith [p.oq])).trans p.tt

lemma Block.tl1 (p : Block L J H t q) : t ≤ L := by
  have v : t^2 ≤ t^2*q := le_mul_of_one_le_right (sq_nonneg _) (by linarith [p.oq])
  nlinarith [p.ot,p.tt]
lemma Block.lp (p : Block L J H t q) : 0 < L := by linarith [p.lt1]
lemma Block.lb (p : Block L J H t q) : 100 ≤ J := by
  rw [p.eq]
  linarith [one_le_pow₀ (n:=2) p.lt1]
lemma Block.hb (p : Block L J H t q) : 10^30*L*q*t ≤ H := by
  apply le_of_mul_le_mul_right _ p.pt
  rw [p.hh,p.eq]
  linarith only [mul_le_mul_of_nonneg_right p.tt p.lp.le,sq_nonneg L]

lemma Block.h100 (p : Block L J H t q) : 100 ≤ H := by
  have q1 : 1 ≤ q := by linarith [p.oq]
  linarith only [p.hb,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le p.lt1 q1) p.ot]

lemma Block.hp (p : Block L J H t q) : 0 < H := by linarith [p.h100]
lemma Block.limit (p : Block L J H t q) (hc : c ≤ 400*q*t^2) :
    c ≤ J ∧ c*t ≤ H ∧ c ≤ H := by
  have pt := p.pt
  have pq := p.pq
  have lt : L ≤ L^2 := by nlinarith [p.lt1]
  have g : L*t ≤ L*q*t :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right p.lp.le (by linarith [p.oq])) pt.le
  have z : L ≤ L*t := le_mul_of_one_le_right p.lp.le p.ot
  have a : c ≤ 400*L := by linarith only [hc,p.tt]
  exact ⟨by rw [p.eq]; linarith [p.lp],by
    linarith only [p.hb,mul_le_mul_of_nonneg_right a pt.le,g,z,p.lp],
    by linarith only [a,g,z,p.hb,p.lp]⟩

lemma Block.range (p : Block L J H t q) (hk : 1 ≤ k) (kt : k ≤ t) :
    1000 ≤ charge q k ∧ 0 ≤ erosion q t k ∧
    erosion q t k+200*charge q k ≤ 400*q*t^2 ∧
    erosion q t k+200*charge q k ≤ erosion q t (k/2) := by
  have z := le_mul_of_one_le_right p.pq.le (one_le_pow₀ (n:=2) hk)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) kt 2) p.pq.le
  unfold erosion charge
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [z,b,p.oq]

lemma Block.taxes (p : Block L J H t q) (hk : 1 ≤ k) (kt : k ≤ t)
    (hc : c ≤ 400*q*t^2) :
    c+100*charge q k ≤ tax L q t k ∧ 8*tax L q t k ≤ H*k ∧ 1 ≤ tax L q t k := by
  have a : charge q k ≤ q*t^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) kt 2) p.pq.le
  have g := mul_le_mul_of_nonneg_right p.hb (show 0 ≤ k by linarith)
  have u := one_le_mul_of_one_le_of_one_le (by linarith [p.oq] : 1 ≤ q)
    (one_le_mul_of_one_le_of_one_le p.ot hk)
  have z : L ≤ L*(q*(t*k)) := le_mul_of_one_le_right p.lp.le u
  unfold tax
  refine ⟨?_,?_,?_⟩ <;> linarith only [a,hc,g,z,p.tt,p.lt1]

lemma Block.long (p : Block L J H t q) (hk : 1 ≤ k) (kt : k ≤ t) :
    10^14*q^4*k^3 ≤ H := by
  have pt := p.pt
  have a := pow_le_pow_left₀ (show 0 ≤ t^2*q^2 by positivity) p.tl 2
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) kt 3)
    (show 0 ≤ q^4*t by positivity)
  apply le_of_mul_le_mul_right _ pt
  rw [p.hh,p.eq]
  linarith only [a,b,sq_nonneg L]

end ShiftRoth.Pair.Moving
