import AGBlock
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {L J H t q k θ c C : ℝ}

lemma log_two_min : (1:ℝ)/2 ≤ log 2 := by
  rw [le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
  exact (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).trans (by norm_num)

def Valid (q k θ : ℝ) := unitErr q ≤ θ ∧ θ*q +100*unitErr q*log k ≤ 2*unitErr q*q

lemma unit_pos (pq : 0 < q) : 0 < unitErr q := by
  unfold unitErr eps
  positivity

lemma Valid.start (p : Block L J H t q) : Valid q t (unitErr q) :=
  ⟨le_rfl,by linarith only [mul_le_mul_of_nonneg_left p.gap (unit_pos p.pq).le]⟩

lemma Valid.up (h : Valid q k θ) (pq : 0 < q) (hk : 1 ≤ k) :
    θ ≤ 2*unitErr q := by
  apply le_of_mul_le_mul_right _ pq
  linarith only [h.2,mul_nonneg (unit_pos pq).le (log_nonneg hk)]

lemma Valid.next (h : Valid q k θ) (pq : 0 < q) (hk : 1 ≤ k) :
    Valid q (k/2) ((1+20*(1/q))*θ) := by
  have tn := h.up pq hk
  have tp := unit_pos pq
  have a : (1+20*(1/q))*θ*q = θ*q+20*θ := by field_simp
  refine ⟨h.1.trans (le_mul_of_one_le_left (by linarith [h.1]) (by
    linarith [show 0 < 1/q by positivity])),?_⟩
  rw [a,log_div (by linarith) (by norm_num)]
  linarith only [h.2,tn,tp,mul_le_mul_of_nonneg_left log_two_min tp.le]

lemma Valid.cap (h : Valid q k θ) (pq : 0 < q) (hk : 1 ≤ k) : θ ≤ (1/q)^2/10000 := by
  apply (h.up pq hk).trans
  unfold unitErr eps
  field_simp
  norm_num

lemma Block.sample_len (p : Block L J H t q) (hk : 1 ≤ k) (kt : k ≤ t) (v : Valid q k θ)
    (ch : c ≤ H) (bc : charge q k ≤ C) (cu : C ≤ 2*H*k) :
    ∃ m : ℕ, Tune (1/q) (charge q k) θ m ∧ 20*(C+c) ≤ m*(1/q*charge q k) ∧
      charge q k+(2+m*((C+c)+(C+c)))+2 ≤ 2000*H^2 := by
  have kp : 0 < k := by linarith
  have pq := p.pq
  have k1 : k ≤ H := by
    have u := mul_le_mul_of_nonneg_right p.lt1 pq.le
    rw [one_mul] at u
    have g : q*t ≤ L*q*t := mul_le_mul_of_nonneg_right u p.pt.le
    have i : t ≤ q*t := le_mul_of_one_le_left p.pt.le (by linarith [p.oq])
    linarith only [p.hb,g,i,kt,hk]
  obtain ⟨m,nm,l,u⟩ := ceil_cost (b:=k) (a:=100*H) kp (by linarith [p.hp])
  have a := p.long hk kt
  have mh : 10^14*q^4*k^2 ≤ (m:ℝ) := by
    apply le_of_mul_le_mul_right _ kp
    linarith only [a,l,p.hp]
  have hi := le_mul_of_one_le_right p.hp.le hk
  have lim : C+c ≤ 3*H*k := by linarith
  have h1 : 1/q*charge q k = k^2 := by unfold charge; field_simp
  refine ⟨m,⟨by positivity,(div_le_iff₀ pq).mpr (by linarith [p.oq]),
    by rw [h1]; exact one_le_pow₀ hk,(unit_pos pq).trans_le v.1,v.cap pq hk,?_⟩,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left v.1 (Nat.cast_nonneg _)) (show 0 ≤ 1/q by positivity))
    unfold unitErr eps charge
    field_simp
    linarith only [mh,show 0 ≤ q^4*k^2 by positivity]
  · rw [h1]
    linarith only [lim,mul_le_mul_of_nonneg_right l kp.le,mul_nonneg p.hp.le kp.le]
  have h2 : H ≤ H^2 := by nlinarith [p.h100]
  linarith only [bc,cu,lim,mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right u p.hp.le,mul_le_mul_of_nonneg_left k1 p.hp.le,p.h100,h2]

lemma next_price (h : 2 < k) {H : ℝ} :
    2000*H^2+reserve H (k/2) ≤ reserve H k := by
  unfold reserve
  rw [log_div (by linarith) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left log_two_min (sq_nonneg H),sq_nonneg H]

lemma last_price (p : Block L J H t q) (hk : 1 ≤ k) (ku : k ≤ 2)
    (hc : c ≤ 400*q*t^2) :
    2000*H^2+4+2*10^15*(J*c+H*k*(H*k+c)) ≤ reserve H k := by
  have hp := p.hp
  have kp : 0 < k := by linarith
  have l := p.limit hc
  have j : J*c ≤ H^2 := by
    linarith only [mul_le_mul_of_nonneg_left l.2.1 hp.le,congrArg (·*c) p.hh,sq_nonneg H]
  have e : H*k*(H*k+c) ≤ 2*H*(3*H) := by
    have r : H*k ≤ 2*H := by linarith only [mul_le_mul_of_nonneg_left ku hp.le]
    calc
      _ ≤ H*k*(3*H) := mul_le_mul_of_nonneg_left (by linarith [l.2.2]) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right r (by positivity)
  unfold reserve
  linarith only [j,e,mul_nonneg (sq_nonneg H) (log_nonneg hk),
    one_le_pow₀ (n:=2) (by linarith [p.h100] : 1 ≤ H)]

end ShiftRoth.Pair.Moving
