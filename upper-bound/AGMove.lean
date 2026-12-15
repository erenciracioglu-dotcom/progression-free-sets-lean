import AGPower
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {L J H t q k c w b : ℝ}
variable {G : Type*} [AddCommGroup G] [Fintype G] {T M Q R X A : Finset G} {P : G → Finset G} {a : G}


def Move (F : G → ℝ) (Q T M : Finset G) (L H t q w : ℝ) :=
  ∃ k : ℝ, 1 ≤ k ∧ k ≤ t ∧ ∃ U N, Nearby Q T U ∧ Nearby Q M N ∧
    Paid (size T) (size U) (tax L q t k) ∧ Paid (size M) (size N) (tax L q t k) ∧
    Paid (size T*size M) (size U*size N) (-(H*k/2)) ∧
    Fine (level F (lossFrac t k*(lossFrac t k*w))) U N (q^2)

lemma Move.swap (h : Move (corr A b) Q M T L H t q w) :
    Move (corr A b) Q T M L H t q w := by
  obtain ⟨k,l,u,U,N,x,y,e,f,g,p⟩ := h
  refine ⟨k,l,u,N,U,y,x,f,e,?_,p.swap (level_sym _ _ _)⟩
  rwa [mul_comm (size T),mul_comm (size N)]

theorem spread (p : Block L J H t q) (hk : 1 ≤ k) (kt : k ≤ t)
    (cq : 0 ≤ c) (hc : c ≤ 400*q*t^2) (ht : T.Nonempty) (hm : M.Nonempty)
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (hw : 101/100 ≤ w) (loc : Located Q X) (ax : a ∈ X)
    (pt : ∀ x ∈ X, P x ⊆ T) (rm : R ⊆ M)
    (left : ∀ x ∈ X, Paid (size T) (size (P x)) c) (right : Paid (size M) (size R) c)
    (large : ¬ Small (level (corr A b) w) X T P R a (H*k) (charge q k)) :
    Move (corr A b) Q T M L H t q w := by
  have hx : X.Nonempty := ⟨a,ax⟩
  have hp (x) (h : x ∈ X) := size_pos.mp ((left x h).pos (size_pos.mpr ht))
  have hr := size_pos.mp (right.pos (size_pos.mpr hm))
  have oq : 1 ≤ q := by linarith [p.oq]
  have tk := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le oq p.ot) hk
  have lk := one_le_mul_of_one_le_of_one_le p.lt1 tk
  have lt : 1 ≤ L*(5000*q*t)*k := by linarith only [lk]
  obtain ⟨n,_,nl,nu⟩ := ceil_cost (b:=1) (a:=10^9*q*t*k) (by norm_num) (by linarith only [tk])
  rw [mul_one] at nl nu
  obtain ⟨sml,pow⟩ := high_power p hk kt nl
  have vf := (fraction hk kt).1
  have vp : 0 ≤ lossFrac t k := by linarith
  have wp : 0 ≤ w := by linarith
  have uw : 1 ≤ lossFrac t k*w := by linarith [mul_le_mul_of_nonneg_right vf wp]
  have mo : (lossFrac t k*w)^n ≤ exp (-(100*charge q k))*w^n := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right pow (pow_nonneg wp _)
  unfold Small at large
  let g := exp (H*k)*size T
  have pg : 0 < g := mul_pos (exp_pos _) (size_pos.mpr ht)
  obtain ⟨U,us,N,ns,ug,ng,fin⟩ := grow hx hp hr ha hb pg (exp_pos _)
    wp (by linarith : 0 < lossFrac t k*w) vp (one_le_pow₀ oq) sml mo (le_of_not_ge large)
  have price := ret_cost beta uw p.lp.le (show (n:ℝ) ≤ 400000*(5000*q*t)*k by linarith)
  have paid : Paid (size T) (g*exp (-(100*charge q k))) (-(H*k)+100*charge q k) := by
    rw [Paid.neg_bound,neg_add,neg_neg,exp_add]
    dsimp only [g]
    exact le_of_eq (by ring)
  have u := paid.trans (cost_back (mul_nonneg pg.le (exp_pos _).le) ug price lt)
  have r := right.trans (cost_back (size_nonneg _) ng price lt)
  obtain ⟨x,y,z⟩ := p.taxes hk kt hc
  have l := le_mul_of_one_le_right p.lp.le tk
  unfold tax at x y z
  refine ⟨k,hk,kt,U,N,nearby_image loc ax pt us,?_,?_,?_,?_,fin⟩
  · intro i hi
    obtain ⟨w,d⟩ := loc
    exact ⟨i,rm (ns hi),w-a,d _ ax,w-a,d _ ax,by abel⟩
  · exact u.relax (size_nonneg _) (by unfold tax; linarith only [x,y,z,cq])
  · exact r.relax (size_nonneg _) (by unfold tax; linarith only [hc,l,p.tt,p.lp])
  · exact (u.prod r (size_nonneg _) (size_nonneg _)).relax
      (mul_nonneg (size_nonneg _) (size_nonneg _)) (by linarith only [x,y,z])

#print axioms spread
end ShiftRoth.Pair.Moving
