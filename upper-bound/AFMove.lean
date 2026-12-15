import AFParameters
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical


variable {L J H t k c w b : ℝ}
variable {G : Type*} [AddCommGroup G] [Fintype G] {T M Q P X A : Finset G}

def Nearby (Q T U : Finset G) := ∀ z ∈ U, ∃ i ∈ T, ∃ x ∈ Q, ∃ y ∈ Q, z = i+(x-y)

def Move (F : G → ℝ) (Q T M : Finset G) (L H t w : ℝ) :=
  ∃ k : ℝ, 1 ≤ k ∧ k ≤ t ∧ ∃ U N, Nearby Q T U ∧ Nearby Q M N ∧
    Paid (size T) (size U) (tax L t k) ∧ Paid (size M) (size N) (tax L t k) ∧
    Paid (size T*size M) (size U*size N) (-(H*k/2)) ∧
    Fine (level F (lossFrac (t^2) k*(lossFrac (t^2) k*w))) U N t

lemma Move.swap (h : Move (corr A b) Q M T L H t w) :
    Move (corr A b) Q T M L H t w := by
  obtain ⟨k,l,u,U,N,x,y,e,f,g,p⟩ := h
  refine ⟨k,l,u,N,U,y,x,f,e,?_,p.swap (level_sym _ _ _)⟩
  rwa [mul_comm (size T),mul_comm (size N)]

omit [Fintype G] in
lemma near_shift {U : Finset G} (us : U ⊆ (X ×ˢ P).image plus)
    (sub : X ⊆ (Q ×ˢ Q).image (fun p => p.1-p.2)) (pt : P ⊆ T) :
    Nearby Q T U := by
  intro z hz
  obtain ⟨⟨d,i⟩,p,rfl⟩ := mem_image.mp (us hz)
  obtain ⟨hd,hi⟩ := mem_product.mp p
  obtain ⟨⟨x,y⟩,c,e⟩ := mem_image.mp (sub hd)
  obtain ⟨hx,hy⟩ := mem_product.mp c
  exact ⟨i,pt hi,x,hx,y,hy,congrArg (i+·) e.symm⟩

lemma move_cost {x y z a : ℝ} (e : 0 ≤ x) (f : Paid y x c)
    (h : x*exp (H*k)*exp (-(100*weakCost t k))*a/8 ≤ z)
    (p : exp (-(400000*L*(500*t^4)*k)) ≤ a) (lt : 1 ≤ L*(500*t^4)*k) :
    Paid y z (c+(-(H*k)+100*weakCost t k)+1000000*L*(500*t^4)*k) := by
  have q : Paid x (x*exp (H*k)*exp (-(100*weakCost t k))) (-(H*k)+100*weakCost t k) := by
    rw [Paid.neg_bound,neg_add,neg_neg,exp_add]
    exact le_of_eq (by ring)
  exact (f.trans q).trans (cost_back (by positivity) h p lt)

theorem spread (p : Block L J H t) (hk : 1 ≤ k) (kt : k ≤ t)
    (hc : c ≤ 40000*t^4) (ht : T.Nonempty) (hm : M.Nonempty)
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (hw : 101/100 ≤ w) (q : (0:G) ∈ Q)
    (hx : X.Nonempty) (sub : X ⊆ (Q ×ˢ Q).image (fun p => p.1-p.2))
    (pt : P ⊆ T) (left : Paid (size T) (size P) c)
    (large : ¬Small (level (corr A b) w) X P M (H*k) (weakCost t k)) :
    Move (corr A b) Q T M L H t w := by
  have hp := size_pos.mp (left.pos (size_pos.mpr ht))
  have tk := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=4) p.ot) hk
  have lk := one_le_mul_of_one_le_of_one_le p.lt1 tk
  have lt : 1 ≤ L*(500*t^4)*k := by linarith only [lk]
  obtain ⟨n,_,nl,nu⟩ := ceil_cost (b:=1) (a:=10^8*t^4*k) (by norm_num) (by linarith only [tk])
  rw [mul_one] at nl nu
  obtain ⟨sml,pow⟩ := high_power hk kt nl
  have vf := (fraction hk (show k ≤ t^2 by nlinarith [p.ot])).1
  have vp : 0 ≤ lossFrac (t^2) k := by linarith
  have wp : 0 ≤ w := by linarith
  have uw : 1 ≤ lossFrac (t^2) k*w := by linarith [mul_le_mul_of_nonneg_right vf wp]
  have mo : (lossFrac (t^2) k*w)^n ≤ exp (-(100*weakCost t k))*w^n := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right pow (pow_nonneg wp _)
  unfold Small at large
  obtain ⟨U,us,N,ns,ug,ng,fin⟩ := grow hx hp hm ha hb (exp_pos (H*k)) (exp_pos _)
    wp (by linarith : 0 < lossFrac (t^2) k*w) vp p.ot sml mo (le_of_not_ge large)
  have price := ret_cost beta uw p.lp.le (show (n:ℝ) ≤ 400000*(500*t^4)*k by linarith)
  have u := move_cost (size_nonneg _) left ug price lt
  have r := cost_back (size_nonneg _) ng price lt
  obtain ⟨x,y,z⟩ := p.taxes hk kt hc
  unfold tax at *
  refine ⟨k,hk,kt,U,N,near_shift us sub pt,?_,u.relax (size_nonneg _) (by unfold tax; linarith only [x,y,z]),
    r.relax (size_nonneg _) (by unfold tax; linarith only [z]),?_,fin⟩
  · intro i hi
    exact ⟨i,ns hi,0,q,0,q,by simp⟩
  · exact (u.prod r (size_nonneg _) (size_nonneg _)).relax
      (mul_nonneg (size_nonneg _) (size_nonneg _)) (by linarith)

#print axioms spread
end ShiftRoth.Pair
