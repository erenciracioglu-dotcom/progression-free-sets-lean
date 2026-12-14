import AECount
import AEGain
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]


variable {Γ : Finset (CharG G)} {a L r t u α : ℝ} {E A : Finset G}

def Increase (E : Finset G) (Γ : Finset (CharG G)) (a t α : ℝ) :=
  ∃ s : ℝ, 1 ≤ s ∧ ∃ Λ : Finset (CharG G), ∃ v, Reg Λ v ∧
    size Λ ≤ size Γ + 10^66*a^7*s ∧ Paid t v (2400*s*log a) ∧
    ∃ F : Finset G, F ⊆ ball Λ v ∧ triples F ≤ triples E ∧
      exp (s/100000)*α ≤ size F / size (ball Λ v)

def Abundant (E : Finset G) (Γ : Finset (CharG G)) (a L t : ℝ) :=
  ∃ r u, Reg Γ r ∧ Reg Γ u ∧ Paid t r (602*log a) ∧ Paid t u (602*log a) ∧
    Paid (size (ball Γ r)*size (ball Γ u)) (triples E) (4*L)

lemma early_increase (sc : Scale L a) (p : 0 < α) (h : Reg Γ r)
    (cost : Paid t r (602*log a)) (hit : ∃ x, 10001/10000*α ≤ freq E (ball Γ r) x) :
    Increase E Γ a t α := by
  obtain ⟨x,hx⟩ := hit
  have ha := sc.pos
  refine ⟨1,le_rfl,Γ,r,h,le_add_of_nonneg_right (by positivity),
    cost.relax h.pos.le (by linarith only [sc.log_nn]),slice E (ball Γ r) x,slice_sub _ _ _,
    slice_triples _ _ _,?_⟩
  have z : exp (1/100000) ≤ 10001/10000 :=
    (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/100000) (by norm_num)).trans
      (by norm_num)
  exact (mul_le_mul_of_nonneg_right z p.le).trans hx

lemma boost_freq {s v : ℝ} (hs : 1 ≤ s) (p : 0 < α)
    (h : Reg Γ r) (ha : A.Nonempty) (a1 : 1999/2000*α ≤ size A / size (ball Γ r))
    {Λ : Finset (CharG G)} {x : G}
    (gain : 1001/1000*exp (s/100) ≤
        size (ball Γ r)*avg (ball Λ v) (fun y => mass A (x+y))) :
    exp (s/100000)*α ≤ freq A (ball Λ v) x := by
  have g := freq_gain (size_pos.mpr h.ne) ha a1 (by positivity) gain
  have u : exp (s/100000) ≤ exp (s/100) := exp_le_exp.mpr (by linarith)
  linarith only [g,mul_le_mul_of_nonneg_right u p.le,mul_nonneg (exp_pos (s/100)).le p.le]

theorem alternatives (sc : Scale L a) (rk : rankOK Γ a)
    {e : G ≃+ G} (dbl : ∀ x, e x = x+x) (reg : Reg Γ t)
    (sub : E ⊆ ball Γ t) (large : 2*exp (-L) ≤ α)
    (den : α ≤ size E / size (ball Γ t)) :
    Increase E Γ a t α ∨ Abundant E Γ a L t := by
  obtain ⟨r,h⟩ := narrow sc rk reg
  obtain ⟨u,k⟩ := narrow sc rk h.reg
  have p : 0 < α := by linarith [exp_pos (-L)]
  have d := (le_div_iff₀ (size_pos.mpr reg.ne)).mp den
  have pe := (mul_pos p (size_pos.mpr reg.ne)).trans_le d
  have w : 100000000*size (ball Γ (t+slack Γ*t))*α ≤ 100000001*size E := by
    linarith only [mul_le_mul_of_nonneg_right reg.stable p.le,d]
  have guard : ∀ y ∈ E, ∀ z ∈ ball Γ r, y-z ∈ ball Γ (t+slack Γ*t) := by
    intro y hy z hz
    exact ball_sub (sub hy) hz (by linarith only [h.gap sc,h.reg.pos])
  have cr : Paid t r (602*log a) := h.cost.relax h.reg.pos.le (by linarith only [sc.log_nn])
  have cu : Paid t u (602*log a) := (h.cost.trans k.cost).relax k.reg.pos.le (by linarith)
  rcases two_windows p w pe h.reg.ne k.reg.ne guard
    (fun y hy z hz => guard y hy z (ball_mono _ k.le hz)) with hit|hit|⟨x,hx,hy⟩
  · exact Or.inl (early_increase sc p h.reg cr hit)
  · exact Or.inl (early_increase sc p k.reg cu hit)
  let A := slice E (ball Γ r) x
  let D := slice E (ball Γ u) x
  have b : exp (-L) ≤ 1999/2000*α := by linarith
  have a1 : exp (-L) ≤ size A / size (ball Γ r) := b.trans hx
  have a2 : exp (-L) ≤ size D / size (ball Γ u) := b.trans hy
  have hr := size_pos.mpr h.reg.ne
  have hu := size_pos.mpr k.reg.ne
  have ha : A.Nonempty := size_pos.mp ((mul_pos (exp_pos _) hr).trans_le ((le_div_iff₀ hr).mp a1))
  have hd : D.Nonempty := size_pos.mp ((mul_pos (exp_pos _) hu).trans_le ((le_div_iff₀ hu).mp a2))
  by_cases few : size (ball Γ r)*avg (D.image e) (sumK (mass A)) ≤ 1/2
  · have gc : exp (-L) ≤ size (D.image e) / size (ball (pull e Γ) u) := by
      rw [pull_vol,show size (D.image e) = size D by simp only [size,card_image_of_injective _ e.injective]]
      exact a2
    have subc : D.image e ⊆ ball (pull e Γ) u := by
      rw [pull_ball]
      exact image_mono _ (slice_sub _ _ _)
    obtain ⟨s,hs,_,Λ,v,hv,card,price,y,good⟩ := local_gain sc rk dbl h.reg k ha
      (slice_sub _ _ _) (hd.image e) subc a1 gc few
    refine Or.inl ⟨s,hs,Λ,v,hv,card,?_,slice A (ball Λ v) y,slice_sub _ _ _,
      (slice_triples _ _ _).trans (slice_triples E (ball Γ r) x),boost_freq hs p h.reg ha hx good⟩
    apply (h.cost.trans price).relax hv.pos.le
    linarith only [sc.log_nn,mul_le_mul_of_nonneg_right hs sc.log_nn]
  exact Or.inr ⟨r,u,h.reg,k.reg,cr,cu,many dbl sc hr hu ha hd a1 a2
    (slice_apCount E (ball Γ r) (ball Γ u) x) (le_of_not_ge few)⟩

#print axioms alternatives
end ShiftRoth
