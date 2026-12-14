import AEThin
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [AddCommGroup G]

variable {Γ : Finset (CharG G)} {r : ℝ}

def pull (e : G ≃+ G) (Γ : Finset (CharG G)) :=
  Γ.image (fun χ => χ.compAddMonoidHom e.symm.toAddMonoidHom)

lemma pull_size (e : G ≃+ G) (Γ : Finset (CharG G)) : size (pull e Γ) = size Γ := by
  unfold size pull
  rw [card_image_of_injective _ (AddChar.compAddMonoidHom_injective_left
    e.symm.toAddMonoidHom e.symm.surjective)]

lemma pull_slack (e : G ≃+ G) (Γ : Finset (CharG G)) : slack (pull e Γ) = slack Γ := by
  have b := pull_size e Γ
  simp only [size,Nat.cast_inj] at b
  simp only [slack,countSteps,b]

variable [Fintype G]

lemma pull_mem (e : G ≃+ G) (x : G) :
    e x ∈ ball (pull e Γ) r ↔ x ∈ ball Γ r := by
  rw [mem_ball,mem_ball]
  constructor
  · intro h χ hχ
    have a := h _ (mem_image_of_mem (fun ψ : CharG G =>
      ψ.compAddMonoidHom e.symm.toAddMonoidHom) hχ)
    simpa using a
  intro h ψ hψ
  obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hψ
  simpa using h χ hχ

lemma pull_ball (e : G ≃+ G) (Γ : Finset (CharG G)) (r : ℝ) :
    ball (pull e Γ) r = (ball Γ r).image e := by
  ext x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [pull_mem,mem_image]
  simp only [e.injective.eq_iff,exists_eq_right]

lemma pull_vol (e : G ≃+ G) (Γ : Finset (CharG G)) (r : ℝ) :
    size (ball (pull e Γ) r) = size (ball Γ r) := by
  rw [pull_ball]
  simp only [size,card_image_of_injective _ e.injective]

lemma Reg.pullback (h : Reg Γ r) (e : G ≃+ G) : Reg (pull e Γ) r := by
  refine ⟨h.pos,h.cap,?_⟩
  rw [pull_slack,pull_vol,pull_vol]
  exact h.reg

omit [Fintype G] in
lemma rankOK.pullback {a : ℝ} (h : rankOK Γ a) (e : G ≃+ G) : rankOK (pull e Γ) a := by
  unfold rankOK
  rw [pull_size]
  exact h

lemma doubled_sub {e : G ≃+ G} (dbl : ∀ x, e x = x+x) (Γ : Finset (CharG G)) (r : ℝ) :
    ball (pull e Γ) r ⊆ ball Γ (2*r) := by
  rw [pull_ball]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [dbl]
  exact ball_add hy hy (by linarith)

#print axioms doubled_sub
end ShiftRoth
