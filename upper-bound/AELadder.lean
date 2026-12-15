import AEThin
import AERestart
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]

variable {Γ : Finset (CharG G)} {r u q a L : ℝ}

omit [Fintype G] in
lemma translate_ne {U : Finset G} (x : G) (h : U.Nonempty) :
    (translate U x).Nonempty := by
  rw [←size_pos,size_translate,size_pos]
  exact h

lemma reg_band (sc : Scale L a) (hr : Reg Γ r) (hu : Thin Γ a r u) (hq : Thin Γ a u q) :
    Band (ball Γ r) (ball Γ u) (ball Γ q) L := by
  have up := hu.reg.pos
  have qp := hq.reg.pos
  have gap := hu.gap sc
  have sm := hq.gap sc
  have big := hq.small _ sc.gap
  have small : 0 ≤ slack Γ*u := mul_nonneg (slack_pos Γ).le up.le
  refine ⟨hr.ne,hu.reg.ne,ball Γ (u-slack Γ*u),ball Γ (r+slack Γ*r),hu.reg.minus,
    hr.up,hu.reg.down,?_,?_⟩
  · intro y hy d hd
    exact ball_sub hy hd (by linarith only [gap,up,small])
  intro R hR hL x
  let A := fun t : ℝ => translate (ball Γ (u-slack Γ*u+2*t*q)) x
  refine ⟨A,⟨hr.ne,translate_ne _ hu.reg.ne,hq.reg.ne,ball_sym _ _,?_,?_,?_,?_⟩,?_⟩
  · intro t _ h
    apply translate_sub
    apply ball_mono
    linarith only [big,mul_le_mul_of_nonneg_right (h.trans (by linarith : 2*R ≤ 2*L)) qp.le,
      mul_nonneg sc.lp.le qp.le]
  · intro t k _ _ hk _ y hy z hz b hb
    apply translate_mem.mpr
    rw [show b+(y-z)-x = b-x+(y-z) by abel]
    exact ball_add (translate_mem.mp hb) (ball_sub hy hz le_rfl)
      (by linarith only [mul_le_mul_of_nonneg_right hk qp.le])
  · refine ⟨translate (ball Γ (u+slack Γ*u)) x,?_,?_⟩
    · rw [size_translate,size_translate]
      exact hu.reg.up
    intro z hz y hy
    apply translate_mem.mpr
    rw [show y+z-x = y-x+z by abel]
    exact ball_add (translate_mem.mp hy) hz (by linarith only [qp,sm])
  · refine ⟨ball Γ (r+slack Γ*r),hr.up,?_⟩
    intro y hy z hz d hd
    rw [show y-z = y-x-(z-x) by abel]
    exact ball_add hd (ball_sub (translate_mem.mp hy) (translate_mem.mp hz) le_rfl)
      (by linarith only [gap,up])
  simp [A]

/-- Common sequence of the local windows, independent of the accuracy chosen during sampling. -/
theorem ladder (sc : Scale L a) (rk : rankOK Γ a) (hr : Reg Γ r) :
    ∃ D Q : ℕ → Finset G, D 0 = ball Γ r ∧
      (∀ i, Band (D i) (D (i+1)) (Q i) L) ∧
      ∀ i, ∃ v, Q i = ball Γ v ∧ Reg Γ v ∧
        Paid r v (((i:ℝ)+2)*(301*log a)) := by
  let T := {x : ℝ // Reg Γ x}
  have step : ∀ x : T, ∃ y : T, Thin Γ a x.val y.val := by
    intro x
    obtain ⟨y,hy⟩ := narrow sc rk x.property
    exact ⟨⟨y,hy.reg⟩,hy⟩
  choose f hf using step
  let w : ℕ → T := Nat.rec ⟨r,hr⟩ (fun _ x => f x)
  have t (i : ℕ) : Thin Γ a (w i).val (w (i+1)).val := hf (w i)
  have price (i : ℕ) : Paid r (w i).val ((i:ℝ)*(301*log a)) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact Paid.refl _
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact ih.trans (t i).cost
  refine ⟨(fun i => ball Γ (w i).val),(fun i => ball Γ (w (i+2)).val),rfl,
    fun i => reg_band sc (w i).property (t i) (t (i+1)),?_⟩
  intro i
  refine ⟨_,rfl,(w (i+2)).property,?_⟩
  simpa only [Nat.cast_add,Nat.cast_ofNat] using price (i+2)

#print axioms ladder
end ShiftRoth
