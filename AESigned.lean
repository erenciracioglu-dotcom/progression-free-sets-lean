import Mathlib.Tactic.LinearCombination
import AEPeak
noncomputable section
namespace ShiftRoth
open Finset
open scoped Classical ComplexConjugate

variable {G I : Type*} [Fintype G] [AddCommGroup G]

def Signed (Λ : Finset (CharG G)) (χ : CharG G) :=
  ∃ f : CharG G → CharG G, (∀ ψ ∈ Λ, f ψ = ψ ∨ f ψ = ψ⁻¹) ∧ χ = ∏ ψ ∈ Λ, f ψ

omit [Fintype G] in
lemma signed_add {Λ : Finset (CharG G)} {χ ψ θ : CharG G} (h : χ ∉ Λ)
    (s : Signed Λ ψ) (v : θ = χ ∨ θ = χ⁻¹) : Signed (insert χ Λ) (θ*ψ) := by
  obtain ⟨f,hf,rfl⟩ := s
  let g := fun x => if x = χ then θ else f x
  refine ⟨g,?_,?_⟩
  · intro x hx
    by_cases eq : x = χ
    · subst x
      simpa [g] using v
    · simpa [g,eq] using hf x ((mem_insert.mp hx).resolve_left eq)
  · rw [prod_insert h]
    have t : g χ = θ := by simp [g]
    rw [t]
    congr 1
    exact prod_congr rfl fun x hx => by
      have ne : x ≠ χ := fun k => h (k ▸ hx)
      simp [g,ne]

def dissoc (W : Finset G) (Λ : Finset (CharG G)) : Prop :=
  ∀ S ⊆ Λ, S.Nonempty → ∀ ψ, Signed S ψ → ‖spec W ψ‖ ≤ 1/2

def waveTest (Z : Finset G) (Ω : Finset I) (p : I → G) (Λ : Finset (CharG G)) (ψ : CharG G) :=
  ∑ i ∈ Ω, ψ (p i) * ((∏ χ ∈ Λ, wave Z χ (p i) : ℝ):ℂ)

lemma wave_split (Z : Finset G) (χ : CharG G) (x : G) :
    2*(wave Z χ x:ℂ) = bias Z χ * χ x + conj (bias Z χ) * χ⁻¹ x := by
  unfold wave
  rw [AddChar.inv_apply,char_neg,←map_mul,Complex.add_conj]
  push_cast
  rfl

lemma test_split (Z : Finset G) (Ω : Finset I) (p : I → G) {Λ : Finset (CharG G)}
    {χ : CharG G} (h : χ ∉ Λ) (ψ : CharG G) :
    2 * waveTest Z Ω p (insert χ Λ) ψ =
      bias Z χ * waveTest Z Ω p Λ (ψ*χ) +
      conj (bias Z χ) * waveTest Z Ω p Λ (ψ*χ⁻¹) := by
  unfold waveTest
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [prod_insert h,Complex.ofReal_mul,mul_apply,mul_apply]
  have a := wave_split Z χ (p i)
  linear_combination
    (ψ (p i) * ((∏ χ ∈ Λ, wave Z χ (p i) : ℝ):ℂ)) * a

lemma test_bound {Z : Finset G} (hz : Z.Nonempty) {Ω : Finset I} {p : I → G}
    {Λ : Finset (CharG G)} {ψ : CharG G} {δ : ℝ}
    (h : ∀ η, Signed Λ η → ‖∑ i ∈ Ω, (ψ*η) (p i)‖ ≤ δ) :
    ‖waveTest Z Ω p Λ ψ‖ ≤ δ := by
  induction Λ using Finset.induction_on generalizing ψ with
  | empty =>
    have s : Signed (∅ : Finset (CharG G)) 1 := ⟨id,fun _ _ => .inl rfl,by simp⟩
    simpa [waveTest] using h 1 s
  | @insert χ Λ hχ ih =>
    have a : ‖waveTest Z Ω p Λ (ψ*χ)‖ ≤ δ := by
      apply ih
      intro η he
      rw [mul_assoc]
      exact h _ (signed_add hχ he (.inl rfl))
    have b : ‖waveTest Z Ω p Λ (ψ*χ⁻¹)‖ ≤ δ := by
      apply ih
      intro η he
      rw [mul_assoc]
      exact h _ (signed_add hχ he (.inr rfl))
    have c := norm_add_le (bias Z χ * waveTest Z Ω p Λ (ψ*χ))
      (conj (bias Z χ) * waveTest Z Ω p Λ (ψ*χ⁻¹))
    rw [←test_split Z Ω p hχ ψ,norm_mul,norm_mul,norm_mul,Complex.norm_conj] at c
    have w := mul_le_mul_of_nonneg_left a (norm_nonneg (bias Z χ))
    have v := mul_le_mul_of_nonneg_left b (norm_nonneg (bias Z χ))
    have d := mul_le_mul_of_nonneg_right (bias_bound hz χ) ((norm_nonneg _).trans a)
    norm_num at c
    linarith only [c,w,v,d,(norm_nonneg _).trans a]

theorem riesz_upper {Z W : Finset G} (hz : Z.Nonempty) {Ω : Finset I} {p : I → G}
    {Λ : Finset (CharG G)} (h : dissoc W Λ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (small : ∀ ψ, ‖spec W ψ‖ ≤ 1/2 → ‖∑ i ∈ Ω, ψ (p i)‖ ≤ δ)
    (cost : (2:ℝ)^Λ.card * δ ≤ size Ω) :
    (∑ i ∈ Ω, riesz Z Λ (p i)) ≤ 2*size Ω := by
  have a (S : Finset (CharG G)) (hs : S ∈ Λ.powerset) :
      (∑ i ∈ Ω, ∏ χ ∈ S, wave Z χ (p i)) ≤
        (if S = ∅ then size Ω else 0) + δ := by
    by_cases hS : S = ∅
    · subst S
      simpa [size] using hδ
    · rw [ite_eq_right hS,zero_add]
      have b : ‖waveTest Z Ω p S 1‖ ≤ δ := by
        apply test_bound hz
        intro η he
        rw [one_mul]
        exact small η (h S (mem_powerset.mp hs) (nonempty_iff_ne_empty.mpr hS) η he)
      have e : waveTest Z Ω p S 1 = (↑(∑ i ∈ Ω, ∏ χ ∈ S, wave Z χ (p i) : ℝ) : ℂ) := by
        simp only [waveTest,one_apply,one_mul,Complex.ofReal_sum]
      rw [e,Complex.norm_real,Real.norm_eq_abs] at b
      exact le_trans (le_abs_self _) b
  have up := sum_le_sum a
  rw [sum_add_distrib,sum_ite_eq',sum_size_mul] at up
  have trg : (∅ : Finset (CharG G)) ∈ Λ.powerset := mem_powerset.mpr (empty_subset _)
  rw [ite_eq_left trg,show size Λ.powerset = (2:ℝ)^Λ.card by simp [size]] at up
  unfold riesz
  simp_rw [prod_one_add]
  rw [sum_comm]
  linarith only [up,cost]

#print axioms riesz_upper
end ShiftRoth
