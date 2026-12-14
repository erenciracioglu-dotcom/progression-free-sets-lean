import AELift
import AESigned
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}

omit [Fintype G] in
lemma char_sum {I : Type*} (χ : CharG G) (s : Finset I) (f : I → G) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [χ.map_zero_eq_one]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,χ.map_add_eq_mul,ih]

def space (U W : Finset G) (m : ℕ) := U ×ˢ seqs W m
def value (p : G × (Fin m → G)) := p.1 + ∑ i, p.2 i

lemma space_spec {U W : Finset G} (hu : U.Nonempty) (hw : W.Nonempty)
    (m : ℕ) (χ : CharG G) :
    ∑ p ∈ space U W m, χ (value p) =
      (↑(size (space U W m)):ℂ) * spec U χ * spec W χ ^ m := by
  unfold space value
  rw [sum_product,size_product,size_seqs]
  unfold seqs
  simp_rw [χ.map_add_eq_mul,char_sum,←mul_sum,
    ←prod_univ_sum (κ:=fun _ : Fin m => G) (fun _ => W) (fun _ x => χ x)]
  simp only [prod_const,card_univ,Fintype.card_fin, ←sum_mul, ←spec_sum hw, ←spec_sum hu]
  push_cast
  ring

lemma space_bound {U W : Finset G} (hu : U.Nonempty) (hw : W.Nonempty)
    (m : ℕ) (χ : CharG G) (h : ‖spec W χ‖ ≤ 1/2) :
    ‖∑ p ∈ space U W m, χ (value p)‖ ≤ size (space U W m)*(1/2)^m := by
  rw [space_spec hu hw,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (size_nonneg _),norm_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) h m) (by positivity) (size_nonneg _)
  exact mul_le_of_le_one_right (size_nonneg _) (spec_bound hu χ)

def Room (X W U : Finset G) (m : ℕ) : Prop :=
  ∀ t ∈ seqs W m, ∀ x ∈ X, x-(∑ i, t i) ∈ U

lemma space_lower {U W Z : Finset G} (hz : Z.Nonempty)
    (h : Room Z W U m) {Λ : Finset (CharG G)} (large : ∀ χ ∈ Λ, 1/2 ≤ ‖spec Z χ‖) :
    size W^m * (size Z*exp (size Λ/100)) ≤
    ∑ p ∈ space U W m, riesz Z Λ (value p) := by
  unfold space value
  rw [sum_product,sum_comm,←size_seqs]
  apply bound_sum
  intro t ht
  exact (riesz_lower hz large).trans (move_sum _ (h t ht) (riesz Z Λ) (riesz_nn hz Λ))

lemma dissoc_bound {U W Z : Finset G} (hu : U.Nonempty) (hw : W.Nonempty) (hz : Z.Nonempty)
    (h : Room Z W U m) {Λ : Finset (CharG G)} (large : ∀ χ ∈ Λ, 1/2 ≤ ‖spec Z χ‖)
    (dd : dissoc W Λ) (eq : Λ.card = m) :
    size Z * exp ((m:ℝ)/100) ≤ 2*size U := by
  let δ := size (space U W m)*(1/2)^m
  have s : 0 ≤ δ := mul_nonneg (size_nonneg _) (by positivity)
  have cost : (2:ℝ)^Λ.card * δ ≤ size (space U W m) := by
    unfold δ
    rw [eq,mul_left_comm,←mul_pow]
    norm_num
  have a := riesz_upper hz dd s (space_bound hu hw m) cost
  have b := (space_lower hz h large).trans a
  rw [show size Λ = (m:ℝ) by unfold size; rw [eq], space, size_product, size_seqs] at b
  apply le_of_mul_le_mul_left _ (pow_pos (size_pos.mpr hw) m)
  linarith only [b]

lemma no_more {U W Z : Finset G} (hu : U.Nonempty) (hw : W.Nonempty) (hz : Z.Nonempty)
    (h : Room Z W U m) {Λ : Finset (CharG G)} (large : ∀ χ ∈ Λ, 1/2 ≤ ‖spec Z χ‖)
    (dd : dissoc W Λ) (eq : Λ.card = m) {c : ℝ}
    (cost : Paid (size U) (size Z) c) (lim : 100*(c+3) ≤ (m:ℝ)) : False := by
  have a := dissoc_bound hu hw hz h large dd eq
  have b : 2*exp c < exp ((m:ℝ)/100) := by
    have e : 2 < exp 3 := by linarith [add_one_le_exp 3]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right e (exp_pos c))
    rw [←exp_add,exp_le_exp]
    linarith
  linarith only [mul_lt_mul_of_pos_left b (size_pos.mpr hz),a,cost.le_exp]

#print axioms no_more
end ShiftRoth
