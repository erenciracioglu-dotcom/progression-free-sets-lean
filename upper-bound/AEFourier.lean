import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import AECorr

noncomputable section
namespace ShiftRoth
open Finset
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
abbrev CharG (G : Type*) [AddCommGroup G] := AddChar G ℂ

def coeff (f : G → ℝ) (χ : CharG G) := ∑ x, (f x : ℂ) * χ x
def spec (X : Finset G) := coeff (mass X)

lemma char_norm (χ : CharG G) (x : G) : ‖χ x‖ = 1 := AddChar.norm_apply _ _
lemma char_neg (χ : CharG G) (x : G) : χ (-x) = conj (χ x) :=
  (χ.map_neg_eq_inv x).trans (χ.inv_apply_eq_conj x)
lemma char_sub (χ : CharG G) (x y : G) : χ (x-y) = χ x * conj (χ y) := by
  rw [sub_eq_add_neg,χ.map_add_eq_mul,char_neg]

lemma char_dist (χ : CharG G) (x y : G) : ‖χ (x-y)-1‖ = ‖χ x - χ y‖ := by
  have h : χ y ≠ 0 := by
    intro v
    have := char_norm χ y
    rw [v,norm_zero] at this
    exact zero_ne_one this
  rw [χ.map_sub_eq_div,div_sub_one h,norm_div,char_norm,div_one]

lemma coeff_sub (f g : G → ℝ) (χ : CharG G) :
    coeff (fun i => f i-g i) χ = coeff f χ - coeff g χ := by
  simp only [coeff,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

lemma coeff_shift (f : G → ℝ) (χ : CharG G) (a : G) :
    coeff (fun i => f (i+a)) χ = coeff f χ * conj (χ a) := by
  calc
    _ = ∑ x, ((f (x+a):ℂ) * χ (x+a)) * conj (χ a) := by
      apply sum_congr rfl
      intro x _
      rw [mul_assoc,←char_sub,add_sub_cancel_right]
    _ = _ := by
      rw [←sum_mul]
      exact congrArg (· * conj (χ a)) (Equiv.sum_comp (Equiv.addRight a)
        (fun x => (f x:ℂ)*χ x))

lemma coeff_bound {f : G → ℝ} (h : ∀ i, 0 ≤ f i) (χ : CharG G) :
    ‖coeff f χ‖ ≤ ∑ x, f x := by
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro i _
  rw [norm_mul,char_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h i)]

lemma spec_bound {A : Finset G} (ha : A.Nonempty) (χ : CharG G) :
    ‖spec A χ‖ ≤ 1 :=
  (coeff_bound (mass_nn A) χ).trans_eq (mass_one ha)

lemma orth_sum (x y : G) :
    ∑ χ : CharG G, χ (x-y) = if x=y then (Fintype.card G : ℂ) else 0 := by
  rw [AddChar.sum_apply_eq_ite, sub_eq_zero]

lemma coeff_sq (f : G → ℝ) (χ : CharG G) :
    ((‖coeff f χ‖^2:ℝ):ℂ) = ∑ x, ∑ y, ((f x:ℂ)*(f y:ℂ))*χ (x-y) := by
  rw [Complex.sq_norm,← Complex.mul_conj]
  unfold coeff
  rw [map_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [map_mul,Complex.conj_ofReal,char_sub]
  ring

lemma parseval (f : G → ℝ) :
    (∑ χ : CharG G, ‖coeff f χ‖^2) = (Fintype.card G:ℝ) * ∑ x, (f x)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
  simp_rw [coeff_sq]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [←mul_sum,orth_sum]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,Complex.ofReal_pow]
  ring

#print axioms parseval
end ShiftRoth
