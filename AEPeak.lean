import AEFourier
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate

variable {G : Type*} [Fintype G] [AddCommGroup G]

lemma spec_sum {Z : Finset G} (hz : Z.Nonempty) (χ : CharG G) :
    (size Z : ℂ) * spec Z χ = ∑ x ∈ Z, χ x := by
  unfold spec coeff
  rw [mul_sum]
  calc
    _ = ∑ x, if x ∈ Z then χ x else 0 := by
      apply sum_congr rfl
      intro x _
      have a : (size Z:ℂ) ≠ 0 := by exact_mod_cast (size_pos.mpr hz).ne'
      by_cases h : x ∈ Z
      · simp [mass,flag,h,a]
      · simp [mass,flag,h]
    _ = _ := by rw [←sum_filter]; simp

def bias (Z : Finset G) (χ : CharG G) := conj (spec Z χ) / 8
def wave (Z : Finset G) (χ : CharG G) (x : G) : ℝ := (bias Z χ * χ x).re
def riesz (Z : Finset G) (Λ : Finset (CharG G)) (x : G) :=
  ∏ χ ∈ Λ, (1 + wave Z χ x)

lemma bias_bound {Z : Finset G} (hz : Z.Nonempty) (χ : CharG G) :
    ‖bias Z χ‖ ≤ 1/8 := by
  unfold bias
  rw [norm_div,Complex.norm_conj]
  norm_num
  linarith [spec_bound hz χ]

lemma wave_le {Z : Finset G} (hz : Z.Nonempty) (χ : CharG G) (x : G) :
    |wave Z χ x| ≤ 1/8 := by
  apply le_trans (Complex.abs_re_le_norm _)
  rw [norm_mul,char_norm,mul_one]
  exact bias_bound hz χ

lemma wave_mean {Z : Finset G} (hz : Z.Nonempty) (χ : CharG G)
    (h : 1/2 ≤ ‖spec Z χ‖) :
    size Z / 32 ≤ ∑ x ∈ Z, wave Z χ x := by
  unfold wave bias
  rw [← Complex.re_sum,←mul_sum,←spec_sum hz]
  rw [show conj (spec Z χ)/8*((size Z:ℂ)*spec Z χ) =
    (size Z:ℂ)*(spec Z χ * conj (spec Z χ)) / 8 by ring]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have eq : (size Z:ℂ)*(↑(‖spec Z χ‖^2:ℝ))/8 =
      (↑(size Z * ‖spec Z χ‖^2 / 8 : ℝ) : ℂ) := by push_cast; rfl
  rw [eq,Complex.ofReal_re]
  have a : 1/4 ≤ ‖spec Z χ‖^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left a (size_nonneg Z)]

lemma exp_wave {x : ℝ} (hx : |x| ≤ 1/8) : exp (x-1/48) ≤ 1+x := by
  have q := abs_le.mp hx
  have v := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at v
  rw [show x-1/48 = -(1/48-x) by ring,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp (1/48-x)) (by linarith : 0 ≤ 1+x)
  nlinarith

lemma riesz_nn {Z : Finset G} (hz : Z.Nonempty) (Λ : Finset (CharG G)) (x : G) :
    0 ≤ riesz Z Λ x := by
  apply prod_nonneg
  intro χ _
  linarith [(abs_le.mp (wave_le hz χ x)).1]

lemma riesz_lower {Z : Finset G} (hz : Z.Nonempty) {Λ : Finset (CharG G)}
    (h : ∀ χ ∈ Λ, 1/2 ≤ ‖spec Z χ‖) :
    size Z * exp (size Λ/100) ≤ ∑ x ∈ Z, riesz Z Λ x := by
  let f := fun x => ∑ χ ∈ Λ, (wave Z χ x - 1/48)
  let c := size Λ/100
  have high : size Z * c ≤ ∑ x ∈ Z, f x := by
    unfold f c
    rw [sum_comm]
    have a : ∀ χ ∈ Λ, size Z * (1/100) ≤ ∑ x ∈ Z, (wave Z χ x - 1/48) := by
      intro χ hχ
      rw [sum_sub_distrib,sum_size_mul]
      linarith [wave_mean hz χ (h _ hχ),size_nonneg Z]
    exact le_trans (le_of_eq (by ring)) (bound_sum a)
  have step (x : G) : (f x-c+1)*exp c ≤ riesz Z Λ x := by
    apply le_trans (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le)
    rw [←exp_add,sub_add_cancel]
    unfold f riesz
    rw [exp_sum]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun χ _ => exp_wave (wave_le hz χ x))
  apply le_trans _ (sum_le_sum (s:=Z) (fun x _ => step x))
  rw [←sum_mul,sum_add_distrib,sum_sub_distrib,sum_size_mul,sum_size_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

#print axioms riesz_lower
end ShiftRoth
