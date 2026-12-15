import AEFourier
noncomputable section
namespace ShiftRoth
open Finset
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]

def walk (Z : Finset G) (f : G → ℝ) (x : G) :=
  avg Z (fun y => avg Z (fun z => f (x+(y-z))))

def smooth (Z : Finset G) (f : G → ℝ) : ℕ → G → ℝ
  | 0 => f
  | n+1 => walk Z (smooth Z f n)

lemma coeff_avg {I : Type*} (A : Finset I) [Fintype I] (F : I → G → ℝ) (χ : CharG G) :
    coeff (fun x => avg A (fun i => F i x)) χ =
      ∑ i, (mass A i : ℂ) * coeff (F i) χ := by
  simp only [coeff,←mass_avg,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_assoc _ _ _))

lemma coeff_walk (Z : Finset G) (f : G → ℝ) (χ : CharG G) :
    coeff (walk Z f) χ = coeff f χ * (conj (spec Z χ) * spec Z χ) := by
  unfold walk
  rw [coeff_avg Z (fun y x => avg Z (fun z => f (x+(y-z))))]
  rw [show spec Z χ = ∑ z, (mass Z z:ℂ)*χ z from rfl,map_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [coeff_avg Z (fun z x => f (x+(y-z))),mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [coeff_shift,map_mul,Complex.conj_ofReal,char_sub,map_mul,starRingEnd_self_apply]
  ring

lemma norm_smooth (Z : Finset G) (f : G → ℝ) (χ : CharG G) (n : ℕ) :
    ‖coeff (smooth Z f n) χ‖ = ‖coeff f χ‖ * ‖spec Z χ‖^(2*n) := by
  induction n with
  | zero => simp [smooth]
  | succ n ih =>
    rw [smooth,coeff_walk,norm_mul,norm_mul,Complex.norm_conj,ih]
    ring

def ApproxSpec (Z V : Finset G) : Prop :=
  ∀ χ : CharG G, 1/2 ≤ ‖spec Z χ‖ → ∀ x ∈ V, ‖χ x-1‖ ≤ 1/10000

lemma shift_bound {Z V : Finset G} (z : Z.Nonempty) (v : ApproxSpec Z V)
    {x : G} (hx : x ∈ V) (χ : CharG G) :
    ‖spec Z χ‖^(2*10:ℕ) * ‖conj (χ x) - 1‖ ≤ 1/10000 := by
  rw [show conj (χ x) - 1 = conj (χ x - 1) by simp, Complex.norm_conj]
  by_cases h : 1/2 ≤ ‖spec Z χ‖
  · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (spec_bound z χ))).trans
      (v χ h x hx)
  · have a := norm_sub_le (χ x) 1
    rw [char_norm,norm_one] at a
    apply le_trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge h) _) a
      (norm_nonneg _) (by positivity))
    norm_num

lemma spectral_sq {Z V : Finset G} (z : Z.Nonempty) (v : ApproxSpec Z V)
    {x : G} (hx : x ∈ V) (f : G → ℝ) :
    (∑ y, (smooth Z f 10 (y+x) - smooth Z f 10 y)^2) ≤
       (1/10000)^2 * ∑ y, f y ^ 2 := by
  have card : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ card
  rw [mul_left_comm (_:ℝ) ((1/10000:ℝ)^2),←parseval,←parseval,mul_sum]
  apply sum_le_sum
  intro χ _
  rw [coeff_sub,coeff_shift,←mul_sub_one,norm_mul,norm_smooth,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_assoc,mul_comm (1/10000:ℝ)]
  exact mul_le_mul_of_nonneg_left (shift_bound z v hx χ) (norm_nonneg _)

#print axioms spectral_sq
end ShiftRoth
