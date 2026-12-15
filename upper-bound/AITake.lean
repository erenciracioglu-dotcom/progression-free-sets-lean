import AHPrecision
import AISignal
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {V : Finset G} {e z : ℝ}

lemma comparison (hz : Z.Nonempty) (he : 0 ≤ e) (acc : Accurate Z V e) (χ : CharG G) :
    2 * ‖spec Z χ‖^2 ≤ ‖spec V χ‖^2 + (1 + 2*e) := by
  by_cases u : 1/2 ≤ ‖spec Z χ‖
  · have d := pow_le_pow_left₀ (norm_nonneg _) (spec_bound hz χ) 2
    linarith only [d,acc χ u,sq_nonneg (‖spec V χ‖-1)]
  have d := pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge u) 2
  linarith only [d,sq_nonneg ‖spec V χ‖,he]

theorem retain (hz : Z.Nonempty) (hb : 0 ≤ b) (he : 0 ≤ e) (acc : Accurate Z V e)
    (orig : self h b P = exp z)
    (signal : exp z*(1-80*e) ≤ self (smooth h Z) b P) :
    exp z*(1-162*e) ≤ self (smooth h V) b P := by
  have mass : 2*((Fintype.card G:ℝ)*self (smooth h Z) b P) ≤
      Fintype.card G*self (smooth h V) b P + (1+2*e)*(Fintype.card G*self h b P) := by
    rw [frequency,frequency,self_sq h,mul_left_comm (Fintype.card G:ℝ) b,←parseval]
    rw [mul_left_comm (2:ℝ) b,mul_left_comm (1+2*e) b,←mul_add]
    apply mul_le_mul_of_nonneg_left _ hb
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro χ _
    linarith only [mul_le_mul_of_nonneg_left (comparison hz he acc χ)
      (sq_nonneg ‖coeff (smooth h P) χ‖)]
  rw [orig] at mass
  have card : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ card
  linarith only [mass,mul_le_mul_of_nonneg_left signal card.le]

#print axioms retain
end ShiftRoth.Pair.Optimize.Levels

