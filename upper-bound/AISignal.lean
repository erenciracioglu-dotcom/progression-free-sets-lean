import AHBase
import AFAnchor
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}

omit [Fintype G] in
lemma move_smooth (h : G → ℝ) (P : Finset G) (a x : G) :
    smooth h (translate P a) x = smooth h P (x+a) := by
  unfold smooth
  rw [avg_move]
  simp_rw [add_assoc]

lemma average_cross (h : G → ℝ) (b : ℝ) (P Z : Finset G) (a : G) :
    avg Z (fun x => energy (kernel h b) (translate P x) (translate P a)) =
      b*∑ t, smooth (smooth h Z) P t*smooth h (translate P a) t := by
  simp_rw [energy_dot,mul_avg,←sum_avg,avg_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [smooth_swap]
  simp_rw [move_smooth]
  rfl

lemma signal (h : G → ℝ) {z e : ℝ} (hb : 0 ≤ b) (hn : Z.Nonempty) {a : G}
    (orig : self h b P = exp z)
    (cmp : ∀ x ∈ Z, exp z*(1-40*e) ≤ energy (kernel h b) (translate P x) (translate P a)) :
    exp z*(1-80*e) ≤ self (smooth h Z) b P := by
  have u := avg_lower hn cmp
  rw [average_cross] at u
  have v : self h b (translate P a) = exp z := (energy_move _ _ _).trans orig
  rw [self_sq] at v ⊢
  have n : 2*(∑ t, smooth (smooth h Z) P t*smooth h (translate P a) t) ≤
      (∑ t, (smooth (smooth h Z) P t)^2) + ∑ t, (smooth h (translate P a) t)^2 := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun i _ => by
      nlinarith only [sq_nonneg (smooth (smooth h Z) P i - smooth h (translate P a) i)]
  linarith only [u,v,mul_le_mul_of_nonneg_left n hb]

lemma norm_mean (h : G → ℝ) (P : Finset G) (χ : CharG G) :
    ‖coeff (smooth h P) χ‖ = ‖coeff h χ‖ * ‖spec P χ‖ := by
  have r : smooth h P = anchor P 0 h := by
    funext x
    simp only [smooth,anchor,sub_zero]
  rw [r,norm_anchor]

lemma frequency (h : G → ℝ) (b : ℝ) (P Z : Finset G) :
    Fintype.card G * self (smooth h Z) b P =
      b*∑ χ : CharG G, (‖coeff (smooth h P) χ‖)^2 * (‖spec Z χ‖)^2 := by
  rw [self_sq,mul_left_comm]
  have e : smooth (smooth h Z) P = smooth (smooth h P) Z := funext (smooth_swap _ _ _)
  rw [e,←parseval]
  simp_rw [norm_mean (smooth h P),mul_pow]

#print axioms frequency
end ShiftRoth.Pair.Optimize.Levels

