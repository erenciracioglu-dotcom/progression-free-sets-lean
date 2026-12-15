import AHBase
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}

lemma tangent (h : G → ℝ) (hb : 0 ≤ b) (Y Z : Finset G) (a : ℝ) :
    2*a*energy (kernel h b) Y Z ≤ self h b Y + a^2*self h b Z := by
  rw [self_sq,self_sq,energy_dot]
  have e : 2*a*(∑ x, smooth h Y x * smooth h Z x) ≤
      (∑ x, (smooth h Y x)^2) + a^2*(∑ x, (smooth h Z x)^2) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun x _ => by nlinarith only [sq_nonneg (smooth h Y x-a*smooth h Z x)]
  linarith only [mul_le_mul_of_nonneg_left e hb]

lemma cross (h : G → ℝ) (hb : 0 ≤ b) (Y Z P : Finset G) :
    4*energy (kernel h b) P Y + 4*energy (kernel h b) P Z ≤
      2*energy (kernel h b) Y Z + self h b Y + self h b Z + 4*self h b P := by
  rw [energy_dot,energy_dot,energy_dot,self_sq,self_sq,self_sq]
  have e : (∑ x, (4*(smooth h P x * smooth h Y x)+4*(smooth h P x * smooth h Z x))) ≤
      (∑ x, (2*(smooth h Y x*smooth h Z x) + (smooth h Y x)^2 +
        (smooth h Z x)^2 + 4*(smooth h P x)^2)) := by
    exact sum_le_sum fun x _ => by nlinarith only [sq_nonneg (smooth h Y x+smooth h Z x-2*smooth h P x)]
  simp only [sum_add_distrib,←mul_sum] at e
  linarith only [mul_le_mul_of_nonneg_left e hb]

lemma use_cross (h : G → ℝ) (hb : 0 ≤ b) {σ v : ℝ}
    (u : σ * exp (-(4*v)) ≤ energy (kernel h b) Y Z)
    (z : self h b Z ≤ σ * exp v) :
    σ * exp (-(9*v)) ≤ self h b Y := by
  have d := tangent h hb Y Z (exp (-(5*v)))
  have e : exp (-(5*v))^2 * exp v = exp (-(9*v)) := by
    rw [sq,←exp_add,←exp_add]
    congr 1
    ring
  have f : exp (-(5*v)) * exp (-(4*v)) = exp (-(9*v)) := by
    rw [←exp_add]
    congr 1
    ring
  linarith only [d,mul_le_mul_of_nonneg_left u (exp_pos (-(5*v))).le,
    mul_le_mul_of_nonneg_left z (sq_nonneg (exp (-(5*v)))),congrArg (σ*·) e,congrArg (σ*·) f]

end ShiftRoth.Pair.Optimize

