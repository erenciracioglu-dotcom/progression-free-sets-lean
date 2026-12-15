import AHBase
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {V : Finset G}

lemma contract (h : G → ℝ) (n : V.Nonempty) :
    (∑ x, smooth h V x ^ 2) ≤ ∑ x, h x ^ 2 := by
  have e (x : G) : smooth h V x ^ 2 ≤ avg V (fun y => h (x+y)^2) := by
    let a := smooth h V x
    have d := avg_mono (s:=V) (f:=fun y => 2*a*h (x+y)-a^2)
      (g:=fun y => h (x+y)^2)
      (fun y _ => by nlinarith only [sq_nonneg (h (x+y)-a)])
    rw [avg_sub,mul_avg,avg_const n] at d
    change 2*a*a-a^2 ≤ _ at d
    change a^2 ≤ _
    linarith only [d]
  apply (sum_le_sum fun i _ => e i).trans_eq
  rw [sum_avg]
  have j (y : G) : (∑ x, h (x+y)^2) = ∑ x, h x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight y) (fun x => h x ^ 2)
  simp_rw [j,avg_const n]

lemma smoothing_le (h : G → ℝ) (hb : 0 ≤ b) (n : V.Nonempty) (Y : Finset G) :
    self (smooth h V) b Y ≤ self h b Y := by
  rw [self_sq,self_sq]
  have e : smooth (smooth h V) Y = smooth (smooth h Y) V := funext (smooth_swap _ _ _)
  rw [e]
  exact mul_le_mul_of_nonneg_left (contract _ n) hb

lemma variance (h : G → ℝ) (hb : 0 ≤ b) (n : V.Nonempty) (P Y : Finset G) :
    2*self (smooth h V) b P + 4*energy (kernel h b) Y P ≤
      self (smooth h V) b Y + 4*self h b P + self h b Y := by
  let f := smooth h P
  let j := smooth h Y
  have u := contract (fun x => 2*f x-j x) n
  have e (x : G) : smooth (fun x => 2*f x-j x) V x =
      2*smooth (smooth h V) P x - smooth (smooth h V) Y x := by
    rw [smooth_swap h V P,smooth_swap h V Y]
    unfold smooth
    rw [avg_sub,mul_avg]
    rfl
  have q (x : G) : (2*f x-j x)^2 = 4*(f x)^2-4*(j x*f x)+(j x)^2 := by ring
  simp_rw [e,q] at u
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum] at u
  have a : 2*(∑ x, (smooth (smooth h V) P x)^2) ≤
      (∑ x, (2*smooth (smooth h V) P x - smooth (smooth h V) Y x)^2) +
        ∑ x, (smooth (smooth h V) Y x)^2 := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun x _ => by nlinarith only [sq_nonneg (smooth (smooth h V) P x - smooth (smooth h V) Y x)]
  dsimp [f,j] at u
  rw [self_sq,energy_dot,self_sq,self_sq,self_sq]
  linarith only [mul_le_mul_of_nonneg_left u hb,mul_le_mul_of_nonneg_left a hb]

#print axioms variance
end ShiftRoth.Pair.Optimize.Levels
