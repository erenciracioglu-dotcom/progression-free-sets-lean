import AFBase
import AEGram
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}

def smooth (h : G → ℝ) (P : Finset G) (x : G) := avg P fun y => h (x+y)

def kernel (h : G → ℝ) (b : ℝ) (x : G) := b * diffK h x

def self (h : G → ℝ) (b : ℝ) (P : Finset G) := energy (kernel h b) P P

structure Blend (A : Finset G) (h : G → ℝ) : Prop where
  nn : ∀ x, 0 ≤ h x
  one : ∑ x, h x = 1
  max : ∀ V x, ∃ y, smooth h V x ≤ smooth (mass A) V y

structure Bound (h : G → ℝ) (b g : ℝ) : Prop where
  bp : 0 < b
  nn : ∀ x, 0 ≤ h x
  one : ∑ x, h x = 1
  top : ∀ x, b*h x ≤ exp g

lemma Blend.start (ha : A.Nonempty) : Blend A (mass A) :=
  ⟨mass_nn A,mass_one ha,fun _ x => ⟨x,le_rfl⟩⟩

omit [Fintype G] in
lemma smooth_swap (h : G → ℝ) (P Y : Finset G) (x : G) :
    smooth (smooth h P) Y x = smooth (smooth h Y) P x := by
  unfold smooth
  rw [avg_swap]
  exact le_antisymm (avg_mono fun a _ => avg_mono fun y _ => le_of_eq (by congr 1; abel))
    (avg_mono fun a _ => avg_mono fun y _ => le_of_eq (by congr 1; abel))

lemma sum_avg {I H : Type*} (P : Finset I) (U : Finset H) (f : I → H → ℝ) :
    (∑ y ∈ U, avg P (fun x => f x y)) = avg P (fun x => ∑ y ∈ U, f x y) := by
  unfold avg
  simp only [div_eq_mul_inv,←sum_mul]
  rw [sum_comm]

lemma Blend.smooth (bh : Blend A h) (p : P.Nonempty) : Blend A (Optimize.smooth h P) where
  nn _ := avg_nonneg fun _ _ => bh.nn _
  one := by
    unfold Optimize.smooth
    rw [sum_avg]
    have e (y : G) : ∑ x, h (x+y) = 1 := (Equiv.sum_comp (Equiv.addRight y) h).trans bh.one
    simp_rw [e,avg_const p]
  max V x := by
    rw [smooth_swap]
    obtain ⟨z,_,hz⟩ := mean_witness p (f:=fun y => Optimize.smooth h V (x+y)) le_rfl
    obtain ⟨y,hy⟩ := bh.max V (x+z)
    exact ⟨y,hz.trans hy⟩

lemma Bound.kn (bh : Bound h b g) (x : G) : 0 ≤ kernel h b x :=
  mul_nonneg bh.bp.le (sum_nonneg fun _ _ => mul_nonneg (bh.nn _) (bh.nn _))

lemma Bound.upper (bh : Bound h b g) (x : G) : kernel h b x ≤ exp g := by
  unfold kernel diffK
  rw [mul_sum]
  calc
    _ ≤ ∑ y, exp g*h y := sum_le_sum (fun i _ => by
      rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (bh.top _) (bh.nn _))
    _ = _ := by rw [←mul_sum,bh.one,mul_one]

lemma Bound.cap (bh : Bound h b g) (hp : P.Nonempty) : self h b P ≤ exp g :=
  avg_upper hp fun _ _ => avg_upper hp fun _ _ => bh.upper _

lemma energy_dot (h : G → ℝ) (b : ℝ) (P Y : Finset G) :
    energy (kernel h b) P Y = b*∑ x, smooth h P x * smooth h Y x := by
  unfold energy kernel
  simp_rw [←diff_inner, mul_avg]
  unfold innerM
  simp only [←sum_avg]
  congr 1
  apply sum_congr rfl
  intro i _
  simp_rw [mul_avg,avg_mul,smooth]
  simp_rw [add_comm i]

lemma self_sq (h : G → ℝ) (b : ℝ) (P : Finset G) :
    self h b P = b*∑ x, (smooth h P x)^2 := by
  simp only [self,energy_dot,sq]

#print axioms energy_dot
end ShiftRoth.Pair.Optimize

