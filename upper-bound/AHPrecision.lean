import AFAnchor
import AEPeak
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]

lemma force_norm {I : Type*} (S : Finset I) (f : I → ℂ) {e : ℝ}
    (h : ∀ i ∈ S, ‖f i-1‖ ≤ e) :
    size S*(1-e) ≤ ‖∑ x ∈ S, f x‖ := by
  have a := (norm_sum_le S (fun i => f i-1)).trans (sum_bound h)
  rw [sum_sub_distrib] at a
  have t := norm_sub_norm_le (∑ _i ∈ S, (1:ℂ)) (∑ x ∈ S, f x)
  rw [norm_sub_rev] at t
  have r : ‖∑ _i ∈ S, (1:ℂ)‖ = size S := by simp [size]
  linarith only [a,t,r]

def Accurate (Z V : Finset G) (e : ℝ) :=
  ∀ χ : CharG G, 1/2 ≤ ‖spec Z χ‖ → 1-e ≤ ‖spec V χ‖

lemma accurate {Z V : Finset G} {e : ℝ} (vn : V.Nonempty)
    (p : ∀ χ : CharG G, 1/2 ≤ ‖spec Z χ‖ → ∀ x ∈ V, ‖χ x-1‖ ≤ e) :
    Accurate Z V e := by
  intro χ h
  apply le_of_mul_le_mul_left _ (size_pos.mpr vn)
  apply (force_norm V χ (p χ h)).trans_eq
  rw [←spec_sum vn,norm_mul,Complex.norm_real,Real.norm_of_nonneg (size_nonneg V)]

omit [Fintype G] in
lemma geo {x : G} (χ : CharG G) (n : ℕ) :
    (∑ i ∈ range n, χ (i • x)) * (χ x - 1) = χ (n • x)-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_mul,ih,succ_nsmul,χ.map_add_eq_mul]
    ring

omit [Fintype G] in
lemma improve {x : G} (χ : CharG G) (n : ℕ)
    (h : ∀ i ≤ n, ‖χ (i • x)-1‖ ≤ 1/10000) {e : ℝ} (b : 1 ≤ n*e) :
    ‖χ x-1‖ ≤ e := by
  have p : n*(1-(1:ℝ)/10000) ≤ ‖∑ i ∈ range n, χ (i • x)‖ := by
    simpa only [size,card_range] using force_norm (range n) (fun i => χ (i • x))
      (e:=1/10000) (fun i hi => h i (mem_range.mp hi).le)
  have a := congrArg norm (geo (x:=x) χ n)
  rw [norm_mul] at a
  by_contra! v
  have d := mul_le_mul_of_nonneg_right p (norm_nonneg (χ x-1))
  linarith only [a,h n le_rfl,d,b,mul_le_mul_of_nonneg_left v.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

#print axioms improve
end ShiftRoth.Pair.Optimize

