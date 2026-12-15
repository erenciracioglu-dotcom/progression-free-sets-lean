import AHSelect
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {I J : Type*} {X : Finset I} {Y : Finset J}

lemma trim {l f : I → ℝ} (lp : ∀ i ∈ X, 0 ≤ l i) (lu : ∀ i ∈ X, l i ≤ 1)
    (p : ∀ i ∈ X, 0 ≤ f i) {C : ℝ} (cp : 0 < C)
    (t : 2*(∑ i ∈ X, l i*f i) ≤ C*(∑ i ∈ X, l i)) :
    ∃ U ⊆ X, (∑ i ∈ X, l i)/2 ≤ size U ∧ ∀ i ∈ U, f i ≤ C := by
  classical
  let U := X.filter fun i => f i ≤ C
  refine ⟨U,filter_subset _ _,?_,fun i hi => (mem_filter.mp hi).2⟩
  have e : ∑ i ∈ X, C*l i ≤ ∑ i ∈ X, (C*flag (f i ≤ C)+l i*f i) := by
    apply sum_le_sum
    intro i hi
    by_cases h : f i ≤ C
    · rw [flag_one h,mul_one]
      linarith only [mul_le_mul_of_nonneg_left (lu i hi) cp.le,mul_nonneg (lp i hi) (p i hi)]
    · rw [flag_zero h,mul_zero,zero_add,mul_comm]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (lp i hi)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_flag] at e
  apply le_of_mul_le_mul_left _ cp
  unfold U
  linarith only [e,t]

lemma round_weight {l : I → ℝ} {r : J → ℝ} {f : I → J → ℝ}
    (lp : ∀ i ∈ X, 0 ≤ l i) (lu : ∀ i ∈ X, l i ≤ 1)
    (rp : ∀ j ∈ Y, 0 ≤ r j) (ru : ∀ j ∈ Y, r j ≤ 1)
    (fn : ∀ i ∈ X, ∀ j ∈ Y, 0 ≤ f i j)
    (lbig : 0 < ∑ i ∈ X, l i) (rbig : 0 < ∑ j ∈ Y, r j)
    {R : ℝ} (hr : 0 < R)
    (e : 10000000000 * (R * joint X Y l r f) ≤ (∑ i ∈ X, l i)*(∑ j ∈ Y, r j)) :
    ∃ U ⊆ X, ∃ V ⊆ Y, (∑ i ∈ X, l i)/2 ≤ size U ∧ (∑ j ∈ Y, r j)/2 ≤ size V ∧
      1000000*R*pairSum U V f ≤ size U * size V := by
  have a : 2*(∑ i ∈ X, l i*(∑ j ∈ Y, r j*f i j)) ≤
      ((∑ j ∈ Y, r j)/(10^8*R))*(∑ i ∈ X, l i) := by
    have eq : (∑ i ∈ X, l i*(∑ j ∈ Y, r j*f i j)) = joint X Y l r f := by
      simp only [joint,pairSum,mul_sum,mul_assoc]
    rw [eq,div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [e,mul_pos lbig rbig]
  obtain ⟨U,ux,bu,hl⟩ := trim lp lu (fun i hi =>
    sum_nonneg fun j hj => mul_nonneg (rp j hj) (fn i hi j hj))
    (by positivity) a
  have pu : 0 < size U := by linarith
  have b : 2*(∑ j ∈ Y, r j * (∑ i ∈ U, f i j)) ≤ size U/(10^6*R)*(∑ j ∈ Y, r j) := by
    have aux (j : J) : r j * (∑ i ∈ U, f i j) = ∑ i ∈ U, r j*f i j := mul_sum _ _ _
    simp_rw [aux]
    rw [sum_comm]
    apply le_trans (mul_le_mul_of_nonneg_left (sum_bound hl) (by norm_num : (0:ℝ) ≤ 2))
    field_simp
    linarith
  obtain ⟨V,vy,bv,hv⟩ := trim rp ru (fun j hj =>
    sum_nonneg fun i hi => fn i (ux hi) j hj) (by positivity) b
  refine ⟨U,ux,V,vy,bu,bv,?_⟩
  unfold pairSum
  rw [sum_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_bound hv) (by positivity : 0 ≤ 1000000*R))
  apply le_of_eq
  field_simp
  ring

end ShiftRoth.Pair.Optimize

