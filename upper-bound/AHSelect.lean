import AFBase
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {I J O : Type*}

def joint (X : Finset I) (Y : Finset J) (l : I → ℝ) (r : J → ℝ) (c : I → J → ℝ) :=
  pairSum X Y (fun i j => l i*r j*c i j)

lemma joint_one (X : Finset I) (Y : Finset J) (l : I → ℝ) (r : J → ℝ) :
    joint X Y l r (fun _ _ => 1) = (∑ i ∈ X, l i)*(∑ j ∈ Y, r j) := by
  simp only [joint,pairSum,mul_one,sum_mul,mul_sum]
  rw [sum_comm]

lemma joint_sum {Ω : Finset O} {X : Finset I} {Y : Finset J}
    {L : O → I → ℝ} {R : O → J → ℝ} {a : ℝ} {F : I → J → ℝ}
    (h : ∀ i ∈ X, ∀ j ∈ Y, (∑ w ∈ Ω, L w i * R w j) = a * F i j)
    (c : I → J → ℝ) :
    (∑ w ∈ Ω, joint X Y (L w) (R w) c) = a * pairSum X Y (fun i j => F i j*c i j) := by
  unfold joint pairSum
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [←sum_mul,h i hi j hj,mul_assoc]

theorem weight_core {Ω : Finset O} {X : Finset I} {Y : Finset J}
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (L : O → I → ℝ) (R : O → J → ℝ)
    (lp : ∀ w ∈ Ω, ∀ i ∈ X, 0 ≤ L w i) (rp : ∀ w ∈ Ω, ∀ j ∈ Y, 0 ≤ R w j)
    {F : I → J → ℝ} (hf : ∀ i ∈ X, ∀ j ∈ Y, 0 ≤ F i j)
    {a k u v : ℝ} {n : ℕ} (ha : 0 < a) (hk : 0 < k) (hu : 0 < u) (hv : 0 ≤ v)
    {R0 : ℝ} (r0 : 0 ≤ R0) (htiny : 40000000000 * R0 * v^n ≤ 1)
    (hl : ∀ i ∈ X, (∑ w ∈ Ω, L w i) = a)
    (hr : ∀ j ∈ Y, (∑ w ∈ Ω, R w j) = a)
    (h : ∀ i ∈ X, ∀ j ∈ Y, (∑ w ∈ Ω, L w i * R w j) = (a*k) * F i j ^ n)
    (large : size X * size Y * u^n ≤ pairSum X Y (fun i j => F i j ^ n)) :
    ∃ w ∈ Ω,
      size X * (k * u^n)/4 ≤ (∑ i ∈ X, L w i) ∧
      size Y * (k * u^n)/4 ≤ (∑ j ∈ Y, R w j) ∧
      10000000000 * (R0 * joint X Y (L w) (R w) (fun i j => flag (F i j < v*u))) ≤
        (∑ i ∈ X, L w i)*(∑ j ∈ Y, R w j) := by
  have both := joint_sum (F:=fun i j => F i j ^ n) h
  have tot := both (fun _ _ => 1)
  simp_rw [joint_one,mul_one] at tot
  let defect := fun w => joint X Y (L w) (R w) (fun i j => flag (F i j < v*u))
  have big : size X * size Y * (a * (k * u^n)) ≤
      ∑ w ∈ Ω, (∑ i ∈ X, L w i)*(∑ j ∈ Y, R w j) := by
    rw [tot]
    linarith only [mul_le_mul_of_nonneg_left large (mul_pos ha hk).le]
  have loss : 40000000000 * R0 *
      (∑ w ∈ Ω, defect w) ≤
      size X * size Y * (a * (k * u^n)) := by
    unfold defect
    rw [both]
    have p : pairSum X Y (fun i j => F i j ^ n * flag (F i j < v*u)) ≤
        size X * size Y * (v*u)^n := by
      apply pair_bound
      intro i hi j hj
      by_cases b : F i j < v*u
      · rw [flag_one b,mul_one]
        exact pow_le_pow_left₀ (hf i hi j hj) b.le n
      · rw [flag_zero b,mul_zero]
        positivity
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p (mul_pos ha hk).le)
      (show (0:ℝ) ≤ 40000000000 * R0 by positivity))
    rw [mul_pow]
    have p0 : 0 ≤ size X * size Y * (a * (k * u^n)) :=
      (mul_pos (mul_pos (size_pos.mpr hX) (size_pos.mpr hY)) (by positivity)).le
    linarith only [mul_le_mul_of_nonneg_left htiny p0]
  exact choose_pair (X:=fun w => ∑ i ∈ X, L w i)
    (Y:=fun w => ∑ j ∈ Y, R w j)
    (B:=fun w => R0 * defect w)
    (size_pos.mpr hX) (size_pos.mpr hY) ha (show 0 < k*u^n by positivity)
    (fun w hw => sum_nonneg (lp w hw)) (fun w hw => sum_nonneg (rp w hw))
    (fun w hw => mul_nonneg r0 (pair_nonneg fun i hi j hj =>
      mul_nonneg (mul_nonneg (lp w hw i hi) (rp w hw j hj)) (flag_nn _)))
    (by rw [sum_comm]; exact (sum_congr rfl hl).trans (sum_size_mul _ _))
    (by rw [sum_comm]; exact (sum_congr rfl hr).trans (sum_size_mul _ _))
    big (by rw [←mul_sum,←mul_assoc]; exact loss)

#print axioms weight_core
end ShiftRoth.Pair.Optimize

