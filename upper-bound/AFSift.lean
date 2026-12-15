import AEWeights
import AFHold
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {I J O : Type*}

theorem sift_core {Ω : Finset O} {X : Finset I} {Y : Finset J}
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (L : O → I → Prop) (R : O → J → Prop)
    [∀ w, DecidablePred (L w)] [∀ w, DecidablePred (R w)]
    {F : I → J → ℝ} (hf : ∀ i ∈ X, ∀ j ∈ Y, 0 ≤ F i j)
    {a k u v : ℝ} {n : ℕ} (ha : 0 < a) (hk : 0 < k) (hu : 0 < u) (hv : 0 ≤ v)
    {R0 : ℝ} (r0 : 0 ≤ R0) (htiny : 40000000000 * R0 * v^n ≤ 1)
    (hl : ∀ i ∈ X, (∑ w ∈ Ω, flag (L w i)) = a)
    (hr : ∀ j ∈ Y, (∑ w ∈ Ω, flag (R w j)) = a)
    (h : ∀ i ∈ X, ∀ j ∈ Y, (∑ w ∈ Ω, flag (L w i ∧ R w j)) = (a*k) * F i j ^ n)
    (large : size X * size Y * u^n ≤ pairSum X Y (fun i j => F i j ^ n)) :
    ∃ w ∈ Ω,
      size X * (k * u^n)/4 ≤ size (X.filter (L w)) ∧
      size Y * (k * u^n)/4 ≤ size (Y.filter (R w)) ∧
      10000000000 * (R0 * badWeight (X.filter (L w)) (Y.filter (R w)) F (v*u)) ≤
        size (X.filter (L w)) * size (Y.filter (R w)) := by
  have both := filtered_pairs L R (A:=fun i j => F i j ^ n) h
  have tot := both (fun _ _ => 1)
  simp_rw [pair_size,mul_one] at tot
  have big : size X * size Y * (a * (k * u^n)) ≤
      ∑ w ∈ Ω, size (X.filter (L w)) * size (Y.filter (R w)) := by
    rw [tot]
    linarith only [mul_le_mul_of_nonneg_left large (mul_pos ha hk).le]
  have loss : 40000000000 * R0 *
      (∑ w ∈ Ω, badWeight (X.filter (L w)) (Y.filter (R w)) F (v*u)) ≤
      size X * size Y * (a * (k * u^n)) := by
    unfold badWeight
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
  exact choose_pair (X:=fun w => size (X.filter (L w)))
    (Y:=fun w => size (Y.filter (R w)))
    (B:=fun w => R0 * badWeight (X.filter (L w)) (Y.filter (R w)) F (v*u))
    (size_pos.mpr hX) (size_pos.mpr hY) ha (show 0 < k*u^n by positivity)
    (fun _ _ => size_nonneg _) (fun _ _ => size_nonneg _)
    (fun _ _ => mul_nonneg r0 (pair_nonneg (fun _ _ _ _ => flag_nn _)))
    (filter_size_sum L hl) (filter_size_sum R hr) big (by rw [←mul_sum,←mul_assoc]; exact loss)

variable {G : Type*} [AddCommGroup G] [Fintype G]
theorem sift_count {X : Finset I} {Y : Finset J} (hX : X.Nonempty) (hY : Y.Nonempty)
    (x : I → G) (y : J → G) {A : Finset G} (hA : A.Nonempty)
    {b u v : ℝ} {n : ℕ} (hb : 0 < b) (hu : 0 < u) (hv : 0 ≤ v)
    {R0 : ℝ} (r0 : 0 ≤ R0) (htiny : 40000000000 * R0 * v^n ≤ 1)
    (large : size X * size Y * u^n ≤ pairSum X Y (fun i j => corr A b (x i - y j) ^ n)) :
    ∃ s : Fin n → G,
      let L := X.filter (fun i => survives A s (x i))
      let R := Y.filter (fun j => survives A s (y j))
      size X * ((size A/b)^n * u^n)/4 ≤ size L ∧
      size Y * ((size A/b)^n * u^n)/4 ≤ size R ∧
      10000000000 * (R0 * badWeight L R (fun i j => corr A b (x i - y j)) (v*u)) ≤
        size L * size R := by
  have p := size_pos.mpr hA
  obtain ⟨s,_,h⟩ := sift_core hX hY
    (fun s : Fin n → G => fun i => survives A s (x i))
    (fun s : Fin n → G => fun j => survives A s (y j))
    (F:=fun i j => corr A b (x i - y j)) (fun i _ j _ => corr_nn A hb.le _)
    (pow_pos p n) (pow_pos (div_pos p hb) n) hu hv r0 htiny
    (fun i _ => count_one A (x i) n) (fun j _ => count_one A (y j) n)
    (fun i _ j _ => count_two hA hb (x i) (y j) n) large
  exact ⟨s,h⟩

#print axioms sift_count
end ShiftRoth.Pair
