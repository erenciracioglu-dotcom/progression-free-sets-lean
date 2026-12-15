import AEBase

noncomputable section
namespace ShiftRoth
open Finset
open scoped Classical
variable {I J O : Type*}

def pairSum (X : Finset I) (Y : Finset J) (f : I → J → ℝ) :=
  ∑ i ∈ X, ∑ j ∈ Y, f i j

lemma pair_size (X : Finset I) (Y : Finset J) :
    pairSum X Y (fun _ _ => 1) = size X * size Y := by
  simp only [pairSum,sum_size_mul,mul_one]

lemma pair_avg {X : Finset I} {Y : Finset J} (hX : X.Nonempty) (hY : Y.Nonempty)
    (f : I → J → ℝ) :
    pairSum X Y f = size X * size Y * avg X (fun i => avg Y (f i)) := by
  unfold pairSum
  rw [mul_comm (size X),mul_assoc,size_avg hX,mul_sum]
  simp_rw [size_avg hY]

lemma pair_nonneg {X : Finset I} {Y : Finset J} {f : I → J → ℝ}
    (hf : ∀ i ∈ X, ∀ j ∈ Y, 0 ≤ f i j) :
    0 ≤ pairSum X Y f := sum_nonneg fun i hi => sum_nonneg (hf i hi)

lemma pair_mono {X : Finset I} {Y : Finset J} {f g : I → J → ℝ}
    (hf : ∀ i ∈ X, ∀ j ∈ Y, f i j ≤ g i j) :
    pairSum X Y f ≤ pairSum X Y g := sum_le_sum fun i hi => sum_le_sum (hf i hi)

lemma pair_bound {X : Finset I} {Y : Finset J} {f : I → J → ℝ} {C : ℝ}
    (hf : ∀ i ∈ X, ∀ j ∈ Y, f i j ≤ C) :
    pairSum X Y f ≤ size X * size Y * C := by
  rw [mul_assoc]
  exact sum_bound fun i hi => sum_bound (hf i hi)

lemma filter_size_sum {Ω : Finset O} {X : Finset I}
    (L : O → I → Prop) [∀ w, DecidablePred (L w)]
    {a : ℝ} (h : ∀ i ∈ X, (∑ w ∈ Ω, flag (L w i)) = a) :
    (∑ w ∈ Ω, size (X.filter (L w))) = size X * a := by
  calc
    _ = ∑ w ∈ Ω, ∑ i ∈ X, flag (L w i) := by simp_rw [sum_flag X]
    _ = ∑ _i ∈ X, a := by
      rw [sum_comm]
      exact sum_congr rfl h
    _ = _ := sum_size_mul _ _

lemma filtered_pairs {Ω : Finset O} {X : Finset I} {Y : Finset J}
    (L : O → I → Prop) (R : O → J → Prop)
    [∀ w, DecidablePred (L w)] [∀ w, DecidablePred (R w)]
    {a : ℝ} {A : I → J → ℝ}
    (h : ∀ i ∈ X, ∀ j ∈ Y, (∑ w ∈ Ω, flag (L w i ∧ R w j)) = a * A i j)
    (f : I → J → ℝ) :
    (∑ w ∈ Ω, pairSum (X.filter (L w)) (Y.filter (R w)) f) =
      a * pairSum X Y (fun i j => A i j * f i j) := by
  calc
    _ = ∑ w ∈ Ω, ∑ i ∈ X, ∑ j ∈ Y, flag (L w i ∧ R w j) * f i j := by
      apply sum_congr rfl
      intro w _
      unfold pairSum
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : L w i
      · rw [ite_eq_left hi,sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases hj : R w j <;> simp [flag,hi,hj]
      · simp [flag,hi]
    _ = _ := by
      rw [sum_comm]
      unfold pairSum
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [←sum_mul,h i hi j hj,mul_assoc]

/-- Select one tuple directly by positivity of a potential.
The constants leave room for the subsequent row pruning. -/
theorem choose_pair {Ω : Finset O} {X Y B : O → ℝ} {l r a q : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ha : 0 < a) (h : 0 < q)
    (hx : ∀ w ∈ Ω, 0 ≤ X w) (hy : ∀ w ∈ Ω, 0 ≤ Y w) (hb : ∀ w ∈ Ω, 0 ≤ B w)
    (tx : (∑ w ∈ Ω, X w) = l*a) (ty : (∑ w ∈ Ω, Y w) = r*a)
    (tot : l*r*(a*q) ≤ ∑ w ∈ Ω, X w*Y w)
    (loss : 40000000000 * (∑ w ∈ Ω, B w) ≤ l*r*(a*q)) :
    ∃ w ∈ Ω, l*q/4 ≤ X w ∧ r*q/4 ≤ Y w ∧ 10000000000*B w ≤ X w * Y w := by
  have hlt : (∑ w ∈ Ω, (l*q/4 * Y w + r*q/4 * X w + 10000000000*B w)) <
      ∑ w ∈ Ω, X w * Y w := by
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,tx,ty]
    linarith only [tot,loss,mul_pos (mul_pos hl hr) (mul_pos ha h)]
  obtain ⟨w,hw,p⟩ := exists_lt_of_sum_lt hlt
  have xx := hx w hw
  have yy := hy w hw
  have bb := hb w hw
  have o : 0 ≤ l*q/4 * Y w := by positivity
  have k : 0 ≤ r*q/4 * X w := by positivity
  refine ⟨w,hw,?_,?_,by linarith⟩
  · by_contra! a
    linarith [mul_le_mul_of_nonneg_right a.le yy]
  · by_contra! a
    linarith [mul_le_mul_of_nonneg_right a.le xx]

def badWeight (X : Finset I) (Y : Finset J) (F : I → J → ℝ) (w : ℝ) :=
  pairSum X Y (fun i j => flag (F i j < w))

theorem prune {X : Finset I} {Y : Finset J} (hY : Y.Nonempty)
    {F : I → J → ℝ} {w : ℝ}
    (h : 10000000000 * badWeight X Y F w ≤ size X * size Y) :
    ∃ U ⊆ X, size X / 2 ≤ size U ∧
      ∀ i ∈ U, (9999:ℝ)/10000 ≤ avg Y (fun j => flag (w ≤ F i j)) := by
  let b := fun i => ∑ j ∈ Y, flag (F i j < w)
  let p := fun i => 10000*b i ≤ size Y
  refine ⟨X.filter p,filter_subset _ _,?_,?_⟩
  · have a : (∑ _i ∈ X, size Y) ≤ ∑ i ∈ X, (size Y * flag (p i) + 10000*b i) := by
      apply sum_le_sum
      intro i _
      have v : 0 ≤ b i := sum_nonneg (fun _ _ => flag_nn _)
      by_cases hp : p i
      · rw [flag_one hp]
        linarith
      · rw [flag_zero hp,mul_zero,zero_add]
        exact le_of_not_ge hp
    rw [sum_size_mul,sum_add_distrib,←mul_sum,←mul_sum,sum_flag] at a
    change 10000000000 * (∑ i ∈ X, b i) ≤ size X * size Y at h
    apply le_of_mul_le_mul_left _ (size_pos.mpr hY)
    linarith [mul_nonneg (size_nonneg X) (size_nonneg Y)]
  · intro i hi
    have h1 : 10000*b i ≤ size Y := (mem_filter.mp hi).2
    have h2 : b i + (∑ j ∈ Y, flag (w ≤ F i j)) = size Y := by
      unfold b
      rw [←sum_add_distrib]
      calc
        _ = ∑ _j ∈ Y, (1:ℝ) := by
          apply sum_congr rfl
          intro j _
          rcases lt_or_ge (F i j) w with hv | hv
          · simp [flag,hv,not_le.mpr hv]
          · simp [flag,hv,not_lt.mpr hv]
        _ = _ := by simp [size]
    apply (le_div_iff₀ (size_pos.mpr hY)).2
    linarith

theorem sift_core {Ω : Finset O} {X : Finset I} {Y : Finset J}
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (L : O → I → Prop) (R : O → J → Prop)
    [∀ w, DecidablePred (L w)] [∀ w, DecidablePred (R w)]
    {F : I → J → ℝ} (hf : ∀ i ∈ X, ∀ j ∈ Y, 0 ≤ F i j)
    {a k u v : ℝ} {n : ℕ} (ha : 0 < a) (hk : 0 < k) (hu : 0 < u) (hv : 0 ≤ v)
    (htiny : 40000000000 * v^n ≤ 1)
    (hl : ∀ i ∈ X, (∑ w ∈ Ω, flag (L w i)) = a)
    (hr : ∀ j ∈ Y, (∑ w ∈ Ω, flag (R w j)) = a)
    (h : ∀ i ∈ X, ∀ j ∈ Y, (∑ w ∈ Ω, flag (L w i ∧ R w j)) = (a*k) * F i j ^ n)
    (large : size X * size Y * u^n ≤ pairSum X Y (fun i j => F i j ^ n)) :
    ∃ w ∈ Ω,
      size X * (k * u^n)/4 ≤ size (X.filter (L w)) ∧
      size Y * (k * u^n)/4 ≤ size (Y.filter (R w)) ∧
      10000000000 * badWeight (X.filter (L w)) (Y.filter (R w)) F (v*u) ≤
        size (X.filter (L w)) * size (Y.filter (R w)) := by
  have both := filtered_pairs L R (A:=fun i j => F i j ^ n) h
  have tot := both (fun _ _ => 1)
  simp_rw [pair_size,mul_one] at tot
  have big : size X * size Y * (a * (k * u^n)) ≤
      ∑ w ∈ Ω, size (X.filter (L w)) * size (Y.filter (R w)) := by
    rw [tot]
    linarith only [mul_le_mul_of_nonneg_left large (mul_pos ha hk).le]
  have loss : 40000000000 *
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
      (show (0:ℝ) ≤ 40000000000 by norm_num))
    rw [mul_pow]
    have p0 : 0 ≤ size X * size Y * (a * (k * u^n)) :=
      (mul_pos (mul_pos (size_pos.mpr hX) (size_pos.mpr hY)) (by positivity)).le
    linarith only [mul_le_mul_of_nonneg_left htiny p0]
  exact choose_pair (X:=fun w => size (X.filter (L w)))
    (Y:=fun w => size (Y.filter (R w)))
    (B:=fun w => badWeight (X.filter (L w)) (Y.filter (R w)) F (v*u))
    (size_pos.mpr hX) (size_pos.mpr hY) ha (show 0 < k*u^n by positivity)
    (fun _ _ => size_nonneg _) (fun _ _ => size_nonneg _)
    (fun _ _ => pair_nonneg (fun _ _ _ _ => flag_nn _))
    (filter_size_sum L hl) (filter_size_sum R hr) big loss

#print axioms sift_core
end ShiftRoth
