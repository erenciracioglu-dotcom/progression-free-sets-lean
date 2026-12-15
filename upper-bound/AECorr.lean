import AESiftCore
noncomputable section
namespace ShiftRoth
open Finset
open scoped Classical
variable {G I J : Type*}

lemma flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases h : p <;> simp [flag,h]

lemma sum_on [Fintype G] (A : Finset G) (f : G → ℝ) :
    ∑ i, flag (i ∈ A) * f i = ∑ i ∈ A, f i := by
  have e : ∀ i : G, flag (i ∈ A) * f i = if i ∈ A then f i else 0 := by
    intro i
    by_cases h : i ∈ A <;> simp [flag,h]
  simp_rw [e]
  rw [←sum_filter]
  simp

lemma sum_mem [Fintype G] (A : Finset G) : ∑ i, flag (i ∈ A) = size A := by
  simpa [size] using sum_on A (fun _ => 1)

/-- Probability masses with respect to counting measure. -/
def mass (A : Finset G) (x : G) := flag (x ∈ A) / size A
lemma mass_nn (A : Finset G) (x : G) : 0 ≤ mass A x := div_nonneg (flag_nn _) (size_nonneg _)
lemma mass_le (A : Finset G) (x : G) : mass A x ≤ 1 / size A :=
  div_le_div_of_nonneg_right (flag_le _) (size_nonneg _)

variable [Fintype G]

lemma mass_avg (A : Finset G) (f : G → ℝ) : ∑ x, mass A x * f x = avg A f := by
  have a : ∀ x : G, mass A x * f x = (flag (x ∈ A) * f x) * (size A)⁻¹ := by
    intro x
    unfold mass
    ring
  simp_rw [a]
  rw [←sum_mul,sum_on,←div_eq_mul_inv]
  rfl

lemma mass_one {A : Finset G} (ha : A.Nonempty) : ∑ x, mass A x = 1 := by
  simpa using (mass_avg A (fun _ => 1)).trans (avg_const ha 1)

variable [AddCommGroup G]
def corr (A : Finset G) (b : ℝ) (d : G) := b * ∑ y, mass A (d+y) * mass A y

lemma corr_nn (A : Finset G) {b : ℝ} (hb : 0 ≤ b) (d : G) : 0 ≤ corr A b d := by
  exact mul_nonneg hb (sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) (mass_nn _ _))

lemma corr_le {A : Finset G} (hA : A.Nonempty) {b : ℝ} (hb : 0 ≤ b) (d : G) :
    corr A b d ≤ b/size A := by
  calc
    _ ≤ b * ∑ y, (1 / size A) * mass A y := by
      apply mul_le_mul_of_nonneg_left _ hb
      exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (mass_le _ _) (mass_nn _ _)
    _ = _ := by rw [←mul_sum,mass_one hA]; ring

def survives (A : Finset G) {m : ℕ} (s : Fin m → G) (x : G) : Prop :=
  ∀ i, x + s i ∈ A

lemma all_flag {m : ℕ} (p : Fin m → Prop) :
    flag (∀ i, p i) = ∏ i, flag (p i) := by
  by_cases h : ∀ i, p i
  · rw [flag_one h]
    simp [flag,h]
  · rw [flag_zero h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (flag_zero hi)).symm

lemma count_one (A : Finset G) (x : G) (m : ℕ) :
    ∑ s ∈ seqs univ m, flag (survives A s x) = size A ^ m := by
  unfold survives
  simp_rw [all_flag]
  rw [seq_sum univ m (fun z => flag (x+z ∈ A))]
  have h : ∑ y, flag (x+y ∈ A) = size A :=
    (Equiv.sum_comp (Equiv.addLeft x) (fun z => flag (z ∈ A))).trans (sum_mem A)
  rw [h]

lemma count_two {A : Finset G} (hA : A.Nonempty) {b : ℝ} (hb : 0 < b)
    (x y : G) (m : ℕ) :
    ∑ s ∈ seqs univ m, flag (survives A s x ∧ survives A s y) =
      (size A ^ m * (size A/b)^m) * corr A b (x-y) ^ m := by
  have h : (∑ z, flag (x+z ∈ A) * flag (y+z ∈ A)) =
      size A * (size A / b) * corr A b (x-y) := by
    have p := size_pos.mpr hA
    unfold corr
    rw [←Equiv.sum_comp (Equiv.addLeft y) (fun z => mass A (x-y+z) * mass A z)]
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro z _
    change _ = size A * (size A / b) * (b * (mass A (x-y+(y+z)) * mass A (y+z)))
    rw [show x-y+(y+z) = x+z by abel]
    unfold mass
    field_simp
  unfold survives
  simp_rw [flag_and,all_flag,←prod_mul_distrib]
  rw [seq_sum univ m (fun z => flag (x+z ∈ A) * flag (y+z ∈ A)),h,mul_pow,mul_pow]

/-- Weighted sifting. Each index gets a label in the group.
Repeated labels implement arbitrary integral multiplicities. -/
theorem sift_count {X : Finset I} {Y : Finset J} (hX : X.Nonempty) (hY : Y.Nonempty)
    (x : I → G) (y : J → G) {A : Finset G} (hA : A.Nonempty)
    {b u v : ℝ} {n : ℕ} (hb : 0 < b) (hu : 0 < u) (hv : 0 ≤ v)
    (htiny : 40000000000 * v^n ≤ 1)
    (large : size X * size Y * u^n ≤ pairSum X Y (fun i j => corr A b (x i - y j) ^ n)) :
    ∃ s : Fin n → G,
      let L := X.filter (fun i => survives A s (x i))
      let R := Y.filter (fun j => survives A s (y j))
      size X * ((size A/b)^n * u^n)/4 ≤ size L ∧
      size Y * ((size A/b)^n * u^n)/4 ≤ size R ∧
      10000000000 * badWeight L R (fun i j => corr A b (x i - y j)) (v*u) ≤
        size L * size R := by
  have p := size_pos.mpr hA
  obtain ⟨s,_,h⟩ := sift_core hX hY
    (fun s : Fin n → G => fun i => survives A s (x i))
    (fun s : Fin n → G => fun j => survives A s (y j))
    (F:=fun i j => corr A b (x i - y j)) (fun i _ j _ => corr_nn A hb.le _)
    (pow_pos p n) (pow_pos (div_pos p hb) n) hu hv htiny
    (fun i _ => count_one A (x i) n) (fun j _ => count_one A (y j) n)
    (fun i _ j _ => count_two hA hb (x i) (y j) n) large
  exact ⟨s,h⟩

#print axioms sift_count
end ShiftRoth
