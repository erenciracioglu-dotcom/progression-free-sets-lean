import AECorr
noncomputable section
namespace ShiftRoth
open Finset
open scoped Classical
variable {G I J : Type*} [Fintype G] [AddCommGroup G]

def success (F : G → ℝ) (w : ℝ) (M : Finset G) (y : G) :=
  avg M (fun z => flag (w ≤ F (y-z)))

def rows (F : G → ℝ) (w : ℝ) (Y M : Finset G) :=
  ∀ y ∈ Y, (9999:ℝ)/10000 ≤ success F w M y

def energy (F : G → ℝ) (X Y : Finset G) :=
  avg X (fun i => avg Y (fun j => F (i-j)))

omit [Fintype G] in
lemma rows_mono {F : G → ℝ} {Y M : Finset G} {u w : ℝ}
    (h : rows F u Y M) (hw : w ≤ u) : rows F w Y M := by
  intro y hy
  exact (h y hy).trans (avg_mono fun z _ => flag_mono (hw.trans ·))

theorem sift {X : Finset I} {Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty)
    (x : I → G) {A : Finset G} (hA : A.Nonempty)
    {b u v : ℝ} {n : ℕ} (hb : 0 < b) (hu : 0 < u) (hv : 0 ≤ v)
    (htiny : 40000000000 * v^n ≤ 1)
    (large : size X * size Y * u^n ≤ pairSum X Y (fun i j => corr A b (x i - j) ^ n)) :
    ∃ U ⊆ X, ∃ R ⊆ Y, size X * ((size A/b)*u)^n / 8 ≤ size U ∧
      size Y * ((size A/b)*u)^n / 8 ≤ size R ∧
      ∀ i ∈ U, (9999:ℝ)/10000 ≤ success (corr A b) (v*u) R (x i) := by
  obtain ⟨s,hl,hr,h⟩ := sift_count hX hY x id hA hb hu hv htiny large
  let L := X.filter (fun i => survives A s (x i))
  let R := Y.filter (fun j => survives A s j)
  have p := size_pos.mpr hA
  have r := size_pos.mpr hY
  have r0 : 0 < size Y * ((size A/b)^n * u^n)/4 := by positivity
  have hR : R.Nonempty := size_pos.mp (r0.trans_le hr)
  obtain ⟨U,sub,hsize,hg⟩ := prune (X:=L) hR (F:=fun i j => corr A b (x i - j))
    (w:=v*u) h
  refine ⟨U,sub.trans (filter_subset _ _),R,filter_subset _ _,?_,?_,hg⟩
  · rw [mul_pow]
    exact le_trans (by linarith only [hl] : size X * ((size A/b)^n * u^n)/8 ≤ size L / 2) hsize
  · rw [mul_pow]
    change _ ≤ size R at hr
    linarith only [r0,hr]

lemma bad_avg {X : Finset I} {Y : Finset J} (hX : X.Nonempty) (hY : Y.Nonempty)
    {F : I → J → ℝ} (hf : ∀ i ∈ X, ∀ j ∈ Y, 0 ≤ F i j)
    {w : ℝ} (hw : 0 ≤ w) (h : 10000000000 * badWeight X Y F w ≤ size X * size Y) :
    (9999:ℝ)/10000 * w ≤ avg X (fun i => avg Y (F i)) := by
  have p : size X * size Y * w ≤ pairSum X Y F + badWeight X Y F w * w := by
    unfold badWeight pairSum
    rw [mul_assoc,←sum_size_mul]
    simp only [sum_mul,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [←sum_size_mul]
    apply sum_le_sum
    intro j hj
    by_cases l : F i j < w
    · rw [flag_one l,one_mul]
      exact le_add_of_nonneg_left (hf _ hi _ hj)
    · rw [flag_zero l,zero_mul,add_zero]
      exact le_of_not_gt l
  rw [pair_avg hX hY] at p
  have pp := mul_pos (size_pos.mpr hX) (size_pos.mpr hY)
  apply le_of_mul_le_mul_left _ pp
  linarith only [p,mul_le_mul_of_nonneg_right h hw,mul_nonneg pp.le hw]

theorem sift_self {X A : Finset G} (hX : X.Nonempty) (hA : A.Nonempty)
    {b u v : ℝ} {n : ℕ} (hb : 0 < b) (hu : 0 < u) (hv : 0 ≤ v)
    (htiny : 40000000000 * v^n ≤ 1)
    (large : size X * size X * u^n ≤ pairSum X X (fun i j => corr A b (i - j) ^ n)) :
    ∃ P ⊆ X, size X * ((size A/b)*u)^n / 4 ≤ size P ∧
      (9999:ℝ)/10000 * (v*u) ≤ energy (corr A b) P P := by
  obtain ⟨s,hl,_,h⟩ := sift_count hX hX id id hA hb hu hv htiny large
  let P := X.filter (fun i => survives A s i)
  have p := size_pos.mpr hA
  have r := size_pos.mpr hX
  have hn : P.Nonempty := size_pos.mp (lt_of_lt_of_le (by positivity) hl)
  exact ⟨P,filter_subset _ _,by rw [mul_pow]; exact hl,
    bad_avg hn hn (F:=fun i j => corr A b (i-j)) (fun i _ j _ => corr_nn A hb.le _)
      (mul_nonneg hv hu.le) h⟩

#print axioms sift
#print axioms sift_self
end ShiftRoth
