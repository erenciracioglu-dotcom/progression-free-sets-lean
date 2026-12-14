import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
noncomputable section
namespace ShiftRoth
open Finset
open scoped Classical

variable {G : Type*}

def size (s : Finset G) : ℝ := s.card

@[simp] lemma size_nonneg (s : Finset G) : 0 ≤ size s := Nat.cast_nonneg _
@[simp] lemma size_pos {s : Finset G} : 0 < size s ↔ s.Nonempty := by
  simp [size,card_pos]

lemma size_mono {s t : Finset G} (h : s ⊆ t) : size s ≤ size t := by
  unfold size
  exact_mod_cast card_le_card h

def flag (p : Prop) : ℝ := if p then 1 else 0

@[simp] lemma flag_zero {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag,h]
@[simp] lemma flag_one {p : Prop} (h : p) : flag p = 1 := by simp [flag,h]
@[simp] lemma flag_nn (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num
@[simp] lemma flag_le (p : Prop) : flag p ≤ 1 := by unfold flag; split <;> norm_num
lemma flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases a : p
  · rw [flag_one a, flag_one (h a)]
  · rw [flag_zero a]
    exact flag_nn _

lemma sum_flag (s : Finset G) (p : G → Prop) [DecidablePred p] :
    ∑ i ∈ s, flag (p i) = size (s.filter p) := by
  classical
  have core : ∀ i : G, flag (p i) = if p i then (1:ℝ) else 0 := by
    intro i
    by_cases a : p i <;> simp [flag,a]
  simp_rw [core]
  rw [← sum_filter]
  simp [size]

variable {H : Type*}

lemma sum_bound {s : Finset G} {f : G → ℝ} {b : ℝ}
    (h : ∀ i ∈ s, f i ≤ b) : ∑ i ∈ s, f i ≤ size s * b := by
  simpa [size] using sum_le_card_nsmul s f b h

lemma bound_sum {s : Finset G} {f : G → ℝ} {b : ℝ}
    (h : ∀ i ∈ s, b ≤ f i) : size s * b ≤ ∑ i ∈ s, f i := by
  calc
    size s * b = ∑ _i ∈ s, b := by simp [size]
    _ ≤ _ := sum_le_sum h

lemma sum_size_mul (s : Finset G) (b : ℝ) : ∑ _i ∈ s, b = size s * b := by
  simp [size]

@[simp] lemma size_product (s : Finset G) (t : Finset H) :
    size (s ×ˢ t) = size s * size t := by simp [size]

def seqs (s : Finset G) (m : ℕ) : Finset (Fin m → G) :=
  Fintype.piFinset (fun _ => s)

@[simp] lemma size_seqs (s : Finset G) (m : ℕ) :
    size (seqs s m) = size s ^ m := by
  simp [size,seqs,Fintype.card_piFinset]

@[simp] lemma mem_seqs {s : Finset G} {m : ℕ} {u : Fin m → G} :
    u ∈ seqs s m ↔ ∀ i, u i ∈ s := Fintype.mem_piFinset

lemma seq_sum (s : Finset G) (m : ℕ) (f : G → ℝ) :
    (∑ u ∈ seqs s m, ∏ i, f (u i)) = (∑ i ∈ s, f i)^m := by
  unfold seqs
  rw [← prod_univ_sum (κ:=fun _ : Fin m => G) (fun _ => s) (fun _ => f)]
  simp

def avg (s : Finset G) (f : G → ℝ) := (∑ i ∈ s, f i) / size s

lemma size_avg {s : Finset G} (hs : s.Nonempty) (f : G → ℝ) :
    size s * avg s f = ∑ i ∈ s, f i := by
  unfold avg
  rw [mul_div_cancel₀ _ (size_pos.mpr hs).ne']

lemma avg_mono {s : Finset G} {f g : G → ℝ} (h : ∀ i ∈ s, f i ≤ g i) :
    avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (size_nonneg _)

lemma avg_const {s : Finset G} (hs : s.Nonempty) (c : ℝ) :
    avg s (fun _ => c) = c := by
  unfold avg
  rw [sum_size_mul, mul_div_cancel_left₀ _ (size_pos.mpr hs).ne']

lemma avg_upper {s : Finset G} (hs : s.Nonempty) {f : G → ℝ} {c : ℝ}
    (h : ∀ i ∈ s, f i ≤ c) : avg s f ≤ c := (avg_mono h).trans_eq (avg_const hs c)

lemma avg_lower {s : Finset G} (hs : s.Nonempty) {f : G → ℝ} {c : ℝ}
    (h : ∀ i ∈ s, c ≤ f i) : c ≤ avg s f := (avg_const hs c).symm.trans_le (avg_mono h)

lemma avg_add (s : Finset G) (f g : G → ℝ) :
    avg s (fun i => f i + g i) = avg s f + avg s g := by
  simp [avg,sum_add_distrib,add_div]
lemma avg_sub (s : Finset G) (f g : G → ℝ) :
    avg s (fun i => f i - g i) = avg s f - avg s g := by
  simp [avg,sum_sub_distrib, sub_div]
lemma avg_mul (s : Finset G) (f : G → ℝ) (c : ℝ) :
    avg s (fun i => f i * c) = avg s f * c := by
  unfold avg
  rw [← sum_mul]
  ring
lemma mul_avg (s : Finset G) (c : ℝ) (f : G → ℝ) :
    avg s (fun i => c * f i) = c * avg s f := by
  unfold avg
  rw [← mul_sum]
  ring

lemma avg_swap (s : Finset G) (t : Finset H) (f : G → H → ℝ) :
    avg s (fun i => avg t (fun j => f i j)) = avg t (fun j => avg s (fun i => f i j)) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  ring

-- A real-valued pigeonhole lemma for many subsets of the same universe.
theorem common {s : Finset G} {u : Finset H} (hu : u.Nonempty) (T : G → Finset H)
    {q : ℝ} (h : ∀ x ∈ s, T x ⊆ u) (hq : ∀ x ∈ s, q ≤ size (T x)) :
    ∃ y ∈ u, ∃ Z ⊆ s, size s * q ≤ size u * size Z ∧ ∀ x ∈ Z, y ∈ T x := by
  classical
  let f := fun y => size (s.filter fun x => y ∈ T x)
  have a : size s * q ≤ ∑ y ∈ u, f y := by
    calc
      _ ≤ ∑ x ∈ s, size (T x) := bound_sum hq
      _ = ∑ x ∈ s, ∑ y ∈ u, flag (y ∈ T x) := by
        apply sum_congr rfl
        intro x hx
        rw [sum_flag]
        congr 1
        ext y
        simp only [mem_filter]
        exact ⟨fun hy => ⟨h x hx hy,hy⟩,And.right⟩
      _ = _ := by
        rw [sum_comm]
        simp_rw [sum_flag]
        rfl
  obtain ⟨y,hy,hmax⟩ := exists_max_image u f hu
  exact ⟨y,hy,s.filter (fun x => y ∈ T x),filter_subset _ _,
    a.trans (sum_bound hmax),fun x hx => (mem_filter.mp hx).2⟩

lemma avg_nonneg {s : Finset G} {f : G → ℝ} (h : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ avg s f := div_nonneg (sum_nonneg h) (size_nonneg _)

lemma avg_flag (s : Finset G) (f : G → Prop) [DecidablePred f] :
    avg s (fun y => flag (f y)) = size (s.filter f) / size s := by
  unfold avg
  rw [sum_flag]

lemma avg_congr {s : Finset G} {f g : G → ℝ} (h : ∀ x ∈ s, f x = g x) :
    avg s f = avg s g := by
  unfold avg
  rw [sum_congr rfl h]

lemma avg_flag_nn (s : Finset G) (p : G → Prop) : 0 ≤ avg s (fun i => flag (p i)) :=
  avg_nonneg (fun _ _ => flag_nn _)

lemma common_ne {s : Finset G} {u : Finset H} (hs : s.Nonempty) (hu : u.Nonempty)
    (T : G → Finset H) {q : ℝ} (hp : 0 < q)
    (h : ∀ x ∈ s, T x ⊆ u) (hq : ∀ x ∈ s, q ≤ size (T x)) :
    ∃ y ∈ u, ∃ Z ⊆ s, Z.Nonempty ∧ size s * q ≤ size u * size Z ∧ ∀ x ∈ Z, y ∈ T x := by
  obtain ⟨y,hy,Z,sub,hg,hz⟩ := common hu T h hq
  have p := lt_of_lt_of_le (mul_pos (size_pos.mpr hs) hp) hg
  refine ⟨y,hy,Z,sub,?_,hg,hz⟩
  exact size_pos.mp (pos_of_mul_pos_right p (size_nonneg u))

end ShiftRoth

