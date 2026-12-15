import SCuts
noncomputable section
namespace DropThree
open Finset Num
variable {d i j a b : ℕ} {S P Q : Vec d → Prop}

lemma count_mono (h : ∀ x, P x → S x) : Count d P ≤ Count d S := by
  induction d with
  | zero =>
    rw [Count,Count]
    split
    next p => rw [ite_eq_left (h _ p)]
    exact Nat.zero_le _
  | succ d ih =>
    rw [Count,Count]
    exact sum_le_sum fun _ _ => ih (fun _ => h _)
lemma count_two (h : ∀ x, P x → S x) (g : ∀ x, Q x → S x)
    (u : ∀ x, P x → Q x → False) : Count d P + Count d Q ≤ Count d S := by
  induction d with
  | zero =>
    rw [Count,Count,Count]
    split
    next p => rw [ite_eq_left (h _ p),ite_eq_right (u _ p),add_zero]
    rw [zero_add]
    split
    next q => rw [ite_eq_left (g _ q)]
    exact Nat.zero_le _
  | succ d ih =>
    rw [Count,Count,Count,← sum_add_distrib]
    exact sum_le_sum fun _ _ => ih (fun _ => h _) (fun _ => g _) (fun _ => u _)

def row (P : ℝ × Vec d → Prop) (i : ℕ) := Count d (fun x => P (mid i,x))

lemma row_mono {P Q : ℝ × Vec d → Prop} (h : ∀ x, P (mid i,x) → Q (mid j,x)) :
    row P i ≤ row Q j := count_mono h

def seg (a b : ℕ) (f : ℕ → ℕ) := ∑ i ∈ Ico a b, f i

lemma seg_mono {c e : ℕ} {f g : ℕ → ℕ} (h : a ≤ c) (k : e ≤ b ∨ c ≥ e)
    (l : ∀ i, c ≤ i → i < e → f i ≤ g i) :
    seg c e f ≤ seg a b g := by
  unfold seg
  refine le_trans (sum_le_sum fun i hi => l i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
    (sum_le_sum_of_subset ?_)
  intro i hi
  simp only [mem_Ico] at hi ⊢
  omega

lemma seg_scale {c e x y : ℕ} {f g : ℕ → ℕ} (h : a ≤ c) (k : e ≤ b ∨ c ≥ e)
    (l : ∀ i, c ≤ i → i < e → x*f i ≤ y*g i) :
    x*seg c e f ≤ y*seg a b g := by
  simp only [seg,mul_sum]
  exact seg_mono (f:=fun i => x*f i) (g:=fun i => y*g i) h k l

lemma seg_add (f : ℕ → ℕ) (h : a ≤ i) (k : i ≤ b) :
    seg a i f + seg i b f = seg a b f := sum_Ico_consecutive f h k
lemma seg_interval (f : ℕ → ℕ) (n : ℕ) : seg 0 n f = ∑ i ∈ range n, f i := by
  simp [seg]
lemma row_total (P : ℝ × Vec d → Prop) :
    Count (d+1) P = seg 0 240000 (row P) := by
  rw [seg_interval]
  rfl
lemma seg_lift (f : ℕ → ℕ) (n : ℕ) :
    seg (n+a) (n+b) f = seg a b (fun i => f (n+i)) := by
  unfold seg
  rw [sum_Ico_add,add_comm a n,add_comm b n]
lemma row_le {P : ℝ × Vec d → Prop} (h : i < 240000) :
    row P i ≤ Count (d+1) P := by
  rw [row_total,seg_interval]
  exact single_le_sum (f:=row P) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)

lemma halves (f : ℕ → ℕ) :
    seg 0 240000 f = seg 0 120000 f + seg 0 120000 (fun i => f (120000+i)) := by
  rw [← seg_lift f 120000]
  exact (seg_add f (by decide) (by decide)).symm

lemma scaled_row {P Q : ℝ × Vec d → Prop} {c e x y : ℕ}
    (h : a ≤ c) (k : e ≤ b ∨ c ≥ e)
    (l : ∀ i, c ≤ i → i < e → x*row P i ≤ y*row Q i) :
    x*seg c e (row P) ≤ y*seg a b (row Q) := seg_scale h k l

lemma seg_constant (n : ℕ) : seg a b (fun _ => n) = (b-a)*n := by
  simp [seg,Nat.card_Ico]

#print axioms count_two
end DropThree

