import AEWalk
import AERestart
noncomputable section
namespace ShiftRoth
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G]
def smear (Y : Finset G) (f : G → ℝ) (d : G) := avg Y (fun y => f (d+y))
def cross (F : G → ℝ) (Y M : Finset G) (d : G) :=
  avg M (fun z => avg Y (fun y => F (d+(y-z))))

lemma smooth_trans (Z : Finset G) (f : G → ℝ) (n : ℕ) (a x : G) :
    smooth Z (fun y => f (a+y)) n x = smooth Z f n (a+x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [smooth,walk,ih,add_assoc]

lemma smooth_const (Z : Finset G) (f : G → ℝ) (n : ℕ) (c : ℝ) (x : G) :
    smooth Z (fun y => c * f y) n x = c * smooth Z f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [smooth,walk,ih,mul_avg]

lemma smooth_avg {I : Type*} (Z : Finset G) (n : ℕ) (s : Finset I) (f : I → G → ℝ)
    (x : G) :
    smooth Z (fun y => avg s (fun i => f i y)) n x = avg s (fun i => smooth Z (f i) n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [smooth,walk,ih]
    rw [avg_swap s]
    apply avg_congr
    intro y _
    rw [avg_swap]

lemma smooth_sum {I : Type*} (Z : Finset G) (n : ℕ) (s : Finset I) (f : I → G → ℝ)
    (x : G) :
    smooth Z (fun y => ∑ i ∈ s, f i y) n x = ∑ i ∈ s, smooth Z (f i) n x := by
  by_cases h : s.Nonempty
  · have eq : (fun y => ∑ i ∈ s, f i y) = fun y => size s * avg s (fun i => f i y) := by
      ext
      exact (size_avg h _).symm
    rw [eq,smooth_const,smooth_avg,size_avg h]
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [sum_empty]
    simpa using smooth_const Z (fun _ => 0) n 0 x

lemma smooth_mono {Z : Finset G} {f g : G → ℝ} (h : ∀ x, f x ≤ g x) (n : ℕ) (x : G) :
    smooth Z f n x ≤ smooth Z g n x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [smooth,smooth]
    exact avg_mono fun _ _ => avg_mono fun _ _ => ih _

lemma smooth_lower {Z : Finset G} (z : Z.Nonempty) {f : G → ℝ} {c : ℝ}
    (h : ∀ x, c ≤ f x) (n : ℕ) (x : G) : c ≤ smooth Z f n x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [smooth]
    exact avg_lower z fun _ _ => avg_lower z fun _ _ => ih _

lemma smooth_upper {Z : Finset G} (z : Z.Nonempty) {f : G → ℝ} {c : ℝ}
    (h : ∀ x, f x ≤ c) (n : ℕ) (x : G) : smooth Z f n x ≤ c := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [smooth]
    exact avg_upper z fun _ _ => avg_upper z fun _ _ => ih _

lemma smooth_rate {S M Z Y : Finset G} (z : Z.Nonempty)
    (h : Period S M Z Y) (n : ℕ) (d : G) :
    rate S Y M d - n*(18/10000000) ≤ smooth Z (rate S Y M) n d := by
  induction n generalizing d with
  | zero => simp [smooth]
  | succ n ih =>
    rw [smooth]
    apply avg_lower z
    intro x hx
    apply avg_lower z
    intro y hy
    apply le_trans _ (ih (d+(x-y)))
    push_cast
    linarith [(abs_le.mp (h x hx y hy d)).1]

lemma starting_rate {S Y M : Finset G} (hy : Y.Nonempty)
    (h : ∀ y ∈ Y, (9999:ℝ)/10000 ≤ goodAt S M y) :
    (9999:ℝ)/10000 ≤ rate S Y M 0 := by
  unfold rate row
  simp only [sub_zero]
  rw [avg_swap]
  exact avg_lower hy h

lemma smooth_signal {S M Z Y : Finset G} (z : Z.Nonempty) (hy : Y.Nonempty)
    (h : Period S M Z Y) {F : G → ℝ} (hf : ∀ x, 0 ≤ F x)
    {σ : ℝ} (hs : 0 ≤ σ)
    (level : ∀ d ∈ S, 995/1000*σ ≤ F d)
    (start : ∀ y ∈ Y, (9999:ℝ)/10000 ≤ goodAt S M y) :
    994/1000 * σ ≤ smooth Z (cross F Y M) 10 0 := by
  have c : ∀ d, 995/1000*σ * rate S Y M d ≤ cross F Y M d := by
    intro d
    unfold rate row cross
    rw [←mul_avg]
    apply avg_mono
    intro u _
    rw [←mul_avg]
    apply avg_mono
    intro v _
    unfold hit
    rw [show v-(u-d) = d+(v-u) by abel]
    by_cases hd : d+(v-u) ∈ S
    · rw [flag_one hd,mul_one]
      exact level _ hd
    · rw [flag_zero hd,mul_zero]
      exact hf _
  apply le_trans _ (smooth_mono (Z:=Z) c 10 0)
  rw [smooth_const]
  have p := smooth_rate z h 10 0
  have r := starting_rate hy start
  push_cast at p
  have a : 999/1000 ≤ smooth Z (rate S Y M) 10 0 := by linarith
  linarith only [mul_le_mul_of_nonneg_left a hs,hs]

variable [Fintype G]

lemma mix_identity (A Y M : Finset G) (b : ℝ) (d : G) :
    cross (corr A b) Y M d =
      b * ∑ x, smear M (mass A) x * smear Y (mass A) (x+d) := by
  have swap : ∀ y z, corr A b (d+(y-z)) =
      b * ∑ x, mass A (x+z)*mass A (x+d+y) := by
    intro y z
    unfold corr
    rw [←Equiv.sum_comp (Equiv.addRight z) (fun x => mass A (d+(y-z)+x)*mass A x)]
    congr 1
    apply sum_congr rfl
    intro x _
    change mass A (d+(y-z)+(x+z))*mass A (x+z) = _
    rw [show d+(y-z)+(x+z)=x+d+y by abel,mul_comm]
  unfold cross
  simp_rw [swap,←mass_avg]
  simp only [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ)]
  unfold smear
  simp_rw [←mass_avg]
  simp only [sum_mul,mul_sum]
  -- The three nested sums can be put in the order x,z,y.
  calc
    _ = ∑ y, ∑ x, ∑ z, mass A (x+z)*mass A (x+d+y)*mass Y y*mass M z*b := by
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro z _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro z _
      ring

lemma self_identity (A Y : Finset G) (b : ℝ) :
    energy (corr A b) Y Y = b * ∑ x, (smear Y (mass A) x)^2 := by
  have e := mix_identity A Y Y b 0
  simp only [cross,zero_add,add_zero,←sq] at e
  unfold energy
  rw [avg_swap]
  exact e

lemma smooth_mix (A Y M Z : Finset G) (b : ℝ) (n : ℕ) (d : G) :
    smooth Z (cross (corr A b) Y M) n d =
      b * ∑ x, smear M (mass A) x * smooth Z (smear Y (mass A)) n (x+d) := by
  rw [show cross (corr A b) Y M = _ from funext (mix_identity A Y M b)]
  rw [smooth_const,smooth_sum Z n univ
    (fun x y => smear M (mass A) x * smear Y (mass A) (x+y))]
  simp_rw [smooth_const,smooth_trans]

end ShiftRoth
