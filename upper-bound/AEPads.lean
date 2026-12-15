import AEGram
import AECorr
noncomputable section
namespace ShiftRoth
open Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
def balance (A B : Finset G) (x : G) := mass A x - mass B x

lemma shift_sum (d : G) (f : G → ℝ) : ∑ x, f (d+x) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addLeft d) f

omit [AddCommGroup G] in
lemma mixed {A B : Finset G} (ha : A.Nonempty)
    (g : G → G) (h : ∀ y ∈ A, g y ∈ B) :
    (∑ y, mass B (g y)*mass A y) = 1/size B := by
  calc
    _ = ∑ y, 1/size B * mass A y := by
      apply sum_congr rfl
      intro y _
      by_cases b : y ∈ A
      · rw [show mass B (g y) = 1 / size B by unfold mass; rw [flag_one (h y b)]]
      · rw [show mass A y = 0 by unfold mass; rw [flag_zero b, zero_div]]
        simp
    _ = _ := by rw [←mul_sum,mass_one ha,mul_one]

omit [AddCommGroup G] in
lemma pad_upper {B : Finset G} (hb : B.Nonempty) (g : G → G) :
    (∑ y, mass B (g y)*mass B y) ≤ 1/size B := by
  apply le_trans (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right
    (mass_le B (g y)) (mass_nn B y)))
  rw [←mul_sum,mass_one hb,mul_one]

omit [AddCommGroup G] in
lemma balanced_le {A B : Finset G} (ha : A.Nonempty) (hb : B.Nonempty)
    (g h : G → G)
    (gf : ∀ y ∈ A, g y ∈ B) (hf : ∀ y ∈ A, h y ∈ B)
    (inv : ∀ y, g (h y) = y) (perm : ∀ f : G → ℝ, ∑ y, f (h y) = ∑ y, f y) :
    (∑ y, balance A B (g y) * balance A B y) ≤
    (∑ y, mass A (g y)*mass A y) - 1/size B := by
  have left : (∑ y, mass A (g y)*mass B y) = 1/size B := by
    rw [←perm (fun z => mass A (g z)*mass B z)]
    simp_rw [inv]
    calc
      _ = ∑ y, mass B (h y) * mass A y := sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := mixed ha h hf
  unfold balance
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  linarith only [left,mixed ha g gf,pad_upper hb g]

lemma balance_diff {A B : Finset G} (ha : A.Nonempty) (hb : B.Nonempty)
    {b : ℝ} (h0 : 0 ≤ b) (pr : 999/1000 ≤ b/size B) (d : G)
    (inc : ∀ y ∈ A, d+y ∈ B) (dec : ∀ y ∈ A, -d+y ∈ B) :
    999/1000 + b*diffK (balance A B) d ≤ corr A b d := by
  have a := balanced_le ha hb (fun y => d+y) (fun y => -d+y)
    inc dec (fun _ => by abel) (shift_sum (-d))
  unfold diffK corr
  have h := mul_le_mul_of_nonneg_left a h0
  rw [mul_sub,mul_one_div] at h
  linarith only [pr,h]

lemma balance_sum {A B : Finset G} (ha : A.Nonempty) (hb : B.Nonempty)
    {b : ℝ} (h0 : 0 ≤ b) (pr : 999/1000 ≤ b/size B) (d : G)
    (inc : ∀ y ∈ A, d-y ∈ B) :
    999/1000 + b*sumK (balance A B) d ≤ b*sumK (mass A) d := by
  have a := balanced_le ha hb (fun y => d-y) (fun y => d-y)
    inc inc (sub_sub_cancel d) (comp_sub_left d)
  unfold sumK
  have h := mul_le_mul_of_nonneg_left a h0
  rw [mul_sub,mul_one_div] at h
  linarith only [pr,h]

end ShiftRoth
