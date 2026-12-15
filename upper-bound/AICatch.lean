import AINarrow
import AGMass
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [AddCommGroup G]
variable {X S P M U : Finset G} {B K C c : ℝ} {a d : G} {N : G → Finset G}

lemma catch_row (hm : M.Nonempty) (hp : P.Nonempty)
    (bg : 10 ≤ B) (high : 9/10*exp (-B) ≤ rate S P M d)
    (lo : outside S P U M d ≤ exp (-B)/4) :
    Paid (size P) (size (P.filter fun y => y+d ∈ U)) (2*B) := by
  have h : rate S P M d ≤ outside S P U M d +
      avg P (fun y => flag (y+d ∈ U)) := by
    unfold rate row outside
    rw [←avg_const hm (avg P (fun y => flag (y+d ∈ U))),←avg_add]
    apply avg_mono
    intro z _
    rw [←avg_add]
    apply avg_mono
    intro y _
    unfold hit spr spark
    by_cases u : y+d ∈ U
    · rw [flag_one u]
      exact (flag_le _).trans (le_add_of_nonneg_left (flag_nn _))
    simp [u,show y-(z-d)=y+d-z by abel]
  have l : 2*exp (-(2*B)) ≤ exp (-B) := by
    have t : 2 ≤ exp B := by linarith only [bg,add_one_le_exp B]
    apply (mul_le_mul_of_nonneg_right t (exp_pos _).le).trans_eq
    rw [←exp_add,show B + -(2*B) = -B by ring]
  rw [Paid.neg_bound,←le_div_iff₀ (size_pos.mpr hp),←avg_flag]
  linarith only [h,lo,high,l,exp_pos (-B)]

lemma catch_rows (hx : X.Nonempty) (hn : ∀ x ∈ X, (N x).Nonempty)
    (hm : M.Nonempty) (bg : 10 ≤ B)
    (high : ∀ x ∈ X, 9/10*exp (-B) ≤ rate S (N x) M (x-a))
    (lo : Moving.spreadAvg S X N U M a < exp (-(2*B))) :
    ∃ Z ⊆ X, Z.Nonempty ∧ Paid (size X) (size Z) 2 ∧
      ∀ x ∈ Z, Paid (size (N x)) (size ((N x).filter fun y => y+(x-a) ∈ U)) (2*B) := by
  have l : exp (-(2*B)) ≤ exp (-B)/4/2 := by
    have t : 8 ≤ exp B := by linarith only [bg,add_one_le_exp B]
    have y := mul_le_mul_of_nonneg_right t (exp_pos (-(2*B))).le
    rw [←exp_add,show B + -(2*B) = -B by ring] at y
    linarith only [y]
  obtain ⟨Z,zx,zn,price,g⟩ := neglect hx (fun x => outside S (N x) U M (x-a))
    (fun _ _ => avg_nonneg fun _ _ => avg_nonneg fun _ _ => flag_nn _) (by positivity)
    (lo.le.trans l)
  exact ⟨Z,zx,zn,Paid.by_factor (b:=2) (size_nonneg _) (by linarith) (by norm_num),
    fun x i => catch_row hm (hn x (zx i)) bg (high x (zx i)) (g x i)⟩

#print axioms catch_rows
end ShiftRoth.Pair.Optimize.Levels

