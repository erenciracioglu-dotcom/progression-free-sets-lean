import AIMeet
import AIChoose
import AIStop
import AITake
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}

lemma small_factor : (1001:ℝ)/1000 ≤ exp (9999/10^7) := by
  have a : 1+9999/(2*10^7) ≤ exp (9999/(2*10^7)) := by
    linarith only [add_one_le_exp (9999/(2*10^7))]
  have w := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1+9999/(2*10^7)) a
  rw [←exp_add,show (9999:ℝ)/(2*10^7)+9999/(2*10^7)=9999/10^7 by norm_num] at w
  exact le_trans (by norm_num) w

lemma Plane.shrink (p : Plane L D g z s R J T) :
    exp (11/1000-1/10^9) ≤ exp z*(1-162*err D s T) := by
  apply le_trans (exp_le_exp.mpr (show 11/1000-1/10^9 ≤ z-1/10^9 by linarith only [p.zl]))
  rw [exp_sub,div_le_iff₀ (exp_pos _),mul_assoc]
  apply le_mul_of_one_le_right (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (1/10^9))
    (by linarith only [p.maxErr]))
  linarith only [p.maxErr]

theorem earn (o : Opt A U W b L D g z s t h P)
    (p : Plane L D g z s R J T) {n : ℕ} (nr : R = idx (n+1))
    (a : Choice h P b z (idx n) j) (vn : V.Nonempty)
    (en : exp z*(1-162*err D s T) ≤ self (smooth h V) b P) :
    ∃ x, 1001/1000*exp (max 1 (j/2)/100) ≤ b*smooth (mass A) V x := by
  have bp := o.best.bound.bp
  have m := p.err_frac
  rw [nr,idx_step] at m
  have e : 162 * err D s T ≤ 1/(10^20*idx n) := by
    apply (le_div_iff₀ (by have := idx_p n; positivity)).mpr
    linarith only [m]
  have ev : Eligible h P b z (idx n) V :=
    ⟨vn,(mul_le_mul_of_nonneg_left (sub_le_sub_left e 1) (exp_pos _).le).trans en⟩
  by_contra! no
  have up : ∀ x, b*smooth h V x ≤ exp (9999/10^7+max 1 (j/2)/100) := by
    intro x
    obtain ⟨y,hy⟩ := o.best.blend.max V x
    rw [exp_add]
    exact ((mul_le_mul_of_nonneg_left hy bp.le).trans (no y).le).trans
      (mul_le_mul_of_nonneg_right small_factor (exp_pos _).le)
  by_cases le : 1 ≤ j/2
  · rw [max_eq_right le] at up
    obtain ⟨x,hx⟩ := a.least V ev
    rcases le_max_iff.mp hx with u|u
    · linarith only [exp_le_exp.mp u,le]
    · linarith only [exp_le_exp.mp (u.trans (up x)),le]
  rw [max_eq_left (le_of_not_ge le)] at up
  have u := o.best.blend.smooth vn
  have bound : Bound (smooth h V) b (9999/10^7+1/100) := ⟨bp,u.nn,u.one,up⟩
  have w := exp_le_exp.mp ((p.shrink.trans en).trans (bound.cap o.best.ne))
  norm_num at w

#print axioms earn
end ShiftRoth.Pair.Optimize.Levels
