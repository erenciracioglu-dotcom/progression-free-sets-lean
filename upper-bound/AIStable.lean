import AIChoose
import AIIndices
import AIVariance
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {L D g z s R J T K v B C c r j : ℝ}

lemma Level.loss_bounds (p : Level L D g z s R J T K v B r j) :
    4*s/D ≤ 1/(10^20*r) ∧ 2*s*(T/10^9)/D ≤ 1/(10^20*r) ∧
    1/(10^20*r) ≤ 1/10^20 ∧ 1/(10^20*r) ≤ v/1000 := by
  have dp := p.toPlan.dp
  have rp : 0 < r := by linarith only [p.one]
  have t := p.tp
  have sp := p.sp
  have m := mul_le_mul_of_nonneg_left p.within (mul_pos t sp).le
  refine ⟨?_,?_,?_,?_⟩
  · rw [div_le_div_iff₀ dp (by positivity)]
    have a : 10^10 ≤ T := by linarith only [p.toPlane.tall,p.toPlan.ge]
    linarith only [m,p.stop,mul_le_mul_of_nonneg_right a (mul_pos sp rp).le,mul_pos sp rp]
  · rw [div_le_div_iff₀ dp (by positivity)]
    linarith only [m,p.stop,mul_pos (mul_pos t sp) rp]
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [p.one]
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [p.vr]

variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}

theorem stable (o : Opt A U W b L D g z s t h P)
    (p : Level L D g z s R J T K v B r j) (w : Eligible h P b z r V)
    (ne : Y.Nonempty) (sub : Y ⊆ P) (pay : Paid (size P) (size Y) (T/10^9)) :
    exp (z-v/2) ≤ self (smooth h V) b Y := by
  let e := 1/(10^20*r)
  obtain ⟨e1,e2,e3,e4⟩ := p.loss_bounds
  have sp := p.sp
  have dp := p.toPlan.dp
  have tp := p.tp
  have rp : 0 < r := by linarith only [p.one]
  have ep : 0 < e := by unfold e; positivity
  have cost := o.price o.best.ne sub pay (by positivity)
    (by linarith only [p.toPlane.small,mul_pos dp p.toPoint.zp,dp])
  have cap : self h b Y ≤ exp z * (1+2*e) := by
    apply cost.trans
    exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr e2).trans
      (exp_small ep.le (by linarith only [e3]))) (exp_pos _).le
  have low : exp z * (1-e) ≤ energy (kernel h b) Y P := by
    apply le_trans _ (o.every ne sub)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    unfold e
    linarith only [e1,div_pos sp dp,show 2*s/D=2*(s/D) by ring,show 4*s/D=4*(s/D) by ring]
  have u := variance h o.best.bound.bp.le w.1 P Y
  rw [o.val] at u
  have w' : exp z * (1-e) ≤ self (smooth h V) b P := w.2
  have a : exp z * (1-10*e) ≤ self (smooth h V) b Y := by
    linarith only [cap,low,u,w',mul_pos (exp_pos z) ep]
  apply le_trans _ a
  rw [exp_sub,div_le_iff₀ (exp_pos _),mul_assoc]
  apply le_mul_of_one_le_right (exp_pos _).le
  exact cancel_error (half_pos p.vp)
    (by unfold e; linarith only [e4,p.vp]) (by unfold e; linarith only [e3])

#print axioms stable
end ShiftRoth.Pair.Optimize.Levels
