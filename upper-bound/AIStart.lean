import AIScore
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t : ℝ} {W : ℝ → Finset G} {U : Finset G}

lemma price_log {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) : Paid x y a ↔ log x ≤ a + log y := by
  rw [Paid,←log_le_log_iff hx (mul_pos (exp_pos _) hy),log_mul (exp_pos _).ne' hy.ne',log_exp]

lemma phi_small {y : ℝ} (hy : 0 ≤ y) (pg : 1 ≤ g) :
    phi g y ≤ 2*y := by
  have a : y/(1+y) ≤ y := div_le_self hy (by linarith)
  unfold phi
  linarith only [a,div_le_self hy pg]

lemma phi_seed (p : Plan L D) {y : ℝ} (hy : 103/100 ≤ y) :
    26/1000 ≤ phi L (log y) := by
  have a : 28/1000 ≤ log y := by
    rw [le_log_iff_exp_le (by linarith)]
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by linarith)
  have w : 26/1000 ≤ log y/(1+log y) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  exact w.trans (le_add_of_nonneg_right (div_nonneg (by linarith) p.lp.le))

lemma start_best (p : Plan L D)
    (best : Best A U W b L D g t h P)
    {Y : Finset G} {f : G → ℝ}
    (seed : Fits A U W b L L 0 f Y) (sc : Paid (size U) (size Y) (D/1000))
    (se : 103/100 ≤ self f b Y) :
    11/1000 ≤ log (self h b P) ∧ t ≤ 3*D ∧ Paid (size U) (size P) (3*D) := by
  have pu := size_pos.mpr (seed.ne.mono seed.inU)
  have sd := (price_log pu (size_pos.mpr seed.ne)).mp sc
  have su := log_le_log (size_pos.mpr best.ne) (size_mono best.inU)
  have w := best.wide _ _ _ _ seed
  unfold score at w
  have pd := p.dp
  have aux : log (size U) + t + D*(23/1000) ≤ log (size P) + D*phi g (log (self h b P)) := by
    linarith only [sd,w,mul_le_mul_of_nonneg_left (phi_seed p se) pd.le,p.ge,p.room]
  have e := best.toFits.level
  have tn := best.tn
  have small := mul_le_mul_of_nonneg_left (phi_small e.1 best.gl) pd.le
  have bound : phi g (log (self h b P)) ≤ 2 := by
    have m := div_le_one_of_le₀ (show log (self h b P) ≤ 1+log (self h b P) by linarith)
      (by linarith only [e.1])
    unfold phi
    linarith only [m,div_le_one_of_le₀ e.2 (by linarith only [best.gl])]
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ pd
    linarith only [aux,tn,su,pd,small]
  · linarith only [aux,su,pd,mul_le_mul_of_nonneg_left bound pd.le]
  · rw [price_log pu (size_pos.mpr best.ne)]
    linarith only [aux,tn,pd,mul_le_mul_of_nonneg_left bound pd.le]

#print axioms start_best
end ShiftRoth.Pair.Optimize.Levels
