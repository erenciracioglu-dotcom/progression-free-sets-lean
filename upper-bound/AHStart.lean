import AHScore
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L q D z s t : ℝ} {W : ℝ → Finset G} {U : Finset G}

lemma price_log {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) : Paid x y a ↔ log x ≤ a + log y := by
  rw [Paid,←log_le_log_iff hx (mul_pos (exp_pos _) hy),log_mul (exp_pos _).ne' hy.ne',log_exp]

lemma phi_small (p : Plan L q D) {y : ℝ} (hy : 0 ≤ y) :
    phi L q y ≤ (1001/1000)*y := by
  have m : q/L ≤ 1/1000 := (div_le_iff₀ p.lp).mpr (by linarith only [p.small,p.qp])
  unfold phi
  linarith only [log_le_sub_one_of_pos (show 0 < 1+y by linarith),
    mul_le_mul_of_nonneg_right m hy]

lemma phi_large (p : Plan L q D) {y : ℝ} (hy : 0 ≤ y) (h : y ≤ L) :
    phi L q y ≤ 4*q := by
  have lb := p.large
  have e : 1+y ≤ 2*L := by linarith only [lb,h]
  have a := log_le_log (show 0 < 1+y by linarith) e
  rw [log_mul (by norm_num) p.lp.ne'] at a
  have b := mul_le_mul_of_nonneg_left h (div_nonneg p.qp.le p.lp.le)
  rw [div_mul_cancel₀ _ p.lp.ne'] at b
  unfold phi
  linarith only [a,b,p.logL,p.one,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma phi_seed (p : Plan L q D) {y : ℝ} (hy : 103/100 ≤ y) :
    26/1000 ≤ phi L q (log y) := by
  have l : ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → exp x ≤ 1/(1-x) :=
    fun x hx ht => exp_bound_div_one_sub_of_interval hx (by linarith)
  have a : 28/1000 ≤ log y := by
    rw [le_log_iff_exp_le (by linarith)]
    exact (l _ (by norm_num) (by norm_num)).trans (by linarith)
  have w : 26/1000 ≤ log (1+log y) := by
    rw [le_log_iff_exp_le (by linarith)]
    exact (l _ (by norm_num) (by norm_num)).trans (by linarith)
  exact w.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg p.qp.le p.lp.le) (by linarith)))

lemma start_best (p : Plan L q D)
    (best : Best A U W b L q D g t h P)
    {Y : Finset G} {f : G → ℝ}
    (seed : Fits A U W b L L 0 f Y) (sc : Paid (size U) (size Y) (D/1000))
    (se : 103/100 ≤ self f b Y) :
    15/1000 ≤ log (self h b P) ∧ ∃ C, D ≤ C ∧ C ≤ 10*D*q ∧ C ≤ 10*D*g ∧
      t ≤ C ∧ Paid (size U) (size P) C := by
  have pg := best.gl
  have pu := size_pos.mpr (seed.ne.mono seed.inU)
  have sd := (price_log pu (size_pos.mpr seed.ne)).mp sc
  have su := log_le_log (size_pos.mpr best.ne) (size_mono best.inU)
  have cap : log L/(1000*q) ≤ 2/1000 :=
    (div_le_iff₀ (by linarith only [p.qp])).mpr (by linarith only [p.logL])
  have nn := div_nonneg (log_nonneg pg) (show 0 ≤ 1000*q by linarith only [p.qp])
  have w := best.wide _ _ _ _ seed
  unfold score at w
  have pd := p.dp
  have aux : log (size U) + t + D*(20/1000) ≤ log (size P) + D*phi L q (log (self h b P)) := by
    linarith only [sd,w,mul_nonneg pd.le nn,mul_le_mul_of_nonneg_left cap pd.le,
      mul_le_mul_of_nonneg_left (phi_seed p se) pd.le,p.large,p.room]
  have e := best.toFits.level
  have tn := best.tn
  have small := mul_le_mul_of_nonneg_left (phi_small p e.1) pd.le
  have z : 15/1000 ≤ log (self h b P) := by
    apply le_of_mul_le_mul_left _ pd
    linarith only [aux,tn,su,pd,small]
  refine ⟨z,D*(1+phi L q (log (self h b P))),?_,?_,?_,?_,?_⟩
  · linarith only [aux,tn,su,pd]
  · linarith only [mul_le_mul_of_nonneg_left (phi_large p e.1 (e.2.trans best.gu)) pd.le,
      mul_le_mul_of_nonneg_left p.one pd.le,pd]
  · linarith only [small,mul_le_mul_of_nonneg_left pg pd.le,mul_le_mul_of_nonneg_left e.2 pd.le,pd]
  · linarith only [aux,su,pd]
  · rw [price_log pu (size_pos.mpr best.ne)]
    linarith only [aux,tn,pd]

#print axioms start_best
end ShiftRoth.Pair.Optimize

