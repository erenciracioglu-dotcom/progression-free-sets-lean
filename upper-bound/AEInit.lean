import AEWindows
noncomputable section
namespace ShiftRoth
open Real Finset
open scoped Classical

lemma fixed_sift : 40000000000 * ((999:ℝ)/1000)^100000 ≤ 1 := by
  have w : (999:ℝ)/1000 ≤ exp (-(1/1000)) := by linarith [add_one_le_exp (-(1/1000))]
  have hv := pow_le_pow_left₀ (by norm_num) w 100000
  rw [←exp_nat_mul,show ((100000:ℕ):ℝ) * -(1/1000) = -100 by norm_num,exp_neg] at hv
  have h : 40000000000 * (exp 100)⁻¹ ≤ 1 := by
    rw [←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [big_exp]
  exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 40000000000)).trans h

lemma init_cost {x y z L : ℝ} (hx : 0 ≤ x) (hL : 1 ≤ L)
    (b : exp (-L) ≤ z) (h : x*z^100000/8 ≤ y) :
    Paid x y (200000*L) := by
  rw [Paid.neg_bound]
  have expprice : 8 * exp (-(200000*L)) ≤ z^100000 := by
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le b _)
    have h1 : (8:ℝ) ≤ exp 8 := by linarith [add_one_le_exp 8]
    apply le_trans (mul_le_mul_of_nonneg_right h1 (exp_pos _).le)
    rw [←exp_add,←exp_nat_mul,exp_le_exp]
    push_cast
    linarith
  linarith only [h,mul_le_mul_of_nonneg_left expprice hx]

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem init_rows {P D U B W A : Finset G} (hp : P.Nonempty) (ha : A.Nonempty)
    (hd : D.Nonempty) (hb : B.Nonempty) (hu : U.Nonempty)
    {b σ L c : ℝ} (b0 : 0 < b) (hL : 1 ≤ L)
    (hβ : exp (-L) ≤ size A/b) (hσ : 103/100 ≤ σ) (h : σ ≤ energy (corr A b) P P)
    (sub : P ⊆ D) (guard : ∀ y ∈ D, ∀ d ∈ B, y-d ∈ W)
    (price : Paid (size D) (size P) c) (bw : size W ≤ 2*size D) (ub : size U ≤ 2*size B) :
    ∃ a, ∃ Y ⊆ translate B a, ∃ M ⊆ D,
      Paid (size U) (size Y) (c+300000*L) ∧
      Paid (size D) (size M) (c+300000*L) ∧ rows (corr A b) (998/1000*σ) Y M := by
  have bp := div_pos (size_pos.mpr ha) b0
  have cost := local_price (size_pos.mpr hu) (size_pos.mpr hd)
    (size_pos.mpr hp) (size_pos.mpr hb) (size_nonneg W) hβ price bw ub
  let f := fun y => avg P (fun j => corr A b (y-j))
  have hf : ∀ y ∈ P, f y ≤ 1/(size A/b) := by
    intro y _
    rw [one_div,inv_div]
    exact avg_upper hp (fun _ _ => corr_le ha b0.le _)
  obtain ⟨a,hp',e⟩ := choose_win hp hb (fun y hy => guard y (sub hy)) f
    (show 1 ≤ σ by linarith) bp (mul_pos (exp_pos _) (size_pos.mpr hu)).le h hf cost
  have pn : (win P B a).Nonempty :=
    size_pos.mp ((mul_pos (exp_pos _) (size_pos.mpr hu)).trans_le hp')
  have u1 : 1 ≤ 999/1000*σ := by linarith
  have hbig := mean_lower pn hp (F:=corr A b) (corr_nn A b0.le)
    (u:=999/1000*σ) (by linarith) e 100000
  obtain ⟨Y,ys,M,ms,py,pm,r⟩ := sift pn hp id ha b0 (show 0 < 999/1000*σ by linarith)
    (show (0:ℝ) ≤ 999/1000 by norm_num) fixed_sift hbig
  have z := hβ.trans (le_mul_of_one_le_right bp.le u1)
  have pa : Paid (size U) (size (win P B a)) (c+L+100) := Paid.neg_bound.mpr hp'
  have pc := pa.trans (init_cost (size_nonneg _) hL z py)
  have pd := price.trans (init_cost (size_nonneg _) hL z pm)
  exact ⟨a,Y,ys.trans (win_sub _ _ _),M,ms.trans sub,
    pc.relax (size_nonneg _) (by linarith),pd.relax (size_nonneg _) (by linarith),
    rows_mono (F:=corr A b) (Y:=Y) (M:=M) (u:=999/1000*(999/1000*σ)) r (by linarith)⟩

#print axioms init_rows
end ShiftRoth
