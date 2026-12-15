import SChart
noncomputable section
namespace DropThree
open Real Finset
set_option maxHeartbeats 1500000

def apex (w t : ℝ) := (40896+t-1163/1000*w)/2
def notchMax (w : ℝ) : ℝ :=
  auxL w - 4 - (⌈(max (101600*right w/(30000+right w)) (max (109200*right w/(33000+right w)) (max (115600*right w/(36000+right w)) (120000*right w/(38400+right w)))))⌉:ℝ)
structure Notch (_η w t : ℝ) : Prop where
  chart : Chart w t
  early : w < 30000
  first : t < 60000
  dot0 : 101600*w ≤ (U w-t-4)*(30000+w)
  dot1 : 109200*w ≤ (U w-t-4)*(33000+w)
  dot2 : 115600*w ≤ (U w-t-4)*(36000+w)
  dot3 : 120000*w ≤ (U w-t-4)*(38400+w)

lemma notch {η w t : ℝ} (he : 0 < η) (hc : Chart w t)
    (hw : Trim η w) (hr : right w ≤ 30000) (_ht : Trim η t)
    (hf : t < 60000) (hj : t < (⌊notchMax w⌋:ℝ)) : Notch η w t := by
  have hw' : w+η ≤ right w := by unfold right left; linarith [hw.2]
  have hx : w < 30000 := by linarith
  have hy := hc.nonneg
  have ha := hj.trans_le (Int.floor_le _)
  have hb : auxL w ≤ U w := by
    have u : auxL w ≤ U (left w) := Int.floor_le _
    unfold U at u ⊢
    linarith [(ends w).1]
  have hi : (max (101600*right w/(30000+right w)) (max (109200*right w/(33000+right w)) (max (115600*right w/(36000+right w)) (120000*right w/(38400+right w))))) ≤ U w-t-4 := by
    apply le_trans (Int.le_ceil _)
    unfold notchMax at ha
    linarith
  obtain ⟨a0,r⟩ := max_le_iff.mp hi
  obtain ⟨a1,r⟩ := max_le_iff.mp r
  obtain ⟨a2,a3⟩ := max_le_iff.mp r
  have h3 := hc.cap
  refine ⟨hc,hx,hf,?_,?_,?_,?_⟩
  · have p := (div_le_iff₀ (show 0 < 30000+right w by linarith)).mp a0
    nlinarith only [p,mul_nonneg (show 0 ≤ 101600-(U w-t-4) by linarith) (show 0 ≤ right w-w by linarith)]
  · have p := (div_le_iff₀ (show 0 < 33000+right w by linarith)).mp a1
    nlinarith only [p,mul_nonneg (show 0 ≤ 109200-(U w-t-4) by linarith) (show 0 ≤ right w-w by linarith)]
  · have p := (div_le_iff₀ (show 0 < 36000+right w by linarith)).mp a2
    nlinarith only [p,mul_nonneg (show 0 ≤ 115600-(U w-t-4) by linarith) (show 0 ≤ right w-w by linarith)]
  · have p := (div_le_iff₀ (show 0 < 38400+right w by linarith)).mp a3
    nlinarith only [p,mul_nonneg (show 0 ≤ 120000-(U w-t-4) by linarith) (show 0 ≤ right w-w by linarith)]

def Ramp (M _η : ℝ) : Prop := 0 < M ∧ 10000000000 ≤ Real.exp M
lemma ramp_exists {η : ℝ} (_he : 0 < η) : ∃ M, Ramp M η := by
  exact ⟨10000000000, by norm_num, by linarith [Real.add_one_le_exp 10000000000]⟩

lemma notch_term {η w t h : ℝ} (x : Notch η w t)
    (hb : h ≤ (U w-t)/2+1) : 1 ≤ hinge h w t := by
  apply le_trans _ (le_max_left _ _)
  have a := x.chart.nonneg
  have b := x.early
  unfold line slope
  rw [max_mul_of_nonneg _ _ a,max_mul_of_nonneg _ _ a,max_mul_of_nonneg _ _ a]
  rw [le_sub_comm,← le_sub_iff_add_le',max_le_iff,max_le_iff,max_le_iff]
  refine ⟨?_,?_,?_,?_⟩
  · have u := mul_le_mul_of_nonneg_right hb (show 0 ≤ 30000-w by linarith)
    nlinarith only [u,a,x.dot0]
  · have u := mul_le_mul_of_nonneg_right hb (show 0 ≤ 33000-w by linarith)
    nlinarith only [u,a,x.dot1]
  · have u := mul_le_mul_of_nonneg_right hb (show 0 ≤ 36000-w by linarith)
    nlinarith only [u,a,x.dot2]
  · have u := mul_le_mul_of_nonneg_right hb (show 0 ≤ 38400-w by linarith)
    nlinarith only [u,a,x.dot3]

lemma notch_lower {η w t M : ℝ} {j : ℕ} (x : Notch η w t) (hj : j ∈ tiers)
    (hb : (j:ℝ) ≤ (U w-t)/2+1) : Real.exp (M*j) ≤ P M w t := by
  let f (i : ℕ) := Real.exp (M*i)*hinge i w t
  have q : f j ≤ ∑ i ∈ tiers, f i :=
    single_le_sum (f:=f) (fun _ _ => mul_nonneg (exp_pos _).le (le_max_right _ _)) hj
  apply le_trans _ q
  exact le_mul_of_one_le_right (exp_pos _).le (notch_term x hb)

lemma chart_upper {r s M h : ℝ} (y : Chart r s) (hm : 0 < M)
    (d : U r-s ≤ h) (hi : ∀ i : ℕ, (i:ℝ) < h → (i:ℝ) ≤ h-1) :
    P M r s ≤ 30001*(Real.exp (M*(h-1))*80000) := by
  have a : P M r s ≤ ∑ _i ∈ tiers, Real.exp (M*(h-1))*80000 := by
    apply sum_le_sum
    intro i hx
    have b := line_start (range_real hx) y.nonneg
    by_cases c : (i:ℝ) < h
    · have u : hinge i r s ≤ 80000 := by
        unfold hinge
        exact max_le (by linarith [y.cap,Nat.cast_nonneg (α:=ℝ) i]) (by norm_num)
      exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi i c) hm.le)) u
        (le_max_right _ _) (exp_pos _).le
    · rw [hinge,max_eq_right (show U r-s-line i r ≤ 0 by linarith),mul_zero]
      positivity
  simpa [tier_card] using a

lemma notch_gap {η w t r s M : ℝ} (_he : 0 < η) (x : Notch η w t)
    (y : Chart r s) (hm : Ramp M η) (hv : apex w t ≤ s-1163/1000*r) :
    2*P M r s+1 ≤ P M w t := by
  let j : ℕ := ⌈(U w-t)/2⌉₊
  have d : (U w-t)/2 ≤ (j:ℝ) := Nat.le_ceil _
  have hx := x.chart.upper
  have e : (j:ℝ) < (U w-t)/2+1 := Nat.ceil_lt_add_one (by linarith)
  have hj : j ∈ tiers := by
    apply tier_iff.mpr
    exact_mod_cast (show (j:ℝ) < 30001 by linarith [x.chart.early x.early])
  apply le_trans _ (notch_lower x hj e.le)
  have a : U r-s ≤ (j:ℝ) := by
    unfold apex at hv
    unfold U at d ⊢
    linarith
  have hb : ∀ i : ℕ, (i:ℝ) < (j:ℝ) → (i:ℝ) ≤ (j:ℝ)-1 := by
    intro i hi
    have c : i+1 ≤ j := Nat.succ_le_of_lt (by exact_mod_cast hi)
    rw [le_sub_iff_add_le]
    exact_mod_cast c
  have hu := chart_upper y hm.1 a hb
  have j1 : (1:ℝ) ≤ (j:ℝ) := by
    have g : 0 < j := by exact_mod_cast (show 0 < (j:ℝ) by linarith)
    exact_mod_cast g
  have ep : 1 ≤ Real.exp (M*((j:ℝ)-1)) :=
    Real.one_le_exp (mul_nonneg hm.1.le (sub_nonneg.mpr j1))
  have hh := mul_le_mul_of_nonneg_left hm.2 (Real.exp_pos (M*((j:ℝ)-1))).le
  rw [← Real.exp_add,show M*((j:ℝ)-1)+M=M*j by ring] at hh
  linarith

lemma high_notch {u v w a b c : ℝ}
    (hi : 60000 ≤ w ∧ w < 180000) (hu : 120000 ≤ u ∧ u < 150000)
    (y : Chart (fold v) (fold b))
    (ha : 0 ≤ a ∧ a < 60000) (hc : Level c) (cut : U (w-120000) ≤ c)
    (hw : Tri u v w) (ht : Tri a b c) :
    apex (fold u) (fold a) ≤ fold b-1163/1000*fold v := by
  have hs : fold u = u-120000 := by unfold fold; split <;> linarith
  have hh : fold a = a := by unfold fold; split <;> linarith
  have h1 := tri_fold hw
  have hy := y.nonneg
  have hz := y.small
  have h2 : Cong (u+w) (2*fold v+240000) := by
    obtain ⟨k,hk⟩ := h1
    exact ⟨k-1,by push_cast; linarith⟩
  have eq := eq_cong h2 (by linarith) (by linarith)
  have hb := y.base
  have hb' := y.upper
  unfold U at hb' cut
  unfold Level at hc
  have eq2 := eq_cong (tri_fold ht) (by linarith) (by linarith)
  unfold apex
  linarith

#print axioms notch_gap
#print axioms high_notch
end DropThree
