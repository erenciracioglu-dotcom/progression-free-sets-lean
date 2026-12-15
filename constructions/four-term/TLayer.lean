import TWinScore
import TNotch
noncomputable section
namespace DropFour
variable {X : Type}
abbrev Family (X : Type) := ℝ → (ℝ × X) → Prop
abbrev Body (X : Type) := (ℝ × X) → Prop
abbrev Pair (X : Type) := ℝ × ℝ × X
structure Valid (A : Scope X) (B : Family X) : Prop where
  level : ∀ s, State s → ∀ x, B s x → Level x.1
  exclude : ∀ a b c, State a → State b → State c → Near a b c →
      ∀ x y z, B a x → B b y → B c z → A.more.ap x y z →
      x.1+z.1 ≠ 2*y.1+240000
structure Bounded (A : Scope X) (B : Family X) (F : X → Prop) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  main : ∀ s, State s → Good A.more (B s) C
  free : Good A F C

def High (B : Family X) (s q : ℝ) (x : ℝ × X) := B s x ∧ q ≤ x.1
def Win (η : ℝ) (B : Family X) (F : X → Prop) (s a b : ℝ) (x : ℝ × X) :=
  Trim η x.1 ∧ 0 ≤ x.1 ∧ x.1 < 240000 ∧
  a ≤ fold x.1 ∧ fold x.1 < b ∧
  (if fold x.1 < 60000 then B s (fold x.1,x.2) else F x.2) ∧ Short a b x.1

lemma obstruction {A : Scope X} {B : Family X} {F : X → Prop} {η : ℝ}
    {a b c p q r u : ℝ} {x y z : ℝ × X}
    (v : Valid A B) (ha : State a) (hb : State b) (hc : State c) (hn : Near a b c)
    (cut : 2*u ≤ p+r) (hx : High B a p x) (hy : Win η B F b q u y)
    (hz : High B c r z) (ht : A.more.ap x y z) : False := by
  obtain ⟨hh,hl⟩ := propagate ht.1 (fold_bounds hy.2.1 hy.2.2.1).1
    (v.level _ ha _ hx.1).2 (v.level _ hc _ hz.1).2
    hx.2 hz.2 hy.2.2.2.2.1 cut
  have hm := hy.2.2.2.2.2.1
  rw [ite_eq_left hl] at hm
  exact v.exclude a b c ha hb hc hn x (fold y.1,y.2) z hx.1 hm hz.1
    ⟨tri_fold ht.1,ht.2⟩ hh

lemma dc_nonneg (x y : ℝ) : 0 ≤ dc x y := by
  unfold dc
  exact le_min (by norm_num) (le_min (sq_nonneg _) (sq_nonneg _))

lemma floor_test {x : ℝ} : ⌊x⌋ < (60000:ℤ) ↔ x < 60000 := by
  rw [Int.floor_lt];norm_num

lemma win_good {A : Scope X} {B : Family X} {F : X → Prop} {η C s a b : ℝ}
    (h : Bounded A B F C) (hs : State s) (he : 0 < η) (hw : b-a ≤ 80000) :
    Good A.more (Win η B F s a b) (StackCost A η C) := by
  obtain ⟨g,hg,hG⟩ := h.main s hs
  obtain ⟨f,hf,hF⟩ := h.free
  let q : ℝ × X → ℝ := fun x =>
    if fold x.1 < 60000 then g (fold x.1,x.2) else f x.2
  refine combine A.more _ (fun x => ws x.1) q h.nonneg (by positivity : 0<η^2)
    (B:=200000000000) ?_ ?_ ?_
  · intro x hx
    exact ws_bound hx.2.1 hx.2.2.1
  · intro x hx
    have hu := hx.2.2.2.2.2.1
    unfold q
    split
    next ha => rw [ite_eq_left ha] at hu; exact hg _ hu
    next ha => rw [ite_eq_right ha] at hu; exact hf _ hu
  · intro w x y z hw' hx hy hz hr ht
    have sub (x : ℝ × X) (hx : Win η B F s a b x) : Lift a b x.1 :=
      ⟨hx.2.2.2.1,hx.2.2.2.2.1,hx.2.2.2.2.2.2⟩
    rcases ws_score he hw (sub w hw') (sub x hx) (sub y hy) (sub z hz)
      hw'.1 hx.1 hy.1 hz.1 ⟨hx.2.1,hx.2.2.1⟩ ⟨hy.2.1,hy.2.2.1⟩ hr.1 ht.1
      with gap|⟨iw,iy,iz,hp,hb⟩
    · exact Or.inl gap
    refine Or.inr ⟨hp,add_le_add hb ?_⟩
    have aw : fold w.1 < 60000 ↔ fold x.1 < 60000 := by rw [← floor_test,← floor_test,iw]
    have ay : fold y.1 < 60000 ↔ fold x.1 < 60000 := by rw [← floor_test,← floor_test,iy]
    have az : fold z.1 < 60000 ↔ fold x.1 < 60000 := by rw [← floor_test,← floor_test,iz]
    have bw := hw'.2.2.2.2.2.1
    have bx := hx.2.2.2.2.2.1
    have byy := hy.2.2.2.2.2.1
    have bz := hz.2.2.2.2.2.1
    unfold q
    by_cases hl : fold x.1 < 60000
    · simp only [ite_eq_left (aw.mpr hl),ite_eq_left hl,ite_eq_left (ay.mpr hl),
        ite_eq_left (az.mpr hl)] at bw bx byy bz ⊢
      have t1 : fold w.1+fold y.1 = 2*fold x.1 :=
        mid_of_short hr.1 ⟨(fold_bounds hw'.2.1 hw'.2.2.1).1,aw.mpr hl⟩
          ⟨(fold_bounds hx.2.1 hx.2.2.1).1,hl⟩ ⟨(fold_bounds hy.2.1 hy.2.2.1).1,ay.mpr hl⟩
          (by norm_num)
      have t2 : fold x.1+fold z.1 = 2*fold y.1 :=
        mid_of_short ht.1 ⟨(fold_bounds hx.2.1 hx.2.2.1).1,hl⟩
          ⟨(fold_bounds hy.2.1 hy.2.2.1).1,ay.mpr hl⟩ ⟨(fold_bounds hz.2.1 hz.2.2.1).1,az.mpr hl⟩
          (by norm_num)
      have hh := hG (fold w.1,w.2) (fold x.1,x.2) (fold y.1,y.2) (fold z.1,z.2)
        bw bx byy bz ⟨⟨0,by push_cast; linarith⟩,hr.2⟩ ⟨⟨0,by push_cast; linarith⟩,ht.2⟩
      exact le_trans (le_add_of_nonneg_left (dc_nonneg _ _)) hh
    · simp only [ite_eq_right (mt aw.mp hl),ite_eq_right hl,ite_eq_right (mt ay.mp hl),
        ite_eq_right (mt az.mp hl)] at bw bx byy bz ⊢
      exact hF _ _ _ _ bw bx byy bz hr.2 ht.2

lemma stack_grows (A : Scope X) {η C : ℝ} (he : 0 < η) (hc : 0 ≤ C) :
    C ≤ StackCost A η C := by
  have hp := amp_pos A.more.pos hc (show 0 < η^2 by positivity)
  unfold StackCost ampBound
  linarith

#print axioms win_good
end DropFour
