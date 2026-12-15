import SPotential
import SNotch
noncomputable section
namespace DropThree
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
  (if fold x.1 < 60000 then B s (fold x.1,x.2) else F x.2)

lemma obstruction {A : Scope X} {B : Family X} {F : X → Prop} {η : ℝ}
    {a b c p q r u : ℝ} {x y z : ℝ × X}
    (v : Valid A B) (ha : State a) (hb : State b) (hc : State c) (hn : Near a b c)
    (cut : 2*u ≤ p+r) (hx : High B a p x) (hy : Win η B F b q u y)
    (hz : High B c r z) (ht : A.more.ap x y z) : False := by
  obtain ⟨hh,hl⟩ := propagate ht.1 (fold_bounds hy.2.1 hy.2.2.1).1
    (v.level _ ha _ hx.1).2 (v.level _ hc _ hz.1).2
    hx.2 hz.2 hy.2.2.2.2.1 cut
  have hm := hy.2.2.2.2.2
  rw [ite_eq_left hl] at hm
  exact v.exclude a b c ha hb hc hn x (fold y.1,y.2) z hx.1 hm hz.1
    ⟨tri_fold ht.1,ht.2⟩ hh

lemma dc_nonneg (x y : ℝ) : 0 ≤ dc x y := by
  unfold dc
  exact le_min (by norm_num) (le_min (sq_nonneg _) (sq_nonneg _))

lemma floor_test {x : ℝ} : ⌊x⌋ < (60000:ℤ) ↔ x < 60000 := by
  rw [Int.floor_lt];norm_num

lemma win_good {A : Scope X} {B : Family X} {F : X → Prop} {η C s a b : ℝ}
    (h : Bounded A B F C) (hs : State s) (he : 0 < η) (hw : b-a ≤ 60000) :
    Good A.more (Win η B F s a b) (StackCost A η C) := by
  obtain ⟨g,hg,hG⟩ := h.main s hs
  obtain ⟨f,hf,hF⟩ := h.free
  let q : ℝ × X → ℝ := fun x =>
    if fold x.1 < 60000 then g (fold x.1,x.2) else f x.2
  refine combine A.more _ (fun x => mainScore (fold x.1)) q h.nonneg (by positivity : 0<η^2)
    (B:=200000000000) ?_ ?_ ?_
  · intro x hx
    have ht := fold_bounds hx.2.1 hx.2.2.1
    exact mainBound ⟨ht.1,by linarith⟩
  · intro x hx
    have hu := hx.2.2.2.2.2
    unfold q
    split
    next ha => rw [ite_eq_left ha] at hu; exact hg _ hu
    next ha => rw [ite_eq_right ha] at hu; exact hf _ hu
  · intro x y z hx hy hz ht
    have hpair (u : ℝ × X) (hu : Win η B F s a b u) :=
      And.intro hu.2.2.2.1 hu.2.2.2.2.1
    have eq := mid_of_short ht.1 (hpair x hx) (hpair y hy) (hpair z hz) hw
    have hv : mainScore (fold x.1)+mainScore (fold z.1)-2*mainScore (fold y.1) =
        2*(fold z.1-fold y.1)^2 := by
      unfold mainScore
      rw [show fold x.1=2*fold y.1-fold z.1 by linarith]
      ring
    rw [hv]
    rcases scaled_gap he eq (fold_trim hx.1) (fold_trim hy.1) (fold_trim hz.1) with hi|⟨ix,iz⟩
    · left; linarith [sq_nonneg (fold z.1-fold y.1)]
    right
    refine ⟨by positivity, add_le_add (show dc y.1 z.1 ≤ 2*(fold z.1-fold y.1)^2 by
      linarith [dc3 y.1 z.1,sq_nonneg (fold z.1-fold y.1)]) ?_⟩
    have ix' : fold x.1 < 60000 ↔ fold y.1 < 60000 := by rw [← floor_test,← floor_test,ix]
    have iz' : fold z.1 < 60000 ↔ fold y.1 < 60000 := by rw [← floor_test,← floor_test,iz]
    have bx := hx.2.2.2.2.2
    have byy := hy.2.2.2.2.2
    have bz := hz.2.2.2.2.2
    unfold q
    by_cases hlow : fold y.1 < 60000
    · simp only [ite_eq_left (ix'.mpr hlow),ite_eq_left hlow,ite_eq_left (iz'.mpr hlow)] at bx byy bz ⊢
      have hp := hG (fold x.1,x.2) (fold y.1,y.2) (fold z.1,z.2) bx byy bz
        ⟨⟨0,by push_cast; linarith⟩,ht.2⟩
      exact le_trans (le_add_of_nonneg_left (dc_nonneg _ _)) hp
    · have lx := mt ix'.mp hlow
      have lz := mt iz'.mp hlow
      simp only [ite_eq_right lx,ite_eq_right hlow,ite_eq_right lz] at bx byy bz ⊢
      exact hF _ _ _ bx byy bz ht.2

lemma stack_grows (A : Scope X) {η C : ℝ} (he : 0 < η) (hc : 0 ≤ C) :
    C ≤ StackCost A η C := by
  have hp := amp_pos A.more.pos hc (show 0 < η^2 by positivity)
  unfold StackCost ampBound
  linarith

#print axioms win_good
end DropThree

