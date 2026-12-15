import TLayer
noncomputable section
namespace DropFour
variable {X : Type}

def mainLeft (q : ℝ) : ℝ :=
  ⌈max 0 (min 120000 q - min 80000 (60000 + max 0 (200*q-13440000)/156))⌉

lemma main_len (q : ℝ) : min 120000 q - mainLeft q ≤ 80000 := by
  have h : min 120000 q - min 80000 (60000 + max 0 (200*q-13440000)/156) ≤ mainLeft q :=
    le_trans (le_max_right _ _) (Int.le_ceil _)
  linarith [min_le_left (80000:ℝ) (60000 + max 0 (200*q-13440000)/156)]

def MRow (η : ℝ) (B : Family X) (F : X → Prop) (s w : ℝ) : Body X :=
  if w < 60000 then
    let q := lowQ s w
    let u := min 120000 q
    Win η B F (child q) (mainLeft q) u
  else High B (child (highQ s w)) (highQ s w)

def Main (η : ℝ) (B : Family X) (F : X → Prop) : Family (ℝ × X) :=
  fun s x => Level x.1 ∧ Trim η x.1 ∧ MRow η B F s x.1 x.2

lemma mrow_agree {η a b s : ℝ} {B : Family X} {F : X → Prop}
    (h : ⌊a⌋=⌊b⌋) : MRow η B F s a = MRow η B F s b := by
  unfold MRow highQ lowQ right left
  simp only [← floor_test,h]

theorem main_valid {A : Scope X} {B : Family X} (η : ℝ) (F : X → Prop)
    (V : Valid A B) : Valid A.more (Main η B F) := by
  refine ⟨fun _ _ _ hx => hx.1,?_⟩
  intro a b c ha hb hc hn x y z hx hy hz ht hw
  have xa := hx.1
  have ya := hy.1
  have za := hz.1
  unfold Level at xa ya za
  have px : ¬x.1 < 60000 := by linarith
  have py : y.1 < 60000 := by linarith
  have pz : ¬z.1 < 60000 := by linarith
  have hX := hx.2.2
  have hY := hy.2.2
  have hZ := hz.2.2
  simp only [MRow,ite_eq_right px,ite_eq_left py,ite_eq_right pz] at hX hY hZ
  obtain ⟨qx,qqx⟩ := qhigh ha (le_of_not_gt px) xa.2
  obtain ⟨qy,qqy⟩ := qlow hb ya.1 py
  obtain ⟨qz,qqz⟩ := qhigh hc (le_of_not_gt pz) za.2
  obtain ⟨cut,near⟩ := main_transfer hn hw
  have cut' : 2*min 120000 (lowQ b y.1) ≤ highQ a x.1+highQ c z.1 :=
    le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) cut
  exact obstruction V (child_ok qx qqx) (child_ok (by linarith) qqy)
    (child_ok qz qqz) near cut' hX hY hZ ht.2

lemma vacuous {A : Scope X} {S : X → Prop} (C : ℝ) (h : ¬∃ x, S x) :
    Good A S C :=
  ⟨fun _ => 0,fun x hx => False.elim (h ⟨x,hx⟩),fun x _ _ _ hx => False.elim (h ⟨x,hx⟩)⟩

lemma mrow_score {A : Scope X} {B : Family X} {F : X → Prop} {η s w C : ℝ}
    (he : 0 < η) (hs : State s) (hw : Level w) (g : Bounded A B F C) :
    Good A.more (MRow η B F s w) (StackCost A η C) := by
  unfold MRow
  split
  next a =>
    have hq := qlow hs hw.1 a
    have hy := child_ok (by linarith) hq.2
    apply win_good g hy he
    exact main_len _
  next a =>
    have hq := qhigh hs (le_of_not_gt a) hw.2
    exact (g.main _ (child_ok hq.1 hq.2)).mono (fun _ hu => hu.1) (stack_grows A he g.nonneg)

def BothCost (A : Scope X) (η C : ℝ) := StackCost A.more η (StackCost A η C)

theorem main_score {A : Scope X} {B : Family X} {F : X → Prop} {η s C : ℝ}
    (he : 0 < η) (hu : η ≤ 1) (hs : State s) (V : Valid A B) (g : Bounded A B F C) :
    Good A.more.more (Main η B F s) (BothCost A η C) := by
  refine plain_stack A.more _ (stack_nonneg A he g.nonneg) he hu
    (fun _ hx => ⟨hx.1,hx.2.1⟩) ?_ ?_
  · exact (main_valid η F V).exclude s s s hs hs hs (by unfold Near; linarith)
  · intro i
    by_cases h : ∃ x, Fiber (Main η B F s) id i x
    · obtain ⟨x,w,hw,hi⟩ := h
      apply (mrow_score he hs hw.1 g).mono _ le_rfl
      rintro u ⟨z,hz,hj⟩
      rw [← mrow_agree (show ⌊z⌋ = ⌊w⌋ from hj.trans hi.symm)]
      exact hz.2.2
    · exact vacuous _ h

#print axioms main_valid
#print axioms main_score
end DropFour
