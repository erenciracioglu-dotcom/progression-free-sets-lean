import SMain
noncomputable section
namespace DropThree
variable {X : Type}

def HiRow (B : Family X) (w : ℝ) : Body X :=
  High B (auxChild (right w-120000)) (auxH w)
def freeLeft (w : ℝ) : ℝ :=
  ⌈max 0 ((⌈U (right w)⌉:ℝ) -
    (if left w < 30000 then 60000 else skyline (left w)))⌉

lemma free_bounds (w : ℝ) :
    auxL w - freeLeft w ≤ 60000 ∧ U w-freeLeft w ≤ 80000 ∧
    (w < 30000 → U w-60000 ≤ freeLeft w) ∧
    (30000 ≤ w → U w-freeLeft w ≤ skyline w) := by
  let a := if left w < 30000 then 60000 else skyline (left w)
  have h : (⌈U (right w)⌉:ℝ) - a ≤ freeLeft w :=
    le_trans (le_max_right _ _) (Int.le_ceil _)
  have b : U w ≤ (⌈U (right w)⌉:ℝ) := by
    apply le_trans _ (Int.le_ceil _)
    unfold U
    linarith [(ends w).2.1]
  have c : auxL w ≤ U w := by
    apply le_trans (Int.floor_le _) _
    unfold U
    linarith [(ends w).1]
  have z : a ≤ 60000 := by
    unfold a
    split
    · norm_num
    · exact min_le_left _ _
  have r : U w-freeLeft w ≤ a := by linarith
  refine ⟨by linarith,by linarith,?_,?_⟩
  · intro k
    have p : left w < 30000 := lt_of_le_of_lt (ends w).1 k
    unfold a at r
    rw [ite_eq_left p] at r
    linarith
  · intro k
    have p : 30000 ≤ left w := by
      have t : (30000:ℤ) ≤ ⌊w⌋ := Int.le_floor.mpr (by simpa using k)
      unfold left
      exact_mod_cast t
    unfold a at r
    rw [ite_eq_right (not_lt.mpr p)] at r
    apply le_trans r
    have v := (ends w).1
    unfold skyline
    gcongr

def LoRow (η : ℝ) (B : Family X) (F : X → Prop) (w : ℝ) : Body X :=
  Win η B F (auxChild (left w)) (freeLeft w) (auxL w)

structure Hi (η : ℝ) (B : Family X) (x : Pair X) : Prop where
  trim : Trim η x.1
  area : 60000 ≤ x.1 ∧ x.1 < 180000
  row : HiRow B x.1 x.2

structure Sp (η : ℝ) (B : Family X) (F : X → Prop) (x : Pair X) : Prop where
  trim : Trim η x.1
  area : 0 ≤ fold x.1 ∧ fold x.1 < 60000
  row : LoRow η B F (fold x.1) x.2
  side : (0 ≤ x.1 ∧ x.1 < 60000) ∨
    (120000 ≤ x.1 ∧ x.1 < 150000 ∧ right (fold x.1) ≤ 30000 ∧
      x.2.1 < 60000 ∧ x.2.1 < (⌊notchMax (fold x.1)⌋:ℝ))

def Aux (η : ℝ) (B : Family X) (F : X → Prop) (x : Pair X) :=
  Hi η B x ∨ Sp η B F x

variable {A : Scope X} {B : Family X} {F : X → Prop} {η C : ℝ}
variable {x y z : Pair X}
lemma Hi.state (h : Hi η B x) : State (auxChild (right x.1-120000)) := by
  have h0 := h.area
  have h1 := ends x.1
  apply aux_ok <;> linarith
lemma Sp.state (h : Sp η B F x) : State (auxChild (left (fold x.1))) := by
  have h0 := h.area
  have h1 := ends (fold x.1)
  apply aux_ok <;> linarith

lemma Hi.cut (h : Hi η B x) : U (x.1-120000) ≤ x.2.1 := by
  apply le_trans _ h.row.2
  apply le_trans _ (Int.le_ceil _)
  unfold U
  linarith [(ends x.1).2.1]
lemma Sp.chart (h : Sp η B F x) : Chart (fold x.1) (fold x.2.1) := by
  have s := h.row
  have ht := fold_bounds s.2.1 s.2.2.1
  refine ⟨h.area.1,h.area.2,ht.1,?_,?_,?_,?_⟩
  · have hp : fold x.2.1 < U (left (fold x.1)) :=
      lt_of_lt_of_le s.2.2.2.2.1 (Int.floor_le _)
    unfold U at hp ⊢
    linarith [(ends (fold x.1)).1]
  · exact le_trans (sub_le_sub_left s.2.2.2.1 _) (free_bounds _).2.1
  · exact fun k => le_trans ((free_bounds _).2.2.1 k) s.2.2.2.1
  · exact fun k => le_trans (sub_le_sub_left s.2.2.2.1 _) ((free_bounds _).2.2.2 k)

lemma disjoint_aux (h : Hi η B x) (s : Sp η B F x) : False := by
  have h0 := h.area
  rcases s.side with ha|⟨ha,hb,_⟩
  · linarith
  · have hx : fold x.1 = x.1-120000 := by unfold fold; split <;> linarith
    have ht : fold x.2.1 = x.2.1 := by
      rcases s.side with h1|h1
      · linarith
      · unfold fold; split <;> linarith [h1.2.2.2.1]
    have hu := s.chart.upper
    rw [ht,hx] at hu
    exact (not_lt_of_ge h.cut) hu

lemma impossible (v : Valid A B) (hx : Hi η B x) (hy : Sp η B F y) (hz : Hi η B z)
    (ht : A.more.more.ap x y z) : False := by
  have px := hx.area
  have py := hy.area
  have pz := hz.area
  have hcon : Cong (x.1+z.1) (2*fold y.1+240000) := by
    obtain ⟨i,hi⟩ := tri_fold ht.1
    exact ⟨i-1,by push_cast; linarith⟩
  have eq := eq_cong hcon (by linarith) (by linarith)
  have h := aux_transfer eq
  exact obstruction v hx.state hy.state hz.state h.2 h.1 hx.row hy.row hz.row ht.2

lemma hi_score (he : 0 < η) (hu : η ≤ 1) (g : Bounded A B F C) :
    Good A.more.more (Hi η B) (BothCost A η C) := by
  refine plain_stack A.more _ (stack_nonneg A he g.nonneg) he hu ?_ ?_ ?_
  · intro a ha
    exact ⟨⟨by linarith [ha.area],ha.area.2⟩,ha.trim⟩
  · intro a b c ha hb hc _
    linarith [ha.area,hb.area,hc.area]
  · intro i
    by_cases h : ∃ u, Fiber (Hi η B) id i u
    · obtain ⟨u,w,hw,hi⟩ := h
      apply (g.main _ hw.state).mono _ (stack_grows A he g.nonneg)
      rintro t ⟨r,hr,hj⟩
      have eq : right w = right r := by
        unfold right left
        rw [show ⌊w⌋ = ⌊r⌋ from hi.trans hj.symm]
      change B (auxChild (right w-120000)) t
      rw [eq]
      exact hr.row.1
    · exact vacuous _ h

lemma sp_score (he : 0 < η) (g : Bounded A B F C) :
    Good A.more.more (Sp η B F) (BothCost A η C) := by
  refine folded_stack A.more _ (stack_nonneg A he g.nonneg) he ?_ ?_ ?_
  · intro a ha
    exact ⟨⟨ha.area.1,by linarith [ha.area]⟩,ha.trim⟩
  · intro a b c ha hb hc ht
    exact mid_of_short ht.1 ha.area hb.area hc.area (by norm_num)
  · intro i
    by_cases h : ∃ u, Fiber (Sp η B F) fold i u
    · obtain ⟨u,w,hw,hi⟩ := h
      have score : Good A.more (LoRow η B F (fold w)) (StackCost A η C) := by
        apply win_good g hw.state he
        exact (free_bounds _).1
      apply score.mono _ le_rfl
      rintro t ⟨r,hr,hj⟩
      have eq : LoRow η B F (fold w) = LoRow η B F (fold r) := by
        unfold LoRow freeLeft auxL right left
        rw [hi,hj]
      rw [eq]
      exact hr.row
    · exact vacuous _ h

#print axioms impossible
#print axioms hi_score
#print axioms sp_score
end DropThree
