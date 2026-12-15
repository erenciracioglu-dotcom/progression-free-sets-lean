import TTower
noncomputable section
namespace DropFour
variable {X : Type} {η : ℝ} {R : X → X → Prop} {B : Family X} {F : X → Prop}
def Cell (η x y : ℝ) := ⌊x⌋ = ⌊y⌋ ∧ (Trim η x → Trim η y)
def Next (η : ℝ) (R : X → X → Prop) (x y : ℝ × X) := Cell η x.1 y.1 ∧ R x.2 y.2
def Stable (R : X → X → Prop) (S : X → Prop) := ∀ ⦃x y⦄, R x y → S x → S y
def Grid (a : ℝ) := ∃ z : ℤ, a = ↑z

lemma Grid.nat (n : ℕ) : Grid (n:ℝ) := ⟨n,by simp⟩
lemma Grid.int (n : ℤ) : Grid (n:ℝ) := ⟨n,rfl⟩
lemma Grid.sub {a b : ℝ} (h : Grid a) (k : Grid b) : Grid (a-b) := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := k
  exact ⟨m-n, by simp⟩
lemma Grid.max {a b : ℝ} (h : Grid a) (k : Grid b) : Grid (max a b) := by
  rcases le_total a b with he|he
  · rwa [max_eq_right he]
  · rwa [max_eq_left he]
lemma Grid.min {a b : ℝ} (h : Grid a) (k : Grid b) : Grid (min a b) := by
  rcases le_total a b with he|he
  · rwa [min_eq_left he]
  · rwa [min_eq_right he]
lemma Cell.le {x y a : ℝ} (h : Cell η x y) (g : Grid a) : a ≤ x ↔ a ≤ y := by
  obtain ⟨z,rfl⟩ := g
  rw [← Int.le_floor,← Int.le_floor,h.1]
lemma Cell.lt {x y a : ℝ} (h : Cell η x y) (g : Grid a) : x < a ↔ y < a := by
  rw [← not_le,← not_le,h.le g]
lemma Cell.folded {x y : ℝ} (h : Cell η x y) : Cell η (fold x) (fold y) := by
  have e := h.lt (show Grid 120000 from ⟨120000,by norm_num⟩)
  unfold fold
  rw [if_congr e rfl rfl]
  by_cases k : y < 120000
  · simpa only [ite_eq_left k] using h
  simp only [ite_eq_right k]
  have a (u : ℝ) : ⌊u-120000⌋ = ⌊u⌋ - (120000:ℤ) := by simp
  refine ⟨by rw [a,a,h.1], ?_⟩
  intro t
  have ht : Trim η x := by
    unfold Trim at *
    rw [a] at t
    push_cast at t
    constructor <;> linarith
  have hy := h.2 ht
  unfold Trim at *
  rw [a]
  push_cast
  constructor <;> linarith

lemma stable_high (hb : ∀ s, Stable (Next η R) (B s)) (s : ℝ) {q : ℝ} (g : Grid q) :
    Stable (Next η R) (High B s q) := by
  intro x y h p
  exact ⟨hb s h p.1,(h.1.le g).mp p.2⟩

lemma Grid.add {a b : ℝ} (x : Grid a) (y : Grid b) : Grid (a+b) := by
  obtain ⟨m,rfl⟩ := x
  obtain ⟨n,rfl⟩ := y
  exact ⟨m+n,by simp⟩
lemma stable_short {x y a b : ℝ} (ga : Grid a) (gb : Grid b)
    (h : Cell η x y) (p : Short a b x) : Short a b y := by
  have v : Grid (inset a b) := Grid.max ⟨0,by norm_num⟩ (Grid.int _)
  rcases p with k|⟨l,r⟩
  · exact Or.inl ((h.lt ⟨120000,by norm_num⟩).mp k)
  · exact Or.inr ⟨(h.folded.le (ga.add v)).mp l,(h.folded.lt (gb.sub v)).mp r⟩

lemma stable_win (hb : ∀ s, Stable (Next η R) (B s)) (hf : Stable R F)
    (s : ℝ) {a b : ℝ} (ga : Grid a) (gb : Grid b) :
    Stable (Next η R) (Win η B F s a b) := by
  intro x y h p
  obtain ⟨u,v,w,i,j,k,m⟩ := p
  have z := h.1.folded
  refine ⟨h.1.2 u,(h.1.le ⟨0,by norm_num⟩).mp v,(h.1.lt ⟨240000,by norm_num⟩).mp w,
    (z.le ga).mp i,(z.lt gb).mp j,?_,stable_short ga gb h.1 m⟩
  have e := z.lt (show Grid 60000 from ⟨60000,by norm_num⟩)
  by_cases l : fold x.1 < 60000
  · rw [ite_eq_left l] at k
    rw [ite_eq_left (e.mp l)]
    exact hb s (x:=(fold x.1,x.2)) ⟨z,h.2⟩ k
  · rw [ite_eq_right l] at k
    rw [ite_eq_right (mt e.mpr l)]
    exact hf h.2 k

lemma stable_main (hb : ∀ s, Stable (Next η R) (B s)) (hf : Stable R F)
    (s : ℝ) : Stable (Next η (Next η R)) (Main η B F s) := by
  intro x y h p
  refine ⟨⟨(h.1.le ⟨0,by norm_num⟩).mp p.1.1,
    (h.1.lt ⟨180000,by norm_num⟩).mp p.1.2⟩,h.1.2 p.2.1,?_⟩
  have k := p.2.2
  rw [mrow_agree h.1.1] at k
  suffices Stable (Next η R) (MRow η B F s y.1) from this h.2 k
  unfold MRow
  split
  · have g : Grid (min 120000 (lowQ s y.1)) :=
      Grid.min ⟨120000, by norm_num⟩ (Grid.int _)
    exact stable_win hb hf _ (Grid.int _) g
  · exact stable_high hb _ (Grid.int _)
lemma stable_aux (hb : ∀ s, Stable (Next η R) (B s)) (hf : Stable R F) :
    Stable (Next η (Next η R)) (Aux η B F) := by
  intro x y h p
  have t := h.1
  have e := t.folded
  have r : right (fold x.1) = right (fold y.1) := by unfold right left; rw [e.1]
  rcases p with k|k
  · left
    refine ⟨t.2 k.trim, ⟨(t.le ⟨60000, by norm_num⟩).mp k.area.1,
      (t.lt ⟨180000,by norm_num⟩).mp k.area.2⟩,?_⟩
    have q := k.row
    have u : HiRow B x.1 = HiRow B y.1 := by unfold HiRow auxH right left; rw [t.1]
    rw [u] at q
    exact stable_high hb _ (Grid.int _) h.2 q
  right
  refine ⟨t.2 k.trim,⟨(e.le ⟨0,by norm_num⟩).mp k.area.1,
    (e.lt ⟨60000,by norm_num⟩).mp k.area.2⟩,?_,?_⟩
  · have q := k.row
    have u : LoRow η B F (fold x.1) = LoRow η B F (fold y.1) := by
      unfold LoRow freeLeft auxL right left
      rw [e.1]
    rw [u] at q
    exact stable_win hb hf _
      (Grid.int _)
      (Grid.int _) h.2 q
  rcases k.side with ⟨a,b⟩|⟨a,b,c,d,g⟩
  · exact Or.inl ⟨(t.le ⟨0,by norm_num⟩).mp a,(t.lt ⟨60000,by norm_num⟩).mp b⟩
  have m : notchMax (fold x.1) = notchMax (fold y.1) := by
    unfold notchMax auxL right left
    rw [e.1]
  rw [m] at g
  rw [r] at c
  exact Or.inr ⟨(t.le ⟨120000,by norm_num⟩).mp a,(t.lt ⟨150000,by norm_num⟩).mp b,
    c,(h.2.1.lt ⟨60000,by norm_num⟩).mp d,(h.2.1.lt (Grid.int _)).mp g⟩

def Related (η : ℝ) : (d : ℕ) → Vec d → Vec d → Prop
  | 0 => fun _ _ => True
  | d+1 => Next η (Related η d)
lemma rel_self (η : ℝ) (d : ℕ) (x : Vec d) : Related η d x x := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨⟨rfl,id⟩,ih _⟩

def Flat (η : ℝ) (R : X → X → Prop) (P : Pack X) : Prop :=
  (∀ s, Stable (Next η R) (P.main s)) ∧ Stable R P.previous ∧ Stable (Next η R) P.aux
theorem tower_flat (η : ℝ) (d : ℕ) : Flat η (Related η d) (tower η d) := by
  induction d with
  | zero =>
    have h : Stable (Next η (Related η 0)) (Start η) := by
      intro x y t k
      exact ⟨(t.1.le ⟨0,by norm_num⟩).mp k.1,(t.1.lt ⟨120000,by norm_num⟩).mp k.2.1,
        t.1.2 k.2.2⟩
    exact ⟨fun _ => h,fun _ _ _ _ => trivial,h⟩
  | succ d ih =>
    obtain ⟨b,f,a⟩ := ih
    exact ⟨stable_main b f,a,stable_aux b f⟩

#print axioms tower_flat
end DropFour
