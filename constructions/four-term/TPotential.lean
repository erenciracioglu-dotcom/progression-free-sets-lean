import TBase
noncomputable section
namespace DropFour
variable {X : Type}
structure Scope (X : Type) where
  ap : X → X → X → Prop
  cost : X → X → ℝ
  cap : ℝ
  le : ∀ x y, cost x y ≤ cap
  pos : 0 ≤ cap

-- Both squares majorize the squared norm of the doubled step in turns.
def dc (y z : ℝ) : ℝ := min 1 (min ((z-y)^2) ((fold z-fold y)^2))
lemma dc1 (y z : ℝ) : dc y z ≤ 1 := min_le_left _ _
lemma dc2 (y z : ℝ) : dc y z ≤ (z-y)^2 :=
  le_trans (min_le_right _ _) (min_le_left _ _)
lemma dc3 (y z : ℝ) : dc y z ≤ (fold z-fold y)^2 :=
  le_trans (min_le_right _ _) (min_le_right _ _)

def Scope.more (A : Scope X) : Scope (ℝ × X) where
  ap x y z := Tri x.1 y.1 z.1 ∧ A.ap x.2 y.2 z.2
  cost y z := dc y.1 z.1 + A.cost y.2 z.2
  cap := 1+A.cap
  le x y := add_le_add (dc1 _ _) (A.le _ _)
  pos := by linarith [A.pos]

def empty : Scope Unit where
  ap _ _ _ := True
  cost _ _ := 0
  cap := 0
  le _ _ := le_rfl
  pos := le_rfl

def Good (A : Scope X) (S : X → Prop) (C : ℝ) : Prop :=
  ∃ f : X → ℝ, (∀ x, S x → |f x| ≤ C) ∧
    ∀ w x y z, S w → S x → S y → S z → A.ap w x y → A.ap x y z →
      A.cost x y ≤ f w+f z-f x-f y

lemma Good.mono {A : Scope X} {S T : X → Prop} {C D : ℝ}
    (h : Good A S C) (hs : ∀ x, T x → S x) (hc : C ≤ D) : Good A T D := by
  obtain ⟨f,hf,hg⟩ := h
  exact ⟨f,fun x hx => (hf x (hs x hx)).trans hc,
    fun w x y z hw hx hy hz => hg w x y z (hs w hw) (hs x hx) (hs y hy) (hs z hz)⟩

def amp (cap C e : ℝ) := 1+(cap+4*C)/e
def ampBound (cap B C e : ℝ) := amp cap C e * B + C
lemma amp_pos {cap C e : ℝ} (hp : 0 ≤ cap) (hc : 0 ≤ C) (he : 0 < e) :
    1 ≤ amp cap C e := by
  unfold amp
  exact le_add_of_nonneg_right (by positivity)

lemma ampBound_pos {cap B C e : ℝ} (hp : 0 ≤ cap) (hb : 0 ≤ B) (hc : 0 ≤ C) (he : 0 < e) :
    0 ≤ ampBound cap B C e := by
  unfold ampBound
  have := amp_pos hp hc he
  exact add_nonneg (mul_nonneg (by linarith) hb) hc

lemma combine (A : Scope X) (S : X → Prop) (p f : X → ℝ)
    {B C e : ℝ} (hC : 0 ≤ C) (he : 0 < e)
    (hb : ∀ x, S x → |p x| ≤ B) (hc : ∀ x, S x → |f x| ≤ C)
    (h : ∀ w x y z, S w → S x → S y → S z → A.ap w x y → A.ap x y z →
        e ≤ p w+p z-p x-p y ∨
        (0 ≤ p w+p z-p x-p y ∧ A.cost x y ≤ (p w+p z-p x-p y)+(f w+f z-f x-f y))) :
    Good A S (ampBound A.cap B C e) := by
  have h1 := amp_pos A.pos hC he
  have h0 : 0 ≤ amp A.cap C e := by linarith
  refine ⟨fun x => amp A.cap C e * p x + f x, ?_, ?_⟩
  · intro x hx
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg h0]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb x hx) h0) (hc x hx)
  · intro w x y z hw hx hy hz hr ht
    dsimp only
    rcases h w x y z hw hx hy hz hr ht with high|⟨small,ok⟩
    · have h2 : amp A.cap C e * e = e + (A.cap+4*C) := by
        unfold amp
        field_simp
      have hh := mul_le_mul_of_nonneg_left high h0
      have h3 := A.le x y
      have h4 := (abs_le.mp (hc x hx)).2
      have h7 := (abs_le.mp (hc w hw)).1
      have h5 := (abs_le.mp (hc y hy)).2
      have h6 := (abs_le.mp (hc z hz)).1
      linarith only [h2,hh,h3,h4,h5,h6,h7,he]
    · have h2 := mul_le_mul_of_nonneg_right h1 small
      linarith only [h2,ok]

def mainScore (w : ℝ) := w^2-1000000*w
lemma mainBound {u : ℝ} (a : Level u) : |mainScore u| ≤ 200000000000 := by
  unfold mainScore
  unfold Level at a
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg u]

lemma scaled_gap {x y z η : ℝ} (he : 0 < η) (h : x+z=2*y)
    (hx : Trim η x) (hy : Trim η y) (hz : Trim η z) :
    η^2 ≤ (z-y)^2 ∨ (⌊x⌋ = ⌊y⌋ ∧ ⌊z⌋ = ⌊y⌋) := by
  by_cases k : η^2 ≤ (z-y)^2
  · exact Or.inl k
  right
  constructor
  · rcases lt_trichotomy ⌊x⌋ ⌊y⌋ with h1|h1|h1
    · have := gap hx hy h1
      nlinarith
    · exact h1
    · have := gap hy hx h1
      nlinarith
  · rcases lt_trichotomy ⌊z⌋ ⌊y⌋ with h1|h1|h1
    · have := gap hz hy h1
      nlinarith
    · exact h1
    · have := gap hy hz h1
      nlinarith

lemma ordinary_score {x y z η : ℝ} (he : 0 < η) (h : x+z=2*y)
    (hx : Trim η x) (hy : Trim η y) (hz : Trim η z) :
    η^2 ≤ mainScore x+mainScore z-2*mainScore y ∨
      (⌊x⌋ = ⌊y⌋ ∧ ⌊z⌋ = ⌊y⌋ ∧
       0 ≤ mainScore x+mainScore z-2*mainScore y ∧
       dc y z ≤ mainScore x+mainScore z-2*mainScore y) := by
  have eq : mainScore x+mainScore z-2*mainScore y = 2*(z-y)^2 := by
    unfold mainScore
    rw [show x = 2*y-z by linarith]
    ring
  rw [eq]
  rcases scaled_gap he h hx hy hz with hv|⟨ha,hb⟩
  · left; nlinarith
  · exact .inr ⟨ha,hb,by positivity, by nlinarith [dc2 y z]⟩

lemma top_score {x y z η : ℝ} (he : 0 < η) (hf : η ≤ 1)
    (h : Tri x y z) (hn : x+z ≠ 2*y+240000)
    (a : Level x) (b : Level y) (c : Level z)
    (hx : Trim η x) (hy : Trim η y) (hz : Trim η z) :
    η^2 ≤ mainScore x+mainScore z-2*mainScore y ∨
      (⌊x⌋ = ⌊y⌋ ∧ ⌊z⌋ = ⌊y⌋ ∧
       0 ≤ mainScore x+mainScore z-2*mainScore y ∧
       dc y z ≤ mainScore x+mainScore z-2*mainScore y) := by
  unfold Level at a b c
  by_cases hp : x+z < 2*y+240000
  · by_cases hm : 2*y-240000 < x+z
    · exact ordinary_score he (eq_cong h hm hp) hx hy hz
    · left
      unfold mainScore
      nlinarith [sq_nonneg x,sq_nonneg z]
  · have hc : Cong (x+z) (2*y+240000) := by
      obtain ⟨k,hk⟩ := h
      exact ⟨k-1,by push_cast; linarith⟩
    exact False.elim (hn (eq_cong hc (by linarith) (by linarith)))

def Fiber (S : ℝ × X → Prop) (map : ℝ → ℝ) (i : ℤ) (x : X) : Prop :=
  ∃ w, S (w,x) ∧ ⌊map w⌋ = i
def StackCost (A : Scope X) (η C : ℝ) :=
  ampBound A.more.cap 200000000000 C (η^2)

lemma stack_nonneg (A : Scope X) {η C : ℝ} (he : 0 < η) (hc : 0 ≤ C) :
    0 ≤ StackCost A η C :=
  ampBound_pos A.more.pos (by norm_num) hc (by positivity)

lemma stack (A : Scope X) (S : ℝ × X → Prop) (g : ℝ → ℝ)
    {C η : ℝ} (hC : 0 ≤ C) (he : 0 < η)
    (b : ∀ x, S x → Level (g x.1))
    (h : ∀ x y z, S x → S y → S z → A.more.ap x y z →
      η^2 ≤ mainScore (g x.1)+mainScore (g z.1)-2*mainScore (g y.1) ∨
      (⌊g x.1⌋ = ⌊g y.1⌋ ∧ ⌊g z.1⌋ = ⌊g y.1⌋ ∧
       0 ≤ mainScore (g x.1)+mainScore (g z.1)-2*mainScore (g y.1) ∧
       dc y.1 z.1 ≤ mainScore (g x.1)+mainScore (g z.1)-2*mainScore (g y.1)))
    (hf : ∀ i, Good A (Fiber S g i) C) :
    Good A.more S (StackCost A η C) := by
  have hs (i : ℤ) := (hf i).choose_spec
  let r := fun i : ℤ => (hf i).choose
  refine combine A.more S (fun x => mainScore (g x.1))
    (fun x => r ⌊g x.1⌋ x.2) hC (by positivity : 0 < η^2) (fun x hx => mainBound (b x hx)) ?_ ?_
  · intro x hx
    exact (hs ⌊g x.1⌋).1 x.2 ⟨x.1,hx,rfl⟩
  · intro w x y z hw hx hy hz hr ht
    have a := h w x y hw hx hy hr
    have d := h x y z hx hy hz ht
    rcases a with a|⟨a1,a2,a3,a4⟩
    · left
      rcases d with high|⟨_,_,s,_⟩ <;> linarith [sq_nonneg η]
    rcases d with d|⟨d1,d2,d3,_⟩
    · left; linarith
    right
    refine ⟨by linarith,?_⟩
    have b2 := d2.trans a2
    rw [a1,a2,b2]
    have u := (hs ⌊g x.1⌋).2 w.2 x.2 y.2 z.2 ⟨w.1,hw,a1⟩ ⟨x.1,hx,rfl⟩
      ⟨y.1,hy,a2⟩ ⟨z.1,hz,b2⟩ hr.2 ht.2
    change dc x.1 y.1 + A.cost x.2 y.2 ≤ _
    have u' : A.cost x.2 y.2 ≤ r ⌊g x.1⌋ w.2+r ⌊g x.1⌋ z.2-r ⌊g x.1⌋ x.2-r ⌊g x.1⌋ y.2 := u
    linarith only [a4,d3,u']

lemma folded_stack (A : Scope X) (S : ℝ × X → Prop)
    {C η : ℝ} (hC : 0 ≤ C) (he : 0 < η)
    (b : ∀ x, S x → Level (fold x.1) ∧ Trim η x.1)
    (h : ∀ x y z, S x → S y → S z → A.more.ap x y z →
      fold x.1+fold z.1=2*fold y.1)
    (hf : ∀ i, Good A (Fiber S fold i) C) :
    Good A.more S (StackCost A η C) := by
  refine stack A S fold hC he (fun x hx => (b x hx).1) ?_ hf
  intro x y z hx hy hz ht
  have eq := h x y z hx hy hz ht
  have score : mainScore (fold x.1)+mainScore (fold z.1)-2*mainScore (fold y.1) =
      2*(fold z.1-fold y.1)^2 := by
    unfold mainScore
    rw [show fold x.1 = 2*fold y.1-fold z.1 by linarith]
    ring
  rw [score]
  rcases scaled_gap he eq (fold_trim (b x hx).2) (fold_trim (b y hy).2)
    (fold_trim (b z hz).2) with hs|⟨a1,a2⟩
  · left; linarith [sq_nonneg (fold z.1-fold y.1)]
  · right
    exact ⟨a1,a2,by positivity, by linarith [dc3 y.1 z.1,sq_nonneg (fold z.1-fold y.1)]⟩

lemma plain_stack (A : Scope X) (S : ℝ × X → Prop)
    {C η : ℝ} (hC : 0 ≤ C) (he : 0 < η) (hu : η ≤ 1)
    (b : ∀ x, S x → Level x.1 ∧ Trim η x.1)
    (h : ∀ x y z, S x → S y → S z → A.more.ap x y z →
      x.1+z.1 ≠ 2*y.1+240000)
    (hf : ∀ i, Good A (Fiber S id i) C) :
    Good A.more S (StackCost A η C) := by
  refine stack A S id hC he (fun x hx => (b x hx).1) ?_ hf
  intro x y z hx hy hz ht
  exact top_score he hu ht.1 (h x y z hx hy hz ht)
    (b x hx).1 (b y hy).1 (b z hz).1 (b x hx).2 (b y hy).2 (b z hz).2

end DropFour
