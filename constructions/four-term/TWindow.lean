import TPotential
noncomputable section
namespace DropFour

def tag (x : ℝ) : ℤ := if x < 120000 then 0 else 1
def inset (a b : ℝ) : ℝ := max 0 (⌈(4*(b-a)-240000)/6⌉:ℝ)
def Short (a b t : ℝ) : Prop :=
  t < 120000 ∨ (a+inset a b ≤ fold t ∧ fold t < b-inset a b)
def Place (A B : ℝ) (i : ℤ) (x : ℝ) : Prop :=
  (i = 0 ∧ -A ≤ x ∧ x < A) ∨ (i = 1 ∧ -B ≤ x ∧ x < B)
def Lift (a b t : ℝ) : Prop :=
  a ≤ fold t ∧ fold t < b ∧ Short a b t

lemma place {a b t : ℝ} (h : Lift a b t) :
    Place (b-a) (b-a-2*inset a b) (tag t) (2*fold t-(a+b)) := by
  unfold tag
  split
  · left; exact ⟨rfl,by linarith [h.1],by linarith [h.2.1]⟩
  next k =>
    have l := h.2.2.resolve_left k
    right
    exact ⟨rfl,by linarith,by linarith⟩

lemma centre {A B x : ℝ} {i : ℤ} (h : Place A B i x) (b : B ≤ A) (a : A ≤ 80000) :
    0 ≤ i ∧ i ≤ 1 ∧ -80000 ≤ x ∧ x < 80000 := by
  rcases h with ⟨e,u,v⟩|⟨e,u,v⟩ <;> exact ⟨by omega,by omega,by linarith,by linarith⟩

lemma wrap_end {A B w x y z : ℝ} {i j k l : ℤ}
    (ab : A+3*B ≤ 240000) (p : Place A B i w) (q : Place A B j x)
    (r : Place A B k y) (s : Place A B l z)
    (m : w+y-2*x = 240000) (n : x+z-2*y = -240000)
    (u : i+k=1) (v : j+l=1) : i=1 ∧ j=0 ∧ k=0 ∧ l=1 := by
  rcases p with ⟨h1,a,b⟩|⟨h1,a,b⟩ <;>
    rcases q with ⟨h2,c,d⟩|⟨h2,c,d⟩ <;>
    rcases r with ⟨h3,e,f⟩|⟨h3,e,f⟩ <;>
    rcases s with ⟨h4,g,h⟩|⟨h4,g,h⟩ <;> first | omega | exfalso; linarith

lemma signs {w x y z : ℝ} {m n : ℤ}
    (hw : -80000 ≤ w ∧ w < 80000) (hx : -80000 ≤ x ∧ x < 80000)
    (hy : -80000 ≤ y ∧ y < 80000) (hz : -80000 ≤ z ∧ z < 80000)
    (u : w+y-2*x = 240000*(m:ℝ)) (v : x+z-2*y = 240000*(n:ℝ)) :
    (m=0 ∧ n=0) ∨ (m=1 ∧ n= -1) ∨ (m= -1 ∧ n=1) := by
  have e : (-2:ℝ) < m ∧ (m:ℝ) < 2 := by constructor <;> linarith
  have f : (-2:ℝ) < n ∧ (n:ℝ) < 2 := by constructor <;> linarith
  have a : -2 < m ∧ m < 2 := by exact_mod_cast e
  have b : -2 < n ∧ n < 2 := by exact_mod_cast f
  have c : m=0 ∨ m=1 ∨ m= -1 := by omega
  have d : n=0 ∨ n=1 ∨ n= -1 := by omega
  rcases c with h|h|h <;> rcases d with k|k|k <;> first | omega |
    rw [h] at u; rw [k] at v; norm_num at u v; exfalso; linarith

lemma tag_eq (u : ℝ) : fold u = u-120000*(tag u:ℝ) := by
  unfold tag fold
  split <;> simp

lemma triple_int {a b x y z : ℝ} (h : Tri x y z) :
    ∃ m p : ℤ, (2*fold x-(a+b))+(2*fold z-(a+b))-2*(2*fold y-(a+b)) = 240000*(m:ℝ) ∧
      m = 2*p - tag x + 2*tag y - tag z := by
  obtain ⟨p,hp⟩ := h
  refine ⟨2*p-tag x+2*tag y-tag z,p,?_,rfl⟩
  push_cast
  linarith [tag_eq x,tag_eq y,tag_eq z]

theorem two_windows {a b w x y z : ℝ} (len : b-a ≤ 80000)
    (hw : Lift a b w) (hx : Lift a b x) (hy : Lift a b y) (hz : Lift a b z)
    (u : Tri w x y) (v : Tri x y z) :
    (fold w+fold y=2*fold x ∧ fold x+fold z=2*fold y ∧ tag w=tag y ∧ tag x=tag z) ∨
      (tag w=1 ∧ tag x=0 ∧ tag y=0 ∧ tag z=1) := by
  have A : b-a-2*inset a b ≤ b-a := by
    unfold inset
    linarith [le_max_left (0:ℝ) (⌈(4*(b-a)-240000)/6⌉:ℝ)]
  have B : b-a+3*(b-a-2*inset a b) ≤ 240000 := by
    have h := le_trans (Int.le_ceil ((4*(b-a)-240000)/6)) (le_max_right 0 _)
    unfold inset
    linarith
  have pw := centre (place hw) A len
  have px := centre (place hx) A len
  have py := centre (place hy) A len
  have pz := centre (place hz) A len
  obtain ⟨m,p,hm,hp⟩ := triple_int (a:=a) (b:=b) u
  obtain ⟨n,q,hn,hq⟩ := triple_int (a:=a) (b:=b) v
  rcases signs pw.2.2 px.2.2 py.2.2 pz.2.2 hm hn with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · rw [h] at hm
    rw [k] at hn
    norm_num at hm hn
    exact Or.inl ⟨by linarith,by linarith,by omega,by omega⟩
  · rw [h] at hm
    rw [k] at hn
    norm_num at hm hn
    right
    exact wrap_end B (place hw) (place hx) (place hy) (place hz)
      hm hn (by omega) (by omega)
  · rw [h] at hm
    rw [k] at hn
    norm_num at hm hn
    have h' := wrap_end B (place hz) (place hy) (place hx) (place hw)
      (by linarith) (by linarith) (by omega) (by omega)
    exact Or.inr ⟨h'.2.2.2,h'.2.2.1,h'.2.1,h'.1⟩

#print axioms two_windows
end DropFour

