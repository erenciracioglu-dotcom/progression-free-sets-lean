import TWindow
noncomputable section
namespace DropFour
def ws (t : ℝ) := 20000000000*(tag t:ℝ)+(fold t)^2
lemma ws_bound {t : ℝ} (a : 0 ≤ t) (b : t < 240000) : |ws t| ≤ 200000000000 := by
  obtain ⟨h,k⟩ := fold_bounds a b
  unfold ws tag
  split <;> push_cast <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg (fold t)]

lemma ws_score {η a b w x y z : ℝ} (he : 0 < η) (len : b-a ≤ 80000)
    (hw : Lift a b w) (hx : Lift a b x) (hy : Lift a b y) (hz : Lift a b z)
    (tw : Trim η w) (tx : Trim η x) (ty : Trim η y) (tz : Trim η z)
    (ax : 0 ≤ x ∧ x < 240000) (ay : 0 ≤ y ∧ y < 240000)
    (u : Tri w x y) (v : Tri x y z) :
    η^2 ≤ ws w+ws z-ws x-ws y ∨
      (⌊fold w⌋ = ⌊fold x⌋ ∧ ⌊fold y⌋ = ⌊fold x⌋ ∧ ⌊fold z⌋ = ⌊fold x⌋ ∧
       0 ≤ ws w+ws z-ws x-ws y ∧ dc x y ≤ ws w+ws z-ws x-ws y) := by
  rcases two_windows len hw hx hy hz u v with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · have e : ws w+ws z-ws x-ws y = 4*(fold y-fold x)^2 := by
      unfold ws
      rw [c,d,show fold w = 2*fold x-fold y by linarith,show fold z = 2*fold y-fold x by linarith]
      ring
    rw [e]
    rcases scaled_gap he a (fold_trim tw) (fold_trim tx) (fold_trim ty) with g|⟨i,j⟩
    · left; nlinarith
    rcases scaled_gap he b (fold_trim tx) (fold_trim ty) (fold_trim tz) with g|⟨_,k⟩
    · left; rw [show fold z-fold y = fold y-fold x by linarith] at g; nlinarith
    exact Or.inr ⟨i,j,k.trans j,by positivity,by nlinarith [dc3 x y]⟩
  · left
    obtain ⟨x1,x2⟩ := fold_bounds ax.1 ax.2
    obtain ⟨y1,y2⟩ := fold_bounds ay.1 ay.2
    have u1 : η ≤ 1 := by unfold Trim at tx; linarith
    unfold ws
    rw [a,b,c,d]
    push_cast
    nlinarith [sq_nonneg (fold w),sq_nonneg (fold z)]

#print axioms ws_score
end DropFour

