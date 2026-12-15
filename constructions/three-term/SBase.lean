import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/- One physical unit is 1/240000 of a turn.
  A midpoint means equality modulo a full turn, including repeated points. -/
noncomputable section
namespace DropThree
def Cong (x y : ℝ) : Prop := ∃ k : ℤ, x = y + 240000 * (k : ℝ)
def Tri (x y z : ℝ) : Prop := Cong (x+z) (2*y)
def fold (t : ℝ) : ℝ := if t < 120000 then t else t - 120000
def State (s : ℝ) : Prop := 19200 ≤ s ∧ s ≤ 48000
def Near (a b c : ℝ) : Prop := -1 ≤ a+c-2*b ∧ a+c-2*b ≤ 1
def Trim (η x : ℝ) : Prop :=
  (⌊x⌋ : ℝ)+η ≤ x ∧ x ≤ (⌊x⌋ : ℝ)+1-η
def Level (t : ℝ) : Prop := 0 ≤ t ∧ t < 180000

lemma eq_cong {x y : ℝ} (h : Cong x y) (h1 : y-240000 < x) (h2 : x < y+240000) :
    x = y := by
  obtain ⟨k,hk⟩ := h
  have h3 : (-1:ℝ) < (k:ℝ) := by linarith
  have h4 : (k:ℝ) < 1 := by linarith
  have ht : (-1:ℤ) < k := by exact_mod_cast h3
  have hu : k < (1:ℤ) := by exact_mod_cast h4
  have he : k = 0 := by omega
  rw [he] at hk
  simpa using hk

lemma Tri.symm {x y z : ℝ} (h : Tri x y z) : Tri z y x := by
  unfold Tri
  rw [add_comm]
  exact h

lemma tri_fold {x y z : ℝ} (h : Tri x y z) : Tri x (fold y) z := by
  obtain ⟨k,hk⟩ := h
  unfold fold
  split
  · exact ⟨k,hk⟩
  · exact ⟨k+1,by push_cast; linarith⟩

lemma fold_bounds {x : ℝ} (a : 0 ≤ x) (b : x < 240000) :
    0 ≤ fold x ∧ fold x < 120000 := by
  unfold fold
  split <;> constructor <;> linarith

lemma fold_trim {x η : ℝ} (a : Trim η x) : Trim η (fold x) := by
  unfold fold
  split
  · exact a
  · have he : ⌊x-120000⌋ = ⌊x⌋ - (120000:ℤ) := by
      simp
    unfold Trim at *
    rw [he]
    push_cast
    constructor <;> linarith

lemma gap {η x y : ℝ} (a : Trim η x) (b : Trim η y) (h : ⌊x⌋ < ⌊y⌋) :
    x + 2*η ≤ y := by
  have he : (⌊x⌋ : ℝ)+1 ≤ (⌊y⌋ : ℝ) := by
    exact_mod_cast (show ⌊x⌋+1 ≤ ⌊y⌋ by omega)
  unfold Trim at *
  linarith

lemma split_gap {η x y : ℝ} (a : Trim η x) (b : Trim η y) (h : x < 60000) (k : 60000 ≤ y) :
    x + 2*η ≤ y := by
  apply gap a b
  have ht : ⌊x⌋ < (60000:ℤ) := Int.floor_lt.mpr (by simpa using h)
  have hu : (60000:ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by simpa using k)
  omega

lemma half_real {x y z : ℝ} (h : Tri x y z)
    (a : -120000 < fold x + fold z - 2*fold y)
    (b : fold x + fold z - 2*fold y < 120000) :
    fold x + fold z = 2*fold y := by
  have he (u : ℝ) : ∃ k : ℤ, 2*fold u = 2*u+240000*(k:ℝ) := by
    unfold fold
    split
    · exact ⟨0,by simp⟩
    · exact ⟨-1,by push_cast; ring⟩
  obtain ⟨k,hk⟩ := h
  obtain ⟨p,hp⟩ := he x
  obtain ⟨q,hq⟩ := he y
  obtain ⟨r,hr⟩ := he z
  have hc : Cong (2*(fold x+fold z)) (4*fold y) :=
    ⟨2*k+p+r-2*q,by push_cast; linarith⟩
  linarith [eq_cong hc (by linarith) (by linarith)]

lemma mid_of_short {x y z a b : ℝ} (h : Tri x y z)
    (hx : a ≤ fold x ∧ fold x < b) (hy : a ≤ fold y ∧ fold y < b)
    (hz : a ≤ fold z ∧ fold z < b) (hl : b-a ≤ 60000) :
    fold x + fold z = 2*fold y :=
  half_real h (by linarith) (by linarith)


end DropThree

