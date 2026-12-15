import TGrid
import TSums
noncomputable section
namespace DropFour
open Num
variable {i j A q : ℕ}
def arg (A : ℕ) : ℝ := (A:ℝ)/1000
def subQ (q : ℕ) : ℝ := (q:ℝ)-72000
lemma mid_left (i : ℕ) : left (mid i) = i := by unfold left; rw [mid_floor]; simp
lemma mid_right (i : ℕ) : right (mid i) = (i:ℝ)+1 := by unfold right; rw [mid_left]
lemma mid_options (i : ℕ) : (i:ℝ) ≤ mid i ∧ mid i < (i:ℝ)+1 := by
  unfold mid
  constructor <;> linarith
lemma mid_trim {η : ℝ} (he : η ≤ 1/2) (i : ℕ) : Trim η (mid i) := by
  unfold Trim
  rw [mid_floor]
  push_cast
  unfold mid
  constructor <;> linarith
lemma mid_lt {j : ℕ} (h : i < j) : mid i < j := by
  exact (mid_options i).2.trans_le (by exact_mod_cast h : (i:ℝ)+1 ≤ j)
lemma mid_ge {j : ℕ} (h : j ≤ i) : (j:ℝ) ≤ mid i := by
  exact le_trans (by exact_mod_cast h : (j:ℝ) ≤ i) (mid_options i).1
lemma mid_zero (i : ℕ) : 0 ≤ mid i := (Nat.cast_nonneg i).trans (mid_options i).1
lemma mid_low (hi : i < 60000) : mid i < 60000 := by simpa using mid_lt hi
lemma mid_high (hi : 60000 ≤ i) : 60000 ≤ mid i := by simpa using mid_ge hi
lemma mid_top (hi : i < 180000) : mid i < 180000 := by simpa using mid_lt hi
lemma mid_half (hi : i < 120000) : mid i < 120000 := by simpa using mid_lt hi
lemma fold_low (hi : i < 120000) : fold (mid i) = mid i := by
  simp [fold,mid_half hi]
lemma fold_high (i : ℕ) : fold (mid (120000+i)) = mid i := by
  have h : 120000 ≤ mid (120000+i) := by
    simpa using mid_ge (show 120000 ≤ 120000+i by omega)
  rw [fold,ite_eq_right (not_lt.mpr h)]
  unfold mid
  push_cast
  ring

lemma low_range (ha : GoodA A) (hi : i < 60000) :
    19200 ≤ lCut A i ∧ lCut A i ≤ 144000 := by
  unfold GoodA at ha
  unfold lCut shiftL
  omega
lemma high_range (ha : GoodA A) (hi : i < 180000) :
    hCut A i ≤ 216000 := by
  unfold GoodA at ha
  unfold hCut shiftH
  omega
lemma low_real (A i : ℕ) : lowQ (arg A) (mid i) = (lCut A i:ℝ) := by
  have e : 7000*lCut A i ≤ 7*A+10000*i ∧ 7*A+10000*i < 7000*(lCut A i+1) := by
    unfold lCut shiftL
    omega
  have r : (7000:ℝ)*lCut A i ≤ 7*A+10000*i ∧ 7*(A:ℝ)+10000*i < 7000*(lCut A i+1) := by
    exact_mod_cast e
  unfold lowQ arg
  rw [mid_left]
  have a : ⌊(A:ℝ)/1000+10/7*i⌋ = (lCut A i:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [a]
  simp

lemma high_real (ha : GoodA A) (hi : 60000 ≤ i) :
    highQ (arg A) (mid i) = subQ (hCut A i) := by
  have e : 7000*(hCut A i)+695993000 < 7*A+10000*(i+1) ∧
      7*A+10000*(i+1) ≤ 7000*(hCut A i)+696000000 := by
    unfold GoodA at ha
    unfold hCut shiftH
    omega
  have r : (7000:ℝ)*hCut A i+695993000 < 7*A+10000*(i+1) ∧
      7*(A:ℝ)+10000*(i+1) ≤ 7000*hCut A i+696000000 := by
    exact_mod_cast e
  unfold highQ arg subQ
  rw [mid_right]
  have a : ⌈(A:ℝ)/1000+10/7*((i:ℝ)+1-120000)⌉ = (hCut A i:ℤ)-72000 := by
    apply Int.ceil_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [a]
  push_cast
  rfl

lemma from_low (h : q ≤ 144000) :
    GoodA (fromL q) ∧ child q = arg (fromL q) := by
  unfold GoodA fromL arg child
  refine ⟨by omega,?_⟩
  push_cast
  ring
lemma from_high (h : q ≤ 216000) :
    GoodA (fromH q) ∧ child (subQ q) = arg (fromH q) := by
  unfold GoodA fromH arg child subQ
  refine ⟨by omega,?_⟩
  push_cast
  ring
lemma from_lowFree (h : i < 60000) :
    GoodA (fromFL i) ∧ auxChild (left (mid i)) = arg (fromFL i) := by
  unfold GoodA fromFL arg auxChild
  refine ⟨by omega,?_⟩
  rw [mid_left]
  push_cast
  ring
lemma from_highFree (h : i < 180000) :
    GoodA (fromFH i) ∧ auxChild (right (mid i)-120000) = arg (fromFH i) := by
  unfold GoodA fromFH arg auxChild
  refine ⟨by omega,?_⟩
  rw [mid_right]
  push_cast
  ring


lemma cast_end (n : ℕ) :
    (loEnd n:ℝ) = min 120000 (n:ℝ) := by simp [loEnd]
lemma auxL_end (i : ℕ) : auxL (mid i) = (freeEnd i:ℝ) := by
  have b : 1000*freeEnd i ≤ 38976000+1137*i ∧ 38976000+1137*i < 1000*(freeEnd i+1) := by
    unfold freeEnd
    omega
  have t : (1000:ℝ)*freeEnd i ≤ 38976000+1137*i ∧ 38976000+1137*(i:ℝ) < 1000*(freeEnd i+1) := by
    exact_mod_cast b
  unfold auxL U
  rw [mid_left]
  have e : ⌊(38976:ℝ)+1137/1000*i⌋ = (freeEnd i:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [e]
  simp

lemma auxH_cut (hi : 60000 ≤ i) : auxH (mid i) = subQ (freeCut i) := by
  have b : 1000*freeCut i+64439000 < 38976000+1137*(i+1) ∧
      38976000+1137*(i+1) ≤ 1000*freeCut i+64440000 := by
    unfold freeCut
    omega
  have t : (1000:ℝ)*freeCut i+64439000 < 38976000+1137*(i+1) ∧
      38976000+1137*((i:ℝ)+1) ≤ 1000*freeCut i+64440000 := by
    exact_mod_cast b
  have e : ⌈U (right (mid i)-120000)⌉ = (freeCut i:ℤ)-72000 := by
    unfold U
    rw [mid_right]
    apply Int.ceil_eq_iff.mpr
    push_cast
    constructor <;> linarith
  unfold auxH subQ
  rw [e]
  push_cast
  rfl

lemma part_ineq {u w a v : ℕ} (hu : 4 ≤ u) (hv : 0 < v)
    (h : j+1 ≤ notchPart u w a v) :
    (a:ℝ)*w/(v+w) ≤ (u:ℝ)-4-((j:ℝ)+1) := by
  have p : 0 < v+w := by omega
  have z := (Nat.le_div_iff_mul_le p).mp h
  have p' : 0 < (j+1)*(v+w) := Nat.mul_pos (by omega) p
  have y : (j+1)*(v+w)+a*w ≤ (u-4)*(v+w) := by omega
  have r : ((j:ℝ)+1)*(v+w)+a*w ≤ ((u-4:ℕ):ℝ)*(v+w) := by exact_mod_cast y
  rw [Nat.cast_sub hu] at r
  push_cast at r
  have pp : (0:ℝ)<(v:ℝ)+w := by exact_mod_cast p
  rw [div_le_iff₀ pp]
  nlinarith

lemma notch_valid (_hi : i < 30000) (hj : j < copyEnd i) :
    mid j < (⌊notchMax (mid i)⌋:ℝ) := by
  have h : j+1 ≤ notchEnd i := by unfold copyEnd at hj; omega
  have hu : 4 ≤ freeEnd i := by unfold freeEnd; omega
  obtain ⟨a0,r⟩ := le_min_iff.mp h
  obtain ⟨a1,r⟩ := le_min_iff.mp r
  obtain ⟨a2,a3⟩ := le_min_iff.mp r
  have h0 := part_ineq hu (by decide : 0 < 30000) a0
  have h1 := part_ineq hu (by decide : 0 < 33000) a1
  have h2 := part_ineq hu (by decide : 0 < 43500) a2
  have h3 := part_ineq hu (by decide : 0 < 52800) a3
  push_cast at h0 h1 h2 h3
  have e : (max (109600*((i:ℝ)+1)/(30000+((i:ℝ)+1))) (max (118000*((i:ℝ)+1)/(33000+((i:ℝ)+1))) (max (141200*((i:ℝ)+1)/(43500+((i:ℝ)+1))) (160000*((i:ℝ)+1)/(52800+((i:ℝ)+1))))))
      ≤ (((freeEnd i:ℤ)-4-((j:ℤ)+1):ℤ):ℝ) := by
    push_cast
    exact max_le h0 (max_le h1 (max_le h2 h3))
  have g := Int.ceil_le.mpr e
  have r : ((j:ℤ)+1) ≤ ⌊notchMax (mid i)⌋ := by
    apply Int.le_floor.mpr
    unfold notchMax
    rw [auxL_end,mid_right]
    have gc := (Int.cast_le (R:=ℝ)).mpr g
    push_cast at gc ⊢
    linarith
  have s : (j:ℝ)+1 ≤ (⌊notchMax (mid i)⌋:ℝ) := by exact_mod_cast r
  exact (mid_options j).2.trans_le s


#print axioms notch_valid
end DropFour
