import SGrid
import SSums
noncomputable section
namespace DropThree
open Num
variable {i j A q : ℕ}
def arg (A : ℕ) : ℝ := (A:ℝ)/5000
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
  have e : 5000*lCut A i ≤ A+7400*i ∧ A+7400*i < 5000*(lCut A i+1) := by
    unfold lCut shiftL
    omega
  have r : (5000:ℝ)*lCut A i ≤ A+7400*i ∧ (A:ℝ)+7400*i < 5000*(lCut A i+1) := by
    exact_mod_cast e
  unfold lowQ arg
  rw [mid_left]
  have a : ⌊(A:ℝ)/5000+37/25*i⌋ = (lCut A i:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [a]
  simp

lemma high_real (ha : GoodA A) (hi : 60000 ≤ i) :
    highQ (arg A) (mid i) = subQ (hCut A i) := by
  have e : 5000*(hCut A i)+527995000 < A+7400*(i+1) ∧
      A+7400*(i+1) ≤ 5000*(hCut A i)+528000000 := by
    unfold GoodA at ha
    unfold hCut shiftH
    omega
  have r : (5000:ℝ)*hCut A i+527995000 < A+7400*(i+1) ∧
      (A:ℝ)+7400*(i+1) ≤ 5000*hCut A i+528000000 := by
    exact_mod_cast e
  unfold highQ arg subQ
  rw [mid_right]
  have a : ⌈(A:ℝ)/5000+37/25*((i:ℝ)+1-120000)⌉ = (hCut A i:ℤ)-72000 := by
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
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring
lemma from_high (h : q ≤ 216000) :
    GoodA (fromH q) ∧ child (subQ q) = arg (fromH q) := by
  unfold GoodA fromH arg child subQ
  refine ⟨by omega,?_⟩
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring
lemma from_lowFree (h : i < 60000) :
    GoodA (fromFL i) ∧ auxChild (left (mid i)) = arg (fromFL i) := by
  unfold GoodA fromFL arg auxChild
  refine ⟨by omega,?_⟩
  rw [Nat.cast_sub (by omega),mid_left]
  push_cast
  ring
lemma from_highFree (h : i < 180000) :
    GoodA (fromFH i) ∧ auxChild (right (mid i)-120000) = arg (fromFH i) := by
  unfold GoodA fromFH arg auxChild
  refine ⟨by omega,?_⟩
  rw [Nat.cast_sub (by omega),mid_right]
  push_cast
  ring


lemma cast_start (n : ℕ) :
    ((n-60000 : ℕ):ℝ) = max 0 ((n:ℝ)-60000) := by
  by_cases h : n < 60000
  · have t : (n:ℝ) < 60000 := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero,max_eq_left (by linarith)]
  · have t : (60000:ℝ) ≤ n := by exact_mod_cast le_of_not_gt h
    rw [Nat.cast_sub (by omega),max_eq_right (by linarith)]
    norm_num
lemma cast_end (n : ℕ) :
    (loEnd n:ℝ) = min 120000 (n:ℝ) := by simp [loEnd]
lemma auxL_end (i : ℕ) : auxL (mid i) = (freeEnd i:ℝ) := by
  have b : 1000*freeEnd i ≤ 40896000+1163*i ∧ 40896000+1163*i < 1000*(freeEnd i+1) := by
    unfold freeEnd
    omega
  have t : (1000:ℝ)*freeEnd i ≤ 40896000+1163*i ∧ 40896000+1163*(i:ℝ) < 1000*(freeEnd i+1) := by
    exact_mod_cast b
  unfold auxL U
  rw [mid_left]
  have e : ⌊(40896:ℝ)+1163/1000*i⌋ = (freeEnd i:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [e]
  simp

lemma auxH_cut (hi : 60000 ≤ i) : auxH (mid i) = subQ (freeCut i) := by
  have b : 1000*freeCut i+67559000 < 40896000+1163*(i+1) ∧
      40896000+1163*(i+1) ≤ 1000*freeCut i+67560000 := by
    unfold freeCut
    omega
  have t : (1000:ℝ)*freeCut i+67559000 < 40896000+1163*(i+1) ∧
      40896000+1163*((i:ℝ)+1) ≤ 1000*freeCut i+67560000 := by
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
  have h2 := part_ineq hu (by decide : 0 < 36000) a2
  have h3 := part_ineq hu (by decide : 0 < 38400) a3
  push_cast at h0 h1 h2 h3
  have e : (max (101600*((i:ℝ)+1)/(30000+((i:ℝ)+1))) (max (109200*((i:ℝ)+1)/(33000+((i:ℝ)+1))) (max (115600*((i:ℝ)+1)/(36000+((i:ℝ)+1))) (120000*((i:ℝ)+1)/(38400+((i:ℝ)+1))))))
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

lemma ceil_match {k : ℕ} {x : ℝ} (h : 0 ≤ x) (p : ∀ j : ℕ, x ≤ j ↔ k ≤ j) :
    (⌈x⌉:ℝ) = k := by
  have h0 : 0 ≤ ⌈x⌉ := Int.ceil_nonneg h
  have u := Int.ceil_le.mpr (show x ≤ ((k:ℤ):ℝ) by simpa using (p k).mpr le_rfl)
  have v : k ≤ ⌈x⌉.toNat := by
    apply (p _).mp
    have a : (⌈x⌉.toNat:ℝ) = (⌈x⌉:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    rw [a]
    exact Int.le_ceil _
  have w : ⌈x⌉ = (k:ℤ) := by omega
  rw [w]
  simp

lemma reach_real (i : ℕ) : (⌈U ((i:ℝ)+1)⌉:ℝ) = reach i := by
  have h : 1000*(reach i) < 40896000+1163*(i+1)+1000 ∧ 40896000+1163*(i+1) ≤ 1000*reach i := by
    unfold reach
    omega
  have v : (1000:ℝ)*reach i < 40896000+1163*((i:ℝ)+1)+1000 ∧
      40896000+1163*((i:ℝ)+1) ≤ 1000*reach i := by exact_mod_cast h
  have z : ⌈U ((i:ℝ)+1)⌉ = (reach i:ℤ) := by
    apply Int.ceil_eq_iff.mpr
    unfold U
    push_cast
    constructor <;> linarith
  rw [z]
  simp

lemma width_match (i j : ℕ) : (j:ℝ) ≤
    (if (i:ℝ) < 30000 then 60000 else skyline i) ↔ j ≤ width i := by
  unfold width
  by_cases h : i < 30000
  · rw [ite_eq_left h,ite_eq_left (show (i:ℝ)<30000 by exact_mod_cast h)]
    norm_cast
  · rw [ite_eq_right h,ite_eq_right (show ¬ (i:ℝ)<30000 by exact_mod_cast h)]
    unfold skyline
    simp only [le_min_iff]
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<15),
        le_div_iff₀ (by norm_num : (0:ℝ)<15),
        le_div_iff₀ (by norm_num : (0:ℝ)<12),
        Nat.le_div_iff_mul_le (by decide : 0<15),
        Nat.le_div_iff_mul_le (by decide : 0<15),
        Nat.le_div_iff_mul_le (by decide : 0<12)]
    norm_cast

lemma auxL_start (i : ℕ) : freeLeft (mid i) = (freeStart i:ℝ) := by
  unfold freeLeft
  rw [mid_left,mid_right,reach_real]
  refine ceil_match (le_max_left _ _) ?_
  intro j
  rw [max_le_iff,and_iff_right (Nat.cast_nonneg j),sub_le_comm]
  unfold freeStart
  by_cases h : j ≤ reach i
  · rw [← Nat.cast_sub h,width_match]
    omega
  · have z := (width_match i 0).mpr (Nat.zero_le _)
    have g : (reach i:ℝ) ≤ (j:ℝ) := by exact_mod_cast le_of_not_ge h
    constructor
    · intro _
      omega
    · intro _
      push_cast at z
      linarith


#print axioms notch_valid
end DropThree
