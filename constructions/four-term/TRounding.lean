import TCount
noncomputable section
namespace DropFour
open Num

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

lemma window_match (u j a b c : ℕ) (hc : 0 < c) :
    (u:ℝ)-min 80000 (60000+max 0 ((a:ℝ)-b)/c) ≤ j ↔
      u - min 80000 (60000+(a-b)/c) ≤ j := by
  have p : (0:ℝ) < c := by positivity
  have k : (u:ℝ)-min 80000 (60000+max 0 ((a:ℝ)-b)/c) ≤ j ↔
      (u:ℝ) ≤ j+80000 ∧ ((u:ℝ) ≤ j+60000 ∨
        (u:ℝ)*c+b ≤ (j+60000)*c+a) := by
    rw [sub_le_comm,le_min_iff]
    rw [← sub_le_iff_le_add',le_div_iff₀ p,le_max_iff]
    have f : ((u:ℝ)-j-60000)*c ≤ 0 ↔ (u:ℝ) ≤ j+60000 :=
      ⟨fun h => by nlinarith,fun h => mul_nonpos_of_nonpos_of_nonneg (by linarith) p.le⟩
    rw [f]
    constructor
    · rintro ⟨h,l|l⟩
      · exact ⟨by linarith,.inl l⟩
      · exact ⟨by linarith,.inr (by linarith)⟩
    · rintro ⟨h,l|l⟩
      · exact ⟨by linarith,.inl l⟩
      · exact ⟨by linarith,.inr (by linarith)⟩
  rw [k]
  have hn : u ≤ j+80000 ∧ (u ≤ j+60000 ∨ u*c+b ≤ (j+60000)*c+a) ↔
      u - min 80000 (60000+(a-b)/c) ≤ j := by
    conv_rhs =>
      rw [Nat.sub_le_iff_le_add,← Nat.sub_le_iff_le_add',le_min_iff,
        ← Nat.sub_le_iff_le_add' (a:=u-j) (b:=60000), Nat.le_div_iff_mul_le hc, Nat.sub_mul, Nat.sub_mul]
    rw [Nat.add_mul]
    by_cases e : u ≤ j+60000
    · have r := Nat.mul_le_mul_right c e
      rw [Nat.add_mul] at r
      omega
    · have r := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge e) hc
      rw [Nat.add_mul] at r
      omega
  exact_mod_cast hn

lemma main_match (q : ℕ) : mainLeft q = (loStart q:ℝ) := by
  refine ceil_match (le_max_left _ _) ?_
  intro j
  rw [max_le_iff,and_iff_right (Nat.cast_nonneg j),← cast_end]
  simpa only [loStart,Nat.cast_mul,Nat.cast_ofNat] using
    window_match (loEnd q) j (200*q) 13440000 156 (by decide)

lemma pad_le (a u : ℕ) : inset a u ≤ (pad a u:ℝ) := by
  have k : 4*u ≤ 6*pad a u + 240000+4*a := by unfold pad; omega
  have h : (4:ℝ)*u ≤ 6*pad a u + 240000+4*a := by exact_mod_cast k
  unfold inset
  refine max_le (Nat.cast_nonneg _) ?_
  have r : ⌈(4*((u:ℝ)-a)-240000)/6⌉ ≤ (pad a u:ℤ) :=
    Int.ceil_le.mpr (by push_cast; linarith)
  exact_mod_cast r
lemma reach_real (i : ℕ) : (⌈U ((i:ℝ)+1)⌉:ℝ) = reach i := by
  have h : 1000*(reach i) < 38976000+1137*(i+1)+1000 ∧ 38976000+1137*(i+1) ≤ 1000*reach i := by
    unfold reach
    omega
  have v : (1000:ℝ)*reach i < 38976000+1137*((i:ℝ)+1)+1000 ∧
      38976000+1137*((i:ℝ)+1) ≤ 1000*reach i := by exact_mod_cast h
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
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<5),
        le_div_iff₀ (by norm_num : (0:ℝ)<105),
        le_div_iff₀ (by norm_num : (0:ℝ)<93),
        Nat.le_div_iff_mul_le (by decide : 0<5),
        Nat.le_div_iff_mul_le (by decide : 0<105),
        Nat.le_div_iff_mul_le (by decide : 0<93)]
    norm_cast

lemma free_match (i : ℕ) : freeLeft (mid i) = (freeStart i:ℝ) := by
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

#print axioms main_match
#print axioms free_match
end DropFour
