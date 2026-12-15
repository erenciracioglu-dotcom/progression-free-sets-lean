import SCert
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
namespace DropThree.Num

theorem check_spec (p : ℕ → Bool) (n : ℕ) (h : check p n = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [check] at h
    split at h
    next he =>
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
      · exact he
      · exact ih h i hl
    contradiction

theorem acc_spec (f : ℕ → ℕ) (n : ℕ) : acc f n = ∑ i ∈ range n, f i := by
  have h (a : ℕ) : sumAux f n a = a + ∑ i ∈ range n, f i := by
    induction n generalizing a with
    | zero => simp [sumAux]
    | succ n ih => rw [sumAux,ih,sum_range_succ]; omega
  simpa [acc] using h 0

theorem diff_spec (p sh v : ℕ → ℕ) (a b : ℕ)
    (h : ∀ i, a ≤ i → i < b → p (sh (i+1)) = p (sh i)+v i) :
    diff p sh a b = ∑ i ∈ Ico a b, v i := by
  unfold diff
  split
  next e =>
    have aux (j : ℕ) (hj : a ≤ j) (hb : j ≤ b) :
        p (sh j) = p (sh a) + ∑ i ∈ Ico a j, v i := by
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        rw [h j hj hb,ih (by omega),sum_Ico_succ_top hj,add_assoc]
    rw [aux b e.le (by omega), Nat.add_sub_cancel_left]
  next e => simp [Ico_eq_empty_of_le (le_of_not_gt e)]

def GoodA (A : ℕ) := 96000000 ≤ A ∧ A ≤ 240000000
structure Correct (v : Profile) (S : Sums) : Prop where
  lo : ∀ A a b, GoodA A → b ≤ 60000 →
    S.lo A a b = ∑ i ∈ Ico a b, v.lo (lCut A i)
  hi : ∀ A a b, GoodA A → 60000 ≤ a → b ≤ 180000 →
    S.hi A a b = ∑ i ∈ Ico a b, v.hi (hCut A i)

structure TrialOK (v : Profile) (S : Sums) : Prop extends Correct v S where
  low_bound : ∀ q, 19200 ≤ q → q ≤ 144000 →
      v.lo q ≤ 30000000 ∧ 538150*v.lo q ≤ 4*mainL S v.f q
  high_bound : ∀ q, q ≤ 216000 →
      v.hi q ≤ 30000000 ∧ 538150*v.hi q ≤ 4*mainH S q
  free_bound : v.f ≤ 30000000 ∧ 0 < v.g ∧ v.g ≤ 30000000 ∧
    538150*v.f ≤ 4*240000*v.g ∧ 538150*240000*v.g ≤ 4*auxTotal S v.f

theorem correct {v : Profile} {p : Prefix} (h : okPre p v = true) :
    Correct v (fast p) := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro A a b ha hb
    apply diff_spec
    intro i _ hi
    unfold GoodA at ha
    have e := check_spec _ _ l (shiftL A i) (by unfold shiftL; omega)
    rw [show shiftL A (i+1) = shiftL A i+37 by unfold shiftL; omega]
    exact eq_of_beq e
  · intro A a b ha hx hb
    apply diff_spec
    intro i ai hi
    unfold GoodA at ha
    have e := check_spec _ _ r (shiftH A i) (by unfold shiftH; omega)
    rw [show shiftH A (i+1) = shiftH A i+37 by unfold shiftH; omega]
    exact eq_of_beq e

theorem valid {v : Profile} {p : Prefix} (h : certify p v = true) :
    TrialOK v (fast p) := by
  obtain ⟨hp,hv⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨lr,f⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp lr
  refine ⟨correct hp,?_,?_,of_decide_eq_true f⟩
  · intro q a b
    have g := check_spec _ _ l (q-19200) (by omega)
    dsimp only at g
    rw [show 19200+(q-19200) = q by omega] at g
    exact of_decide_eq_true g
  · intro q b
    exact of_decide_eq_true (check_spec _ _ r q (by omega))

#print axioms valid
end DropThree.Num

