import SSlice
noncomputable section
namespace DropThree
open Finset Num
variable {d x y A q a u i j : ℕ} {η : ℝ}
variable {v : Profile} {S : Sums} {T : Pack (Vec d)}

lemma aux_copy (he : η ≤ 1/2) (c : Correct v S) (l : Below v x y T)
    (hi : i < 30000) :
    x*copied S i ≤ y*row (d:=d+1) (Sp η T.main T.previous) (120000+i) := by
  have h := (from_lowFree (show i < 60000 by omega)).1
  have b : copyEnd i ≤ 60000 := by unfold copyEnd; omega
  change _ ≤ y*Count (d+1) (sideCount η T i)
  rw [row_total,copied,c.lo _ _ _ h b]
  refine seg_scale (f:=fun j => v.lo (lCut (fromFL i) j)) (g:=row (sideCount η T i))
    (Nat.zero_le _) (.inl (by omega)) ?_
  intro j k r
  exact le_trans (l.lo _ j h (by omega)) (Nat.mul_le_mul_left _ (aux_copy_row he T hi k r))

lemma count_sp (he : η ≤ 1/2) (c : Correct v S) (l : Below v x y T) :
    x*(acc (freeL S v.f) 60000+acc (copied S) 30000) ≤
      y*Count (d+1+1) (Sp η T.main T.previous) := by
  let g := row (d:=d+1) (Sp η T.main T.previous)
  rw [row_total (d:=d+1) (Sp η T.main T.previous),halves,acc_spec,acc_spec,← seg_interval,← seg_interval,
      mul_add,mul_add y]
  apply Nat.add_le_add
  · refine seg_scale (f:=freeL S v.f) (g:=g) le_rfl (.inl (by decide)) ?_
    intro i _ hi
    have a : freeStart i ≤ 60000 := by unfold freeStart reach width; split <;> omega
    have b : freeEnd i ≤ 120000 := by unfold freeEnd; omega
    exact le_trans (low_count he c l (from_lowFree hi).1 a b)
      (Nat.mul_le_mul_left _ (aux_low_row he T hi))
  · exact seg_scale (f:=copied S) (g:=fun i => g (120000+i))
      le_rfl (.inl (by decide)) fun _ _ h => aux_copy he c l h

lemma count_hi (he : η ≤ 1/2) (c : Correct v S) (l : Below v x y T) :
    x*acc (fun i => freeH S (60000+i)) 120000 ≤ y*Count (d+1+1) (Hi η T.main) := by
  let g := row (d:=d+1) (Hi η T.main)
  have e : acc (fun i => freeH S (60000+i)) 120000 = seg 60000 180000 (freeH S) := by
    rw [acc_spec,seg,sum_Ico_eq_sum_range]
  rw [row_total (d:=d+1) (Hi η T.main),e]
  refine seg_scale (f:=freeH S) (g:=g) (Nat.zero_le _) (.inl (by decide)) ?_
  intro i hi hu
  exact le_trans (high_count c l (from_highFree hu).1 (freeCut i))
    (Nat.mul_le_mul_left _ (aux_high_row he T hi hu))

lemma aux_count (he : η ≤ 1/2) (c : Correct v S) (l : Below v x y T) :
    x*auxTotal S v.f ≤ y*Count (d+1+1) (step η T).aux := by
  have h := Nat.add_le_add (count_hi he c l) (count_sp he c l)
  rw [← mul_add,← mul_add] at h
  unfold auxTotal
  rw [add_comm (acc (freeL S v.f) _),add_assoc]
  refine le_trans h (Nat.mul_le_mul_left _ ?_)
  exact count_two (d:=d+2) (fun _ g => Or.inl g) (fun _ g => Or.inr g)
    (fun _ g k => disjoint_aux g k)

#print axioms aux_count
end DropThree
