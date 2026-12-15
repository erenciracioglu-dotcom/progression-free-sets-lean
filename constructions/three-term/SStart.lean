import SSlice
noncomputable section
namespace DropThree
open Finset Num
variable {d i j u a A q : ℕ} {η : ℝ} {T : Pack (Vec d)}

def ReadyL (T : Pack (Vec d)) :=
  ∀ A, GoodA A → ∀ i, i < 60000 → 0 < row (T.main (arg A)) i
def ReadyH (T : Pack (Vec d)) (i : ℕ) :=
  ∀ A, GoodA A → 0 < row (T.main (arg A)) i

lemma ready_high (hi : i < 240000) (p : ReadyH T i) (ha : GoodA A)
    (h : q-72000 ≤ i) : 0 < Count (d+1) (High T.main (arg A) (subQ q)) := by
  have m : row (T.main (arg A)) i ≤ row (High T.main (arg A) (subQ q)) i :=
    row_mono fun _ e => ⟨e,above_cut h⟩
  exact lt_of_lt_of_le (p A ha) (m.trans (row_le hi))

lemma ready_low (he : η ≤ 1/2) (p : ReadyL T) (f : 0 < Count d T.previous)
    (ha : GoodA A) (l : a ≤ 60000) (h : a < u) (_k : u ≤ 120000) :
    0 < Count (d+1) (Win η T.main T.previous (arg A) a u) := by
  refine lt_of_lt_of_le ?_ (row_le (i:=a) (by omega))
  rcases l.eq_or_lt with hl|hl
  · refine lt_of_lt_of_le f (count_mono ?_)
    intro z hz
    apply win_mid (i:=a) (j:=a) he (by omega) (fold_low (by omega)) le_rfl h
    rw [ite_eq_right (not_lt.mpr (mid_high hl.ge))]
    exact hz
  · refine lt_of_lt_of_le (p A ha a hl) (row_mono ?_)
    intro z hz
    apply win_mid (i:=a) (j:=a) he (by omega) (fold_low (by omega)) le_rfl h
    rw [ite_eq_left (mid_low hl)]
    exact hz

lemma ready_stepL (he : η ≤ 1/2) (p : ReadyL T) (f : 0 < Count d T.previous) :
    ReadyL (d:=d+1) (step η T) := by
  intro A ha i hi
  obtain ⟨a,b⟩ := low_range ha hi
  refine lt_of_lt_of_le (ready_low he p f (from_low b).1 ?_ ?_ ?_) (main_low_row he T ha hi)
  · unfold loStart loEnd; omega
  · unfold loStart loEnd; omega
  · exact min_le_left _ _

lemma ready_stepH (he : η ≤ 1/2) (hj : j < 240000) (p : ReadyH T j)
    (lo : 60000 ≤ i) (hi : i < 180000)
    (h : ∀ A, GoodA A → hCut A i - 72000 ≤ j) : ReadyH (d:=d+1) (step η T) i := by
  intro A ha
  exact lt_of_lt_of_le (ready_high hj p (from_high (high_range ha hi)).1 (h A ha))
    (main_high_row he T ha lo hi)

lemma ready_free (he : η ≤ 1/2) (hj : j < 240000) (p : ReadyH T j) :
    0 < Count (d+2) (step η T).aux := by
  have e := (from_highFree (show 60000 < 180000 by decide)).1
  have h := ready_high hj p e (show freeCut 60000 - 72000 ≤ j by
    rw [show freeCut 60000 - 72000 = 0 by decide]; omega)
  have b := lt_of_lt_of_le h (aux_high_row he T (le_refl 60000) (by decide))
  have k : row (d:=d+1) (Hi η T.main) 60000 ≤ row (d:=d+1) (step η T).aux 60000 :=
    row_mono (d:=d+1) fun _ g => Or.inl g
  exact lt_of_lt_of_le b (k.trans (row_le (by decide)))

lemma start_row (he : η ≤ 1/2) (hi : i < 120000) :
    0 < row (d:=0) (Start η) i := by
  have t : Start η (mid i,()) := ⟨mid_zero _,mid_half hi,mid_trim he _⟩
  change 0 < Count 0 (fun z => Start η (mid i,z))
  rw [Count,ite_eq_left t]
  decide

lemma second (he : η ≤ 1/2) :
    ReadyL (tower η 1) ∧ ReadyH (tower η 1) 144000 ∧
    0 < Count 1 (tower η 1).previous ∧ 0 < Count 2 (tower η 1).aux := by
  have p : ReadyL (d:=0) (initial η) := fun _ _ _ hi => start_row he (by omega)
  have q : ReadyH (d:=0) (initial η) 119999 := fun _ _ => start_row he (by decide)
  have f : 0 < Count 0 (initial η).previous := by
    change 0 < Count 0 (fun _ => True)
    simp [Count]
  refine ⟨ready_stepL he p f,ready_stepH he (by decide) q (by decide) (by decide) ?_,?_,
    ready_free he (by decide) q⟩
  · intro A ha
    unfold GoodA at ha
    unfold hCut shiftH
    omega
  · exact lt_of_lt_of_le (start_row he (show 0 < 120000 by decide)) (row_le (by decide))

#print axioms second
end DropThree

