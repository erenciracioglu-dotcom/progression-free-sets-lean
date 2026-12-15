import SRows
noncomputable section
namespace DropThree
open Finset Num
variable {d x y A q a u i j : ℕ} {η : ℝ}
variable {v : Profile} {S : Sums} {T : Pack (Vec d)}

lemma main_low_row (he : η ≤ 1/2) (T : Pack (Vec d)) (ha : GoodA A) (hi : i < 60000) :
    let r := lCut A i
    Count (d+1) (Win η T.main T.previous (arg (fromL r)) (loStart r) (loEnd r)) ≤
      row (d:=d+1) ((step η T).main (arg A)) i := by
  intro r
  apply count_mono (d:=d+1)
  intro z hz
  refine ⟨⟨mid_zero _,mid_top (by omega)⟩,mid_trim he _,?_⟩
  change MRow η T.main T.previous (arg A) (mid i) z
  have eq : max 0 (min 120000 (r:ℝ)-60000) = (loStart r:ℝ) := by
    unfold loStart
    rw [cast_start,cast_end]
  have hh := (from_low (low_range ha hi).2).2
  unfold MRow
  rw [ite_eq_left (mid_low hi),low_real]
  rw [hh,eq,← cast_end]
  exact hz

lemma main_high_row (he : η ≤ 1/2) (T : Pack (Vec d)) (ha : GoodA A)
    (hi : 60000 ≤ i) (hu : i < 180000) :
    let r := hCut A i
    Count (d+1) (High T.main (arg (fromH r)) (subQ r)) ≤
      row (d:=d+1) ((step η T).main (arg A)) i := by
  intro r
  apply count_mono (d:=d+1)
  intro z hz
  refine ⟨⟨mid_zero _,mid_top hu⟩,mid_trim he _,?_⟩
  change MRow η T.main T.previous (arg A) (mid i) z
  unfold MRow
  rw [ite_eq_right (not_lt.mpr (mid_high hi)),high_real ha hi,
    (from_high (high_range ha hu)).2]
  exact hz

lemma aux_low_row (he : η ≤ 1/2) (T : Pack (Vec d)) (hi : i < 60000) :
    Count (d+1) (Win η T.main T.previous (arg (fromFL i)) (freeStart i) (freeEnd i)) ≤
      row (d:=d+1) (Sp η T.main T.previous) i := by
  apply count_mono (d:=d+1)
  intro z hz
  have e := fold_low (show i < 120000 by omega)
  refine ⟨mid_trim he _,?_,?_,.inl ⟨mid_zero _,mid_low hi⟩⟩
  · simpa only [e] using And.intro (mid_zero i) (mid_low hi)
  change LoRow η T.main T.previous (fold (mid i)) z
  unfold LoRow
  rw [e,(from_lowFree hi).2,auxL_start,auxL_end]
  exact hz

lemma aux_high_row (he : η ≤ 1/2) (T : Pack (Vec d)) (hi : 60000 ≤ i) (hu : i < 180000) :
    Count (d+1) (High T.main (arg (fromFH i)) (subQ (freeCut i))) ≤
      row (d:=d+1) (Hi η T.main) i := by
  apply count_mono (d:=d+1)
  intro z hz
  refine ⟨mid_trim he _,⟨mid_high hi,mid_top hu⟩,?_⟩
  change HiRow T.main (mid i) z
  unfold HiRow
  rw [(from_highFree hu).2,auxH_cut hi]
  exact hz

def sideCount (η : ℝ) (T : Pack (Vec d)) (i : ℕ) (z : ℝ × Vec d) :=
  Sp η T.main T.previous (mid (120000+i),z)

lemma copy_area (hi : i < 30000) :
    120000 ≤ mid (120000+i) ∧ mid (120000+i) < 150000 ∧
    right (fold (mid (120000+i))) ≤ 30000 := by
  refine ⟨?_,?_,?_⟩
  · simpa using mid_ge (show 120000 ≤ 120000+i by omega)
  · simpa using mid_lt (show 120000+i < 150000 by omega)
  · rw [fold_high,mid_right]
    exact_mod_cast (show i+1 ≤ 30000 by omega)

lemma copy_member {T : Pack (Vec d)} {z : Vec d}
    (he : η ≤ 1/2) (hi : i < 60000) (hj : freeStart i ≤ j)
    (m : j < 60000) (n : j < freeEnd i) (hz : T.main (arg (fromFL i)) (mid j,z)) :
    LoRow η T.main T.previous (mid i) (mid j,z) := by
  unfold LoRow
  rw [(from_lowFree hi).2,auxL_start,auxL_end]
  apply win_mid (i:=j) (j:=j) he (by omega) (fold_low (by omega)) hj n
  rw [ite_eq_left (mid_low m)]
  exact hz

lemma copy_place {X : Type} {B : Family X} {F : X → Prop} {z : X}
    (he : η ≤ 1/2) (hi : i < 30000) (hr : j < copyEnd i)
    (t : mid j < 60000) (h : LoRow η B F (mid i) (mid j,z)) :
    Sp η B F (mid (120000+i),mid j,z) := by
  have k := mid_low (show i < 60000 by omega)
  obtain ⟨h1,h2,h3⟩ := copy_area hi
  have v : mid j < (⌊notchMax (fold (mid (120000+i)))⌋:ℝ) := by
    rw [fold_high]
    exact notch_valid hi hr
  refine ⟨mid_trim he (120000+i),?_,?_,.inr ⟨h1,h2,h3,t,v⟩⟩
  · change 0 ≤ fold (mid (120000+i)) ∧ fold (mid (120000+i)) < 60000
    rw [fold_high]
    exact ⟨mid_zero i,k⟩
  change LoRow η B F (fold (mid (120000+i))) (mid j,z)
  rw [fold_high]
  exact h

lemma aux_copy_row (he : η ≤ 1/2) (T : Pack (Vec d)) (hi : i < 30000)
    (hj : freeStart i ≤ j) (hr : j < copyEnd i) :
    row (T.main (arg (fromFL i))) j ≤ row (sideCount η T i) j := by
  have m : j < 60000 := by unfold copyEnd at hr; omega
  have n : j < freeEnd i := by unfold copyEnd at hr; omega
  exact row_mono (d:=d) (P:=T.main (arg (fromFL i))) (Q:=sideCount η T i)
    (i:=j) (j:=j) fun z hz => copy_place he hi hr (mid_low m)
      (copy_member (T:=T) he (by omega) hj m n hz)

#print axioms aux_copy_row
end DropThree

