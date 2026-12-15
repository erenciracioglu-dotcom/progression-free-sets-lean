import TRounding
noncomputable section
namespace DropFour
open Finset Num
variable {d x y A q a u i j : ℕ} {η : ℝ}
variable {v : Profile} {S : Sums} {T : Pack (Vec d)}

structure Below (v : Profile) (x y : ℕ) (T : Pack (Vec d)) : Prop where
  lo : ∀ A i, GoodA A → i < 60000 → x*v.lo (lCut A i) ≤ y*row (T.main (arg A)) i
  hi : ∀ A i, GoodA A → 60000 ≤ i → i < 180000 →
        x*v.hi (hCut A i) ≤ y*row (T.main (arg A)) i
  prev : x*v.f ≤ y*Count d T.previous
  free : x*(240000*v.g) ≤ y*Count (d+1) T.aux

lemma above_cut (h : q-72000 ≤ i) : subQ q ≤ mid i := by
  have t : (q:ℝ) ≤ (i:ℝ)+72000 := by exact_mod_cast (show q ≤ i+72000 by omega)
  unfold subQ
  linarith [(mid_options i).1]

lemma high_count (c : Correct v S) (l : Below v x y T) (ha : GoodA A) (q : ℕ) :
    x*high S A q ≤ y*Count (d+1) (High T.main (arg A) (subQ q)) := by
  let U := High T.main (arg A) (subQ q)
  have p (j : ℕ) (h : q-72000 ≤ j) : row (T.main (arg A)) j ≤ row U j :=
    row_mono fun _ e => ⟨e,above_cut h⟩
  rw [high,row_total,c.lo _ _ _ ha (by decide),
    c.hi _ _ _ ha (le_max_left _ _) (by decide),mul_add]
  have h := seg_add (row U) (a:=0) (i:=60000) (b:=240000) (by decide) (by decide)
  rw [← h,mul_add y]
  apply Nat.add_le_add
  · exact seg_scale (f:=fun i => v.lo (lCut A i)) (g:=row U)
      (Nat.zero_le _) (.inl le_rfl) fun i hi hj =>
      le_trans (l.lo A i ha hj) (Nat.mul_le_mul_left y (p _ hi))
  · exact seg_scale (f:=fun i => v.hi (hCut A i)) (g:=row U)
      (le_max_left _ _) (.inl (by decide)) fun i hi hj =>
      le_trans (l.hi A i ha (le_trans (le_max_left _ _) hi) hj)
        (Nat.mul_le_mul_left y (p _ (le_trans (le_max_right _ _) hi)))

lemma win_inner {B : Family (Vec d)} {F : Vec d → Prop} {s : ℝ} {z : Vec d}
    (he : η ≤ 1/2) (hj : j < 240000) (e : fold (mid j) = mid i)
    (il : a ≤ i) (ir : i < u) (hs : Short a u (mid j))
    (h : if mid i < 60000 then B s (mid i,z) else F z) :
    Win η B F s a u (mid j,z) := by
  refine ⟨mid_trim he _,mid_zero _,by simpa using mid_lt hj,?_⟩
  change (a:ℝ) ≤ fold (mid j) ∧ _
  simp only [e,mid_ge il,mid_lt ir,true_and]
  exact ⟨h,hs⟩

lemma win_mid {B : Family (Vec d)} {F : Vec d → Prop} {s : ℝ} {z : Vec d}
    (he : η ≤ 1/2) (hj : j < 120000) (e : fold (mid j) = mid i)
    (il : a ≤ i) (ir : i < u)
    (h : if mid i < 60000 then B s (mid i,z) else F z) :
    Win η B F s a u (mid j,z) :=
  win_inner he (by omega) e il ir (.inl (mid_half hj)) h

lemma low_half {a0 u0 : ℕ} (he : η ≤ 1/2) (c : Correct v S) (l : Below v x y T)
    (ha : GoodA A) (ha' : a ≤ 60000) (_hu : u ≤ 120000)
    (r : ℕ → ℕ) (pr : ∀ i, a ≤ i → i < u → r i < 240000 ∧ fold (mid (r i)) = mid i ∧
      a0 ≤ i ∧ i < u0 ∧ Short a0 u0 (mid (r i))) :
    x*(S.lo A a (min u 60000)+(u-60000)*v.f) ≤
      y*seg 0 120000 (fun i => row (Win η T.main T.previous (arg A) a0 u0) (r i)) := by
  let g := fun i => row (Win η T.main T.previous (arg A) a0 u0) (r i)
  rw [← seg_add g (i:=60000) (by decide) (by decide),c.lo _ _ _ ha (min_le_right _ _),
    ← seg_constant (a:=60000) (b:=u),mul_add,mul_add y]
  apply Nat.add_le_add
  · refine seg_scale (f:=fun i => v.lo (lCut A i)) (g:=g) (Nat.zero_le _)
      (.inl (min_le_right _ _)) ?_
    intro i ai iu
    obtain ⟨il,ir⟩ := lt_min_iff.mp iu
    obtain ⟨r1,r2,v1,v2,v3⟩ := pr i ai il
    refine le_trans (l.lo _ _ ha ir) (Nat.mul_le_mul_left _ (row_mono ?_))
    intro z hz
    apply win_inner he r1 r2 v1 v2 v3
    rwa [ite_eq_left (mid_low ir)]
  · refine seg_scale (f:=fun _ => v.f) (g:=g) le_rfl (.inl _hu) ?_
    intro i ai iu
    obtain ⟨r1,r2,v1,v2,v3⟩ := pr i (ha'.trans ai) iu
    refine le_trans l.prev (Nat.mul_le_mul_left _ (count_mono ?_))
    intro z hz
    apply win_inner he r1 r2 v1 v2 v3
    rwa [ite_eq_right (not_lt.mpr (mid_high ai))]

lemma low_count (he : η ≤ 1/2) (c : Correct v S) (l : Below v x y T)
    (ha : GoodA A) (ha' : a ≤ 60000) (hu : u ≤ 120000) :
    x*low S v.f A a u ≤ y*Count (d+1) (Win η T.main T.previous (arg A) a u) := by
  unfold low
  rw [mul_add,row_total,halves,mul_add y]
  have hpad : a+pad a u ≤ 60000 := by unfold pad; omega
  apply Nat.add_le_add
  · exact low_half (a0:=a) (u0:=u) he c l ha ha' hu id fun i fl fr =>
      ⟨by dsimp; omega,fold_low (fr.trans_le hu),fl,fr,Or.inl (mid_half (fr.trans_le hu))⟩
  · refine low_half (a0:=a) (u0:=u) he c l ha hpad (show u-pad a u ≤ 120000 by omega)
      (fun i => 120000+i) ?_
    intro i l r
    refine ⟨by omega,fold_high i,by omega,by omega,Or.inr ?_⟩
    rw [fold_high]
    have p := pad_le a u
    have x1 := mid_ge l
    have x2 := mid_lt r
    rw [Nat.cast_add] at x1
    rw [Nat.cast_sub (show pad a u ≤ u by omega)] at x2
    constructor <;> linarith

#print axioms high_count
#print axioms low_count
end DropFour
