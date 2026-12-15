/-
Erdos Problem #142 run -- rung R4 (formalization of KNOWN elementary facts).

Nothing in this file is new mathematics.  It is a machine-checked record of
folklore statements about `r_k(N)`, the largest size of a subset of `{1, ..., N}`
without a non-trivial `k`-term arithmetic progression:

* `Erdos142.r_le_sub_div`  : `r k N ≤ N - N / k`           (disjoint blocks of `k` consecutive integers)
* `Erdos142.r_prime_eq`    : `r p N = N - N / p` for `p` prime and `N ≤ p * (p - 1)`
                             (delete the multiples of `p`)
* basic lemmas: `r_le`, `r_mono_right`, `r_mono_left`, `r_add_le`, `r_succ_le`, `r_eq_self_of_lt`
* agreement with Mathlib for `k = 3`: `apFree_three_iff`, `r_three_eq_rothNumberNat`

No `sorry`, no new `axiom`, no `native_decide`.
-/
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace Erdos142

open Finset

/-! ## Definitions -/

/-- `APFree k S`: the finite set `S` of naturals contains no non-trivial `k`-term arithmetic
progression `a, a + d, ..., a + (k - 1) * d` with common difference `d > 0`.
(For `k = 0` no set is `APFree`; for `k = 1` only the empty set is.) -/
def APFree (k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S

open Classical in
/-- `r k N`: the largest cardinality of a `k`-AP-free subset of `{1, ..., N}`
(`0` if there is no such subset, which happens only for `k = 0`). -/
noncomputable def r (k N : ℕ) : ℕ :=
  ((Icc 1 N).powerset.filter (fun S => APFree k S)).sup (fun S => S.card)

/-! ## Characterisation of `r` -/

theorem APFree.mono {k : ℕ} {S T : Finset ℕ} (h : S ⊆ T) (hT : APFree k T) : APFree k S :=
  fun a d hd hS => hT a d hd (fun i hi => h (hS i hi))

theorem apFree_empty {k : ℕ} (hk : 0 < k) : APFree k ∅ := by
  intro a d _ h
  exact (by simp : a + 0 * d ∉ (∅ : Finset ℕ)) (h 0 hk)

/-- Every `k`-AP-free subset of `{1, ..., N}` has at most `r k N` elements. -/
theorem le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N) (hfree : APFree k S) :
    S.card ≤ r k N := by
  classical
  unfold r
  exact Finset.le_sup (f := fun S : Finset ℕ => S.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hfree⟩)

/-- `r k N ≤ m` iff every `k`-AP-free subset of `{1, ..., N}` has at most `m` elements. -/
theorem r_le_iff {k N m : ℕ} :
    r k N ≤ m ↔ ∀ S : Finset ℕ, S ⊆ Icc 1 N → APFree k S → S.card ≤ m := by
  classical
  unfold r
  rw [Finset.sup_le_iff]
  constructor
  · intro h S hS hfree
    exact h S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hfree⟩)
  · intro h S hS
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hS
    exact h S (Finset.mem_powerset.mp h1) h2

/-- For `k ≥ 1` the value `r k N` is attained. -/
theorem exists_card_eq_r {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ APFree k S ∧ S.card = r k N := by
  by_contra hcon
  have hlt : ∀ S : Finset ℕ, S ⊆ Icc 1 N → APFree k S → S.card ≤ r k N - 1 := by
    intro S hS hfree
    have h1 := le_r hS hfree
    have h2 : S.card ≠ r k N := fun h => hcon ⟨S, hS, hfree, h⟩
    omega
  have h3 : r k N ≤ r k N - 1 := r_le_iff.mpr hlt
  have h4 : r k N = 0 := by omega
  exact hcon ⟨∅, Finset.empty_subset _, apFree_empty hk, by rw [h4, Finset.card_empty]⟩

/-! ## The upper bound `r k N ≤ N - N / k` -/

/-- Block bound: the `N / k` disjoint blocks `{j k + 1, ..., j k + k}` (`j < N / k`) are `k`-APs,
so a `k`-AP-free set misses a point of each. -/
theorem r_le_sub_div (k N : ℕ) : r k N ≤ N - N / k := by
  rw [r_le_iff]
  intro S hS hfree
  have hcard := Finset.card_sdiff_of_subset hS
  rw [Nat.card_Icc] at hcard
  have hSle := Finset.card_le_card hS
  rw [Nat.card_Icc] at hSle
  have hq : N / k ≤ (Icc 1 N \ S).card := by
    have hsub : Finset.range (N / k) ⊆ (Icc 1 N \ S).image (fun x => (x - 1) / k) := by
      intro j hj
      have hj' : j < N / k := Finset.mem_range.mp hj
      have hno := hfree (j * k + 1) 1 Nat.one_pos
      obtain ⟨i, hi⟩ := Classical.not_forall.mp hno
      obtain ⟨hik, hiS⟩ := Classical.not_imp.mp hi
      have hmul : (j + 1) * k ≤ N :=
        le_trans (Nat.mul_le_mul_right k (Nat.succ_le_of_lt hj')) (Nat.div_mul_le_self N k)
      have e : (j + 1) * k = j * k + k := Nat.succ_mul j k
      rw [Finset.mem_image]
      refine ⟨j * k + 1 + i * 1, ?_, ?_⟩
      · rw [Finset.mem_sdiff, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hiS⟩
      · show (j * k + 1 + i * 1 - 1) / k = j
        apply Nat.div_eq_of_lt_le
        · omega
        · omega
    calc N / k = (Finset.range (N / k)).card := (Finset.card_range _).symm
      _ ≤ ((Icc 1 N \ S).image (fun x => (x - 1) / k)).card := Finset.card_le_card hsub
      _ ≤ (Icc 1 N \ S).card := Finset.card_image_le
  omega

/-! ## The matching construction for a prime `p` -/

/-- For a prime `p` and `0 < d < p`, every `p`-term AP with difference `d` contains a multiple
of `p`. -/
theorem exists_dvd_term {p : ℕ} (hp : p.Prime) (a : ℕ) {d : ℕ} (hd0 : 0 < d) (hdp : d < p) :
    ∃ i < p, p ∣ a + i * d := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hd : (d : ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt hd0 hdp ((ZMod.natCast_eq_zero_iff d p).mp h)
  have key : -(a : ZMod p) / (d : ZMod p) * (d : ZMod p) = -(a : ZMod p) :=
    div_mul_cancel₀ _ hd
  refine ⟨(-(a : ZMod p) / (d : ZMod p)).val, ZMod.val_lt _, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, key, add_neg_cancel]

/-- The non-multiples of `p` in `{1, ..., N}`. -/
def nonMult (p N : ℕ) : Finset ℕ := Icc 1 N \ (Ioc 0 N).filter (fun x => p ∣ x)

theorem mem_nonMult {p N x : ℕ} : x ∈ nonMult p N ↔ (1 ≤ x ∧ x ≤ N) ∧ ¬ p ∣ x := by
  unfold nonMult
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun hdvd => h2 ⟨⟨by omega, h1.2⟩, hdvd⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 h.2⟩

theorem nonMult_subset (p N : ℕ) : nonMult p N ⊆ Icc 1 N :=
  fun _ hx => (Finset.mem_sdiff.mp hx).1

theorem card_nonMult (p N : ℕ) : (nonMult p N).card = N - N / p := by
  have hsub : (Ioc 0 N).filter (fun x => p ∣ x) ⊆ Icc 1 N := by
    intro x hx
    have hx' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Icc.mpr ⟨by omega, hx'.2⟩
  have h := Finset.card_sdiff_of_subset hsub
  rw [Nat.card_Icc, Nat.Ioc_filter_dvd_card_eq_div] at h
  show (Icc 1 N \ (Ioc 0 N).filter (fun x => p ∣ x)).card = N - N / p
  omega

/-- For a prime `p` and `N ≤ p * (p - 1)`, the non-multiples of `p` in `{1, ..., N}` contain no
`p`-term AP: such an AP has difference `d < p`, hence meets every residue class mod `p`. -/
theorem apFree_nonMult {p N : ℕ} (hp : p.Prime) (hN : N ≤ p * (p - 1)) :
    APFree p (nonMult p N) := by
  intro a d hd hAP
  have hp2 : 2 ≤ p := hp.two_le
  have h0 := mem_nonMult.mp (hAP 0 (by omega))
  have hlast := mem_nonMult.mp (hAP (p - 1) (by omega))
  have hdp : d < p := by
    by_contra hge
    have hge' : p ≤ d := Nat.le_of_not_lt hge
    have h1 : (p - 1) * p ≤ (p - 1) * d := Nat.mul_le_mul_left (p - 1) hge'
    have h2 : p * (p - 1) = (p - 1) * p := Nat.mul_comm _ _
    have h3 := h0.1.1
    have h4 := hlast.1.2
    omega
  obtain ⟨i, hi, hdvd⟩ := exists_dvd_term hp a hd hdp
  exact (mem_nonMult.mp (hAP i hi)).2 hdvd

theorem le_r_prime {p N : ℕ} (hp : p.Prime) (hN : N ≤ p * (p - 1)) : N - N / p ≤ r p N := by
  have h := le_r (nonMult_subset p N) (apFree_nonMult hp hN)
  rwa [card_nonMult] at h

/-- **Exact formula.** For a prime `p` and every `N ≤ p * (p - 1)`,
`r_p(N) = N - ⌊N / p⌋`. -/
theorem r_prime_eq {p N : ℕ} (hp : p.Prime) (hN : N ≤ p * (p - 1)) : r p N = N - N / p :=
  le_antisymm (r_le_sub_div p N) (le_r_prime hp hN)

/-! ## Basic lemmas -/

theorem r_le (k N : ℕ) : r k N ≤ N := by
  rw [r_le_iff]
  intro S hS _
  have h := Finset.card_le_card hS
  rw [Nat.card_Icc] at h
  omega

theorem r_mono_right (k : ℕ) {M N : ℕ} (h : M ≤ N) : r k M ≤ r k N := by
  rw [r_le_iff]
  intro S hS hfree
  exact le_r (fun x hx => Finset.Icc_subset_Icc_right h (hS hx)) hfree

theorem r_mono_left {k l : ℕ} (h : k ≤ l) (N : ℕ) : r k N ≤ r l N := by
  rw [r_le_iff]
  intro S hS hfree
  exact le_r hS (fun a d hd hAP => hfree a d hd (fun i hi => hAP i (lt_of_lt_of_le hi h)))

theorem apFree_Icc_of_lt {k N : ℕ} (h : N < k) : APFree k (Icc 1 N) := by
  intro a d hd hAP
  have h0 := Finset.mem_Icc.mp (hAP 0 (by omega))
  have hN := Finset.mem_Icc.mp (hAP N h)
  have hmul : N ≤ N * d := Nat.le_mul_of_pos_right N hd
  omega

theorem r_eq_self_of_lt {k N : ℕ} (h : N < k) : r k N = N := by
  apply le_antisymm (r_le k N)
  have h1 := le_r (Finset.Subset.refl _) (apFree_Icc_of_lt h)
  rw [Nat.card_Icc] at h1
  omega

theorem r_add_le (k M N : ℕ) : r k (M + N) ≤ r k M + r k N := by
  rw [r_le_iff]
  intro S hS hfree
  have hA : (S.filter (fun x => x ≤ M)).card ≤ r k M := by
    apply le_r
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hI := Finset.mem_Icc.mp (hS hx'.1)
      exact Finset.mem_Icc.mpr ⟨hI.1, hx'.2⟩
    · exact hfree.mono (Finset.filter_subset _ _)
  have hB : (S.filter (fun x => M < x)).card ≤ r k N := by
    have hT : ((Icc 1 N).filter (fun y => y + M ∈ S)).card ≤ r k N := by
      apply le_r (Finset.filter_subset _ _)
      intro a d hd hAP
      refine hfree (a + M) d hd (fun i hi => ?_)
      have h1 : a + i * d + M ∈ S := (Finset.mem_filter.mp (hAP i hi)).2
      have e : a + M + i * d = a + i * d + M := by omega
      rw [e]
      exact h1
    refine le_trans (Finset.card_le_card_of_injOn (fun x => x - M) ?_ ?_) hT
    · intro x hx
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hI := Finset.mem_Icc.mp (hS hx'.1)
      have hx2 : M < x := hx'.2
      have e : x - M + M = x := by omega
      have h1 : 1 ≤ x - M := by omega
      have h2 : x - M ≤ N := by omega
      have h3 : x - M + M ∈ S := by
        rw [e]
        exact hx'.1
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩)
    · intro x hx y hy hxy
      have hx' : M < x := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy' : M < y := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have hxy' : x - M = y - M := hxy
      omega
  have hsplit : S ⊆ S.filter (fun x => x ≤ M) ∪ S.filter (fun x => M < x) := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases Nat.lt_or_ge M x with h | h
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl ⟨hx, h⟩
  calc S.card ≤ (S.filter (fun x => x ≤ M) ∪ S.filter (fun x => M < x)).card :=
        Finset.card_le_card hsplit
    _ ≤ (S.filter (fun x => x ≤ M)).card + (S.filter (fun x => M < x)).card :=
        Finset.card_union_le _ _
    _ ≤ r k M + r k N := Nat.add_le_add hA hB

theorem r_succ_le (k N : ℕ) : r k (N + 1) ≤ r k N + 1 :=
  le_trans (r_add_le k N 1) (Nat.add_le_add_left (r_le k 1) _)

/-! ## Agreement with Mathlib for `k = 3` -/

theorem apFree_three_iff (S : Finset ℕ) : APFree 3 S ↔ ThreeAPFree (S : Set ℕ) := by
  constructor
  · intro h
    have key : ∀ u v w : ℕ, u ∈ S → v ∈ S → w ∈ S → u + w = v + v → u < v → False := by
      intro u v w hu hv hw huvw hlt
      refine h u (v - u) (by omega) (fun i hi => ?_)
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi' with rfl | rfl | rfl
      · have e : u + 0 * (v - u) = u := by omega
        rw [e]
        exact hu
      · have e : u + 1 * (v - u) = v := by omega
        rw [e]
        exact hv
      · have e : u + 2 * (v - u) = w := by omega
        rw [e]
        exact hw
    intro a ha b hb c hc habc
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact key a b c (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) (Finset.mem_coe.mp hc)
        habc hlt
    · exact key c b a (Finset.mem_coe.mp hc) (Finset.mem_coe.mp hb) (Finset.mem_coe.mp ha)
        (by omega) (by omega)
  · intro h a d hd hAP
    have h0 : a + 0 * d ∈ (S : Set ℕ) := Finset.mem_coe.mpr (hAP 0 (by omega))
    have h1 : a + 1 * d ∈ (S : Set ℕ) := Finset.mem_coe.mpr (hAP 1 (by omega))
    have h2 : a + 2 * d ∈ (S : Set ℕ) := Finset.mem_coe.mpr (hAP 2 (by omega))
    have h3 : a + 0 * d = a + 1 * d := h h0 h1 h2 (by omega)
    omega

/-- For `k = 3`, `r` agrees with Mathlib's `rothNumberNat` (which uses `{0, ..., N - 1}`). -/
theorem r_three_eq_rothNumberNat (N : ℕ) : r 3 N = rothNumberNat N := by
  have hIcc : Icc 1 N = Ico 1 (N + 1) := by
    ext x
    rw [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hroth : addRothNumber (Icc 1 N) = rothNumberNat N := by
    rw [hIcc, addRothNumber_Ico, Nat.add_sub_cancel]
  rw [← hroth]
  apply le_antisymm
  · rw [r_le_iff]
    intro S hS hfree
    exact ((apFree_three_iff S).mp hfree).le_addRothNumber hS
  · obtain ⟨t, ht, hcard, hfree⟩ := addRothNumber_spec (Icc 1 N)
    rw [← hcard]
    exact le_r ht ((apFree_three_iff t).mpr hfree)

/-! ## The range `N ≤ p * (p - 1)` cannot be extended by one in general -/

theorem r_two_le_one (N : ℕ) : r 2 N ≤ 1 := by
  rw [r_le_iff]
  intro S _ hfree
  rw [Finset.card_le_one]
  have key : ∀ u v : ℕ, u ∈ S → v ∈ S → u < v → False := by
    intro u v hu hv huv
    refine hfree u (v - u) (by omega) (fun i hi => ?_)
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · have e : u + 0 * (v - u) = u := by omega
      rw [e]
      exact hu
    · have e : u + 1 * (v - u) = v := by omega
      rw [e]
      exact hv
  intro x hx y hy
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key x y hx hy h
  · exact key y x hy hx h

/-- At `p = 2`, `N = p * (p - 1) + 1 = 3` the formula `N - N / p` fails: `r 2 3 ≤ 1 < 2`. -/
theorem r_two_three_lt : r 2 3 < 3 - 3 / 2 :=
  lt_of_le_of_lt (r_two_le_one 3) (by decide)

/-! ## Small cases and corollaries -/

theorem r_zero (N : ℕ) : r 0 N = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [r_le_iff]
  intro S _ hfree
  exact (hfree 0 1 Nat.one_pos (fun i hi => absurd hi (Nat.not_lt_zero i))).elim

theorem r_one (N : ℕ) : r 1 N = 0 := by
  have h := r_le_sub_div 1 N
  rw [Nat.div_one, Nat.sub_self] at h
  exact Nat.eq_zero_of_le_zero h

/-- Lower bound for every `k` at least a prime `p`, in the range `N ≤ p * (p - 1)`. -/
theorem sub_div_le_r_of_prime_le {p k N : ℕ} (hp : p.Prime) (hpk : p ≤ k)
    (hN : N ≤ p * (p - 1)) : N - N / p ≤ r k N :=
  le_trans (le_r_prime hp hN) (r_mono_left hpk N)

/-- Sanity check against OEIS A003002: `r_3(6) = 4`. -/
theorem r_three_six : r 3 6 = 4 := r_prime_eq (N := 6) Nat.prime_three (by decide)

/-- Sanity check against OEIS A003004: `r_5(20) = 16`. -/
theorem r_five_twenty : r 5 20 = 16 := r_prime_eq (N := 20) Nat.prime_five (by decide)

/-! ## The endpoint is sharp: the formula fails at `N = k * (k - 1) + 1` -/

/-- For `k ≥ 2`, a `k`-AP-free subset of `{1, ..., k (k - 1) + 1}` misses at least `k` points:
a point `1 + m k` of the AP `1, 1 + k, ..., 1 + (k - 1) k`, and one point in each of the `k - 1`
disjoint blocks of `k` consecutive integers tiling the rest (`{j k + 1, ..., j k + k}` for `j < m`,
`{j k + 2, ..., j k + k + 1}` for `m ≤ j ≤ k - 2`). -/
theorem r_succ_range_le {k : ℕ} (hk : 2 ≤ k) : r k (k * (k - 1) + 1) ≤ (k - 1) * (k - 1) := by
  rw [r_le_iff]
  intro S hS hfree
  have hcomm : k * (k - 1) = (k - 1) * k := Nat.mul_comm _ _
  have hcard := Finset.card_sdiff_of_subset hS
  rw [Nat.card_Icc] at hcard
  have hSle := Finset.card_le_card hS
  rw [Nat.card_Icc] at hSle
  obtain ⟨m, hm⟩ := Classical.not_forall.mp (hfree 1 k (by omega))
  obtain ⟨hmk, hmS⟩ := Classical.not_imp.mp hm
  have hmle : m * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
  have hkC : k ≤ (Icc 1 (k * (k - 1) + 1) \ S).card := by
    have hsub : Finset.range k ⊆ (Icc 1 (k * (k - 1) + 1) \ S).image
        (fun x => if x < 1 + m * k then (x - 1) / k
          else if x = 1 + m * k then k - 1 else (x - 2) / k) := by
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      have e : (j + 1) * k = j * k + k := Nat.succ_mul j k
      rw [Finset.mem_image]
      rcases Nat.lt_or_ge j m with hjm | hjm
      · obtain ⟨i, hi⟩ := Classical.not_forall.mp (hfree (j * k + 1) 1 Nat.one_pos)
        obtain ⟨hik, hiS⟩ := Classical.not_imp.mp hi
        have h1 : (j + 1) * k ≤ m * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hjm)
        have hlt : j * k + 1 + i * 1 < 1 + m * k := by omega
        refine ⟨j * k + 1 + i * 1, ?_, ?_⟩
        · rw [Finset.mem_sdiff, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hiS⟩
        · rw [ite_eq_left hlt]
          apply Nat.div_eq_of_lt_le
          · omega
          · omega
      · rcases Nat.lt_or_ge (j + 1) k with hjk | hjk
        · obtain ⟨i, hi⟩ := Classical.not_forall.mp (hfree (j * k + 2) 1 Nat.one_pos)
          obtain ⟨hik, hiS⟩ := Classical.not_imp.mp hi
          have h1 : m * k ≤ j * k := Nat.mul_le_mul_right k hjm
          have h2 : (j + 1) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
          have hnlt : ¬ j * k + 2 + i * 1 < 1 + m * k := by omega
          have hne : ¬ j * k + 2 + i * 1 = 1 + m * k := by omega
          refine ⟨j * k + 2 + i * 1, ?_, ?_⟩
          · rw [Finset.mem_sdiff, Finset.mem_Icc]
            exact ⟨⟨by omega, by omega⟩, hiS⟩
          · rw [ite_eq_right hnlt, ite_eq_right hne]
            apply Nat.div_eq_of_lt_le
            · omega
            · omega
        · refine ⟨1 + m * k, ?_, ?_⟩
          · rw [Finset.mem_sdiff, Finset.mem_Icc]
            exact ⟨⟨by omega, by omega⟩, hmS⟩
          · rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
            omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    exact le_trans h1 Finset.card_image_le
  have hsq : (k - 1) * (k - 1 + 1) = (k - 1) * (k - 1) + (k - 1) := Nat.mul_succ (k - 1) (k - 1)
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1] at hsq
  omega

/-- For `k ≥ 2` the bound `N - N / k` of `r_le_sub_div` is not attained at `N = k (k - 1) + 1`. -/
theorem r_lt_sub_div_succ_range {k : ℕ} (hk : 2 ≤ k) :
    r k (k * (k - 1) + 1) < (k * (k - 1) + 1) - (k * (k - 1) + 1) / k := by
  have h := r_succ_range_le hk
  have hcomm : k * (k - 1) = (k - 1) * k := Nat.mul_comm _ _
  have hdiv : (k * (k - 1) + 1) / k = k - 1 := by
    have e : (k - 1 + 1) * k = (k - 1) * k + k := Nat.succ_mul (k - 1) k
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  have hsq : (k - 1) * (k - 1 + 1) = (k - 1) * (k - 1) + (k - 1) := Nat.mul_succ (k - 1) (k - 1)
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1] at hsq
  rw [hdiv]
  omega

/-- For a prime `p`, the first value outside the range of `r_prime_eq`:
`r_p(p (p - 1) + 1) = (p - 1)^2 = r_p(p (p - 1))`, one less than `N - N / p`. -/
theorem r_prime_succ_range {p : ℕ} (hp : p.Prime) :
    r p (p * (p - 1) + 1) = (p - 1) * (p - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  apply le_antisymm (r_succ_range_le hp2)
  have h1 : r p (p * (p - 1)) = p * (p - 1) - p * (p - 1) / p := r_prime_eq hp (le_refl _)
  have h2 : p * (p - 1) / p = p - 1 := Nat.mul_div_cancel_left (p - 1) hp.pos
  have h3 : r p (p * (p - 1)) ≤ r p (p * (p - 1) + 1) := r_mono_right p (Nat.le_succ _)
  have hcomm : p * (p - 1) = (p - 1) * p := Nat.mul_comm _ _
  have hsq : (p - 1) * (p - 1 + 1) = (p - 1) * (p - 1) + (p - 1) := Nat.mul_succ (p - 1) (p - 1)
  have hk1 : p - 1 + 1 = p := by omega
  rw [hk1] at hsq
  rw [h2] at h1
  omega

end Erdos142

#print axioms Erdos142.r_succ_range_le
#print axioms Erdos142.r_lt_sub_div_succ_range
#print axioms Erdos142.r_prime_succ_range
#print axioms Erdos142.r_five_twenty
#print axioms Erdos142.r_le_sub_div
#print axioms Erdos142.r_prime_eq
#print axioms Erdos142.r_add_le
#print axioms Erdos142.r_eq_self_of_lt
#print axioms Erdos142.r_three_eq_rothNumberNat
#print axioms Erdos142.r_two_three_lt
#print axioms Erdos142.exists_card_eq_r
