import AFTest
import AERestart
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G : Type*} [AddCommGroup G] {m : ℕ}

def tested (S T D : Finset G) (q t : ℝ) (n : ℕ) :=
  (seqs T n).filter fun u => exc D (errStrong S T t) u ≤ t * q

lemma tested_bound {S T D : Finset G} (hT : T.Nonempty) {q : ℝ} (hq : 0 < q)
    (hm : 0 < m) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    (hcost : 2 * size D * (2 * exp (-(m:ℝ)*t^2)) ≤ t * q) :
    size T ^ m / 2 ≤ size (tested S T D q t m) := by
  rw [←size_seqs]
  apply many_good D _ _ (mul_pos h0 hq) _ hcost
  intro z _
  exact strong_tail hT hm (hit S z) (fun _ _ => ⟨flag_nn _, flag_le _⟩) h0 h1

lemma restricted_mass {D M : Finset G} (hM : M.Nonempty) (f : G → Prop) (d : G)
    (hD : ∀ z ∈ M, z-d ∈ D) {t : ℝ}
    (hsize : (∑ z ∈ D, flag (f z)) ≤ t * size M) :
    avg M (fun z => flag (f (z-d))) ≤ t := by
  unfold avg
  apply (div_le_iff₀ (size_pos.mpr hM)).2
  rw [sum_flag]
  rw [sum_flag] at hsize
  apply le_trans _ hsize
  unfold size
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => z-d)
  · intro z hz
    have a := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨hD z (mem_filter.mp hz).1,a⟩
  · intro z _ w _ h
    simpa [sub_eq_add_neg] using h

lemma tested_rate {S T M D : Finset G} (hM : M.Nonempty) (hm : 0 < m)
    {t : ℝ} (h0 : 0 < t) {q : ℝ} (hq : q ≤ size M) {u : Fin m → G} (hu : u ∈ tested S T D q t m)
    (d : G) (hD : ∀ z ∈ M, z-d ∈ D) :
    |eRate S M u d - rate S T M d| ≤ 3*t := by
  obtain ⟨hu,hs⟩ := mem_filter.mp hu
  let e := fun z => errStrong S T t z u
  have cost := restricted_mass hM e d hD (hs.trans (mul_le_mul_of_nonneg_left hq h0.le))
  have bound : ∀ z, |empirical u (hit S z) - row S T z| ≤ 2*t + flag (e z) := by
    intro z
    by_cases h : e z
    · rw [flag_one h]
      have hne : T.Nonempty := ⟨_,mem_seqs.mp hu ⟨0,hm⟩⟩
      have hl : 0 ≤ row S T z := avg_nonneg (fun _ _ => flag_nn _)
      have hh : row S T z ≤ 1 := avg_upper hne (fun _ _ => flag_le _)
      have wl : 0 ≤ empirical u (hit S z) := avg_nonneg (fun _ _ => flag_nn _)
      have wh : empirical u (hit S z) ≤ 1 :=
        avg_upper ⟨⟨0,hm⟩,mem_univ _⟩ (fun _ _ => flag_le _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [flag_zero h,add_zero]
      exact le_of_not_gt h
  let E := fun z => empirical u (hit S (z-d))
  let R := fun z => row S T (z-d)
  let A := fun z => 2*t + flag (e (z-d))
  have av : avg M A ≤ 3*t := by
    dsimp [A]
    rw [avg_add M (fun _ => 2*t),avg_const hM]
    linarith
  have b1 : avg M E - avg M R ≤ 3*t := by
    rw [←avg_sub]
    exact (avg_mono (fun z _ => (abs_le.mp (bound (z-d))).2)).trans av
  have b2 : avg M R - avg M E ≤ 3*t := by
    rw [←avg_sub]
    apply le_trans _ av
    apply avg_mono
    intro z _
    change row S T (z-d) - empirical u (hit S (z-d)) ≤ 2*t + flag (e (z-d))
    linarith [(abs_le.mp (bound (z-d))).1]
  change |avg M E - avg M R| ≤ _
  exact abs_le.mpr ⟨by linarith,b1⟩


lemma rate_trans (S P M : Finset G) (x a : G) :
    rate S (translate P x) M (-a) = rate S P M (x-a) := by
  apply avg_congr
  intro z _
  unfold row
  rw [avg_move]
  apply avg_congr
  intro y _
  simp only [hit,show x+y-(z- -a) = y-(z-(x-a)) by abel]

lemma rate_fail {T M S : Finset G} (ht : T.Nonempty) (hm : M.Nonempty) :
    rate S T M 0 = 1 - failFrac S T M := by
  unfold rate row failFrac
  rw [avg_swap,←avg_const ht 1,←avg_sub]
  apply avg_congr
  intro y _
  rw [←avg_const hm 1,←avg_sub]
  apply avg_congr
  intro z _
  by_cases h : y-z ∈ S <;> simp [hit,bad,h]

#print axioms tested_rate
end ShiftRoth.Pair
