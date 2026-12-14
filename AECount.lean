import AESlice
import AEGram
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [AddCommGroup G]


def apCount (A D : Finset G) := ∑ z ∈ D, ∑ y ∈ A, flag (z+z-y ∈ A)
def triples (E : Finset G) := apCount E E

variable {A D E B : Finset G} {x : G}
lemma apCount_nn (A D : Finset G) : 0 ≤ apCount A D :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nn _

lemma triples_nn (E : Finset G) : 0 ≤ triples E := apCount_nn _ _

lemma apCount_le (a : A ⊆ E) (d : D ⊆ E) : apCount A D ≤ triples E := by
  unfold triples apCount
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg d
    (fun _ _ _ => sum_nonneg fun _ _ => flag_nn _))
  apply sum_le_sum
  intro z _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg a (fun _ _ _ => flag_nn _))
  exact sum_le_sum fun _ _ => flag_mono fun h => a h

lemma apCount_translated (A D : Finset G) (x : G) :
    apCount (translate A x) (translate D x) = apCount A D := by
  unfold apCount
  rw [show (∑ z ∈ translate D x, ∑ y ∈ translate A x, flag (z+z-y ∈ translate A x)) =
      (∑ z ∈ D, ∑ y ∈ A, flag (x+z+(x+z)-(x+y) ∈ translate A x)) by
        simp only [translate,sum_image (add_right_injective x).injOn]]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  rw [translate_mem,show x+z+(x+z)-(x+y)-x = z+z-y by abel]

lemma slice_apCount (E B U : Finset G) (x : G) :
    apCount (slice E B x) (slice E U x) ≤ triples E := by
  rw [←apCount_translated _ _ x]
  exact apCount_le (slice_shift _ _ _) (slice_shift _ _ _)

lemma slice_triples (E B : Finset G) (x : G) :
    triples (slice E B x) ≤ triples E := slice_apCount E B B x

variable [Fintype G]

lemma sumK_count (A : Finset G) (z : G) :
    sumK (mass A) z = (∑ y ∈ A, flag (z-y ∈ A))/size A^2 := by
  unfold sumK
  simp_rw [mul_comm (mass A _) (mass A _)]
  rw [mass_avg]
  simp only [avg,mass,←sum_div]
  ring

lemma apCount_avg {e : G ≃+ G} (dbl : ∀ z, e z = z+z) (A D : Finset G) :
    avg (D.image e) (sumK (mass A)) = apCount A D / size A^2 / size D := by
  unfold avg
  rw [sum_image e.injective.injOn]
  simp only [sumK_count,dbl,←sum_div,apCount,size,card_image_of_injective _ e.injective]

lemma Paid.prod {x y z w c d : ℝ} (h : Paid x y c) (g : Paid z w d)
    (hy : 0 ≤ y) (hz : 0 ≤ z) : Paid (x*z) (y*w) (c+d) := by
  unfold Paid at *
  rw [exp_add,mul_mul_mul_comm]
  exact mul_le_mul h g hz (mul_nonneg (exp_pos _).le hy)

lemma many {e : G ≃+ G} (dbl : ∀ z, e z = z+z) {L a b u : ℝ}
    (sc : Scale L a) (hb : 0 < b) (hu : 0 < u)
    (ha : A.Nonempty) (hd : D.Nonempty)
    (α : exp (-L) ≤ size A/b) (γ : exp (-L) ≤ size D/u)
    (le : apCount A D ≤ triples E)
    (h : 1/2 ≤ b*avg (D.image e) (sumK (mass A))) :
    Paid (b*u) (triples E) (4*L) := by
  rw [apCount_avg dbl,←mul_div_assoc,←mul_div_assoc] at h
  have t := (le_div_iff₀ (pow_pos (size_pos.mpr ha) 2)).mp
    ((le_div_iff₀ (size_pos.mpr hd)).mp h)
  have pa : Paid b (size A) L := Paid.neg_bound.mpr ((le_div_iff₀ hb).mp α)
  have pd : Paid u (size D) L := Paid.neg_bound.mpr ((le_div_iff₀ hu).mp γ)
  have g := (pa.pow hb.le 2).prod pd (sq_nonneg _) hu.le
  have p : Paid (size A^2*size D) (b*triples E) L :=
    Paid.by_factor (mul_nonneg hb.le (triples_nn _))
      (b:=2) (by linarith only [t,mul_le_mul_of_nonneg_left le hb.le]) (by linarith [sc.large])
  have q : Paid (b^2*u) (b*triples E) (4*L) :=
    (g.trans p).relax (mul_nonneg hb.le (triples_nn _)) (by push_cast; linarith)
  unfold Paid at *
  apply le_of_mul_le_mul_left _ hb
  linarith only [q]

#print axioms many
end ShiftRoth
