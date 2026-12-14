import AEOdd
import Mathlib.Data.ZMod.Basic
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]


def NoThree (A : Finset ℕ) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+y=z+z → y=z

omit [Fintype G] in
lemma diagonal (X : Finset G)
    (h : ∀ z ∈ X, ∀ y ∈ X, z+z-y ∈ X → y=z) :
    triples X = size X := by
  unfold triples apCount
  have eq (z : G) (hz : z ∈ X) : ∑ y ∈ X, flag (z+z-y ∈ X) = 1 := by
    rw [sum_eq_single z (fun y hy e => flag_zero (fun w => e (h z hz y hy w)))
      (fun e => (e hz).elim),add_sub_cancel_right,flag_one hz]
  simpa only [sum_size_mul,mul_one] using
    (sum_congr rfl eq : (∑ z ∈ X, ∑ y ∈ X, flag (z+z-y ∈ X)) = ∑ _ ∈ X, (1:ℝ))

theorem embed_interval {n : ℕ} (A : Finset ℕ) (bd : ∀ x ∈ A, x ≤ n) (h : NoThree A) :
    ∃ X : Finset (ZMod (2*n+1)), size X = size A ∧ triples X = size X := by
  let m := 2*n+1
  let f := fun x : ℕ => (x : ZMod m)
  have inj : Set.InjOn f ↑A := by
    intro x hx y hy e
    exact ((ZMod.natCast_eq_natCast_iff x y m).mp e).eq_of_lt_of_lt
      (by have := bd x hx; dsimp [m]; omega) (by have := bd y hy; dsimp [m]; omega)
  refine ⟨A.image f,by simp only [size,card_image_of_injOn inj],diagonal _ ?_⟩
  intro z hz0 y hy0 hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hz0
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hy0
  obtain ⟨x,hx,e⟩ := mem_image.mp hx
  have eq : ((x+y:ℕ) : ZMod m) = ((z+z:ℕ) : ZMod m) := by
    rw [Nat.cast_add,Nat.cast_add]
    exact eq_sub_iff_add_eq.mp e
  have bx := bd x hx
  have by' := bd y hy
  have bz := bd z hz
  have p := ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).eq_of_lt_of_lt
    (by dsimp [m]; omega) (by dsimp [m]; omega)
  rw [h x hx y hy z hz p]

lemma diagonal_bound (odd : Odd (Fintype.card G)) {X : Finset G} {a : ℝ} (ha : 10 ≤ a)
    (den : 2*exp (-(a^2)) ≤ size X / (Fintype.card G:ℝ)) (diag : triples X = size X) :
    (Fintype.card G:ℝ) ≤ exp (10^102*a^11*log a) := by
  have h : exp (-(10^102*a^11*log a))*(Fintype.card G:ℝ)^2 ≤ triples X := by
    rw [mul_comm]
    exact odd_group odd X ha den
  rw [diag] at h
  have b := size_mono (subset_univ X)
  rw [show size (univ : Finset G) = (Fintype.card G:ℝ) by simp [size]] at b
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card G:ℝ) by positivity)
  rw [←sq]
  exact Paid.neg_bound.mpr (h.trans b)

theorem interval_raw {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ} (bd : ∀ x ∈ A, x ≤ n)
    (h : NoThree A) {a : ℝ} (ha : 10 ≤ a)
    (den : 6*exp (-(a^2))*(n:ℝ) ≤ size A) :
    log (n:ℝ) ≤ 10^102*a^11*log a := by
  obtain ⟨X,e,d⟩ := embed_interval A bd h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have o : Odd (Fintype.card (ZMod (2*n+1))) := by rw [ZMod.card]; exact ⟨n,rfl⟩
  have t : 2*exp (-(a^2)) ≤ size X / (Fintype.card (ZMod (2*n+1)):ℝ) := by
    rw [e,ZMod.card,le_div_iff₀ (by positivity)]
    push_cast
    linarith only [den,mul_le_mul_of_nonneg_left hn' (exp_pos (-(a^2))).le]
  have z := diagonal_bound o ha t d
  rw [ZMod.card] at z
  push_cast at z
  exact (log_le_iff_le_exp (by linarith : 0 < (n:ℝ))).mpr (by linarith)

#print axioms interval_raw
end ShiftRoth
