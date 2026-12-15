import AEGlobal
import Mathlib.GroupTheory.OrderOfElement
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]

lemma double_odd (h : Odd (Fintype.card G)) : ∃ e : G ≃+ G, ∀ x, e x = x+x := by
  obtain ⟨k,hk⟩ := h
  have inv (x : G) : -(k • (x+x)) = x := by
    have eq : Fintype.card G • x = 0 := card_nsmul_eq_zero
    rw [hk,mul_comm 2 k,add_smul,one_smul,mul_smul,two_smul] at eq
    exact neg_eq_of_add_eq_zero_right eq
  let f : G →+ G := ⟨⟨fun x => x+x,zero_add _⟩,fun x y => by dsimp; abel⟩
  have inj : Function.Injective f := by
    intro x y e
    exact (inv x).symm.trans ((congrArg (fun z => -(k • z)) e).trans (inv y))
  exact ⟨AddEquiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun _ => rfl⟩

theorem odd_group (h : Odd (Fintype.card G)) (E : Finset G) {a : ℝ} (ha : 10 ≤ a)
    (hd : 2*exp (-(a^2)) ≤ size E / (Fintype.card G:ℝ)) :
    (Fintype.card G:ℝ)^2 * exp (-(10^102*a^11*log a)) ≤
      ∑ z ∈ E, ∑ y ∈ E, flag (z+z-y ∈ E) := by
  obtain ⟨e,dbl⟩ := double_odd h
  have sc : Scale (a^2) a := ⟨ha,rfl⟩
  rw [mul_comm]
  have u : size (univ : Finset G) = (Fintype.card G:ℝ) := by simp [size]
  rw [←u] at hd ⊢
  exact Paid.neg_bound.mp (supersaturation sc dbl hd)

#print axioms odd_group
end ShiftRoth
