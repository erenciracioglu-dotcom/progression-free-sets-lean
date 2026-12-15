import AEStable
import AETransfer
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]

def ball (Γ : Finset (CharG G)) (r : ℝ) := univ.filter (smallAt Γ r)
variable {Γ Λ : Finset (CharG G)} {r s t : ℝ} {x y : G}

@[simp] lemma mem_ball : x ∈ ball Γ r ↔ smallAt Γ r x := by simp [ball]
lemma ball_zero (Γ : Finset (CharG G)) (hr : 0 ≤ r) : 0 ∈ ball Γ r := by
  apply mem_ball.mpr
  intro χ _
  simpa only [χ.map_zero_eq_one,sub_self,norm_zero] using hr

lemma ball_ne (Γ : Finset (CharG G)) (hr : 0 ≤ r) : (ball Γ r).Nonempty :=
  ⟨0,ball_zero _ hr⟩

lemma ball_mono (Γ : Finset (CharG G)) (h : r ≤ s) : ball Γ r ⊆ ball Γ s :=
  fun _ hx => mem_ball.mpr fun χ hχ => (mem_ball.mp hx χ hχ).trans h

lemma ball_reduce (h : Γ ⊆ Λ) (u : r ≤ s) : ball Λ r ⊆ ball Γ s :=
  fun _ hx => mem_ball.mpr fun χ hχ => (mem_ball.mp hx χ (h hχ)).trans u

lemma ball_sym (Γ : Finset (CharG G)) (r : ℝ) : Sym (ball Γ r) := by
  intro x hx
  apply mem_ball.mpr
  intro χ hχ
  rw [char_neg,show conj (χ x)-1 = conj (χ x-1) by simp,Complex.norm_conj]
  exact mem_ball.mp hx χ hχ

lemma ball_sub (hx : x ∈ ball Γ r) (hy : y ∈ ball Γ s) (h : r+s ≤ t) :
    x-y ∈ ball Γ t := by
  apply mem_ball.mpr
  intro χ hχ
  rw [char_dist]
  have a := norm_sub_le (χ x-1) (χ y-1)
  rw [sub_sub_sub_cancel_right] at a
  exact a.trans ((add_le_add (mem_ball.mp hx χ hχ) (mem_ball.mp hy χ hχ)).trans h)

lemma ball_add (hx : x ∈ ball Γ r) (hy : y ∈ ball Γ s) (h : r+s ≤ t) :
    x+y ∈ ball Γ t := by
  simpa only [sub_neg_eq_add] using ball_sub hx (ball_sym _ _ _ hy) h

lemma ball_sum {I : Type*} {w : I → G} (S : Finset I)
    (h : ∀ i ∈ S, w i ∈ ball Γ r) : (∑ i ∈ S, w i) ∈ ball Γ (size S*r) := by
  induction S using Finset.induction_on with
  | empty => simpa [size] using ball_zero Γ (le_refl (0:ℝ))
  | insert i S hi ih =>
    rw [sum_insert hi]
    apply ball_add (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))
    simp only [size,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

lemma ball_room {m : ℕ} {Z : Finset G} (h : Z ⊆ ball Γ r) (u : r+(m:ℝ)*s ≤ t) :
    Room Z (ball Γ s) (ball Γ t) m := by
  intro w hw x hx
  have a := ball_sum (Γ:=Γ) (r:=s) (w:=w) univ fun i _ => mem_seqs.mp hw i
  simp [size] at a
  exact ball_sub (h hx) (mem_ball.mpr a) u

end ShiftRoth
