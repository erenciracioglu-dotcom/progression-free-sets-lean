import TMerge
noncomputable section
namespace DropFour
variable {X : Type} {A : Scope X} {B : Family X} {F : X → Prop} {η M C : ℝ}

def AuxCost (A : Scope X) (η M C : ℝ) :=
  ampBound A.more.more.cap (payBound M) (BothCost A η C) (sep η)

lemma both_pos (A : Scope X) (he : 0 < η) (hc : 0 ≤ C) : 0 ≤ BothCost A η C :=
  stack_nonneg A.more he (stack_nonneg A he hc)

lemma aux_ge (A : Scope X) (he : 0 < η) (hc : 0 ≤ C) (M : ℝ) :
    BothCost A η C ≤ AuxCost A η M C := by
  have h := amp_pos A.more.more.pos (both_pos A he hc)
    (show 0 < sep η from Qpos _ _)
  have hp : 0 ≤ payBound M := by unfold payBound pBound; positivity
  unfold AuxCost ampBound
  exact le_add_of_nonneg_left (mul_nonneg (by linarith) hp)

theorem aux_score (he : 0 < η) (hu : η ≤ 1) (hm : Ramp M η)
    (v : Valid A B) (g : Bounded A B F C) :
    Good A.more.more (Aux η B F) (AuxCost A η M C) := by
  classical
  obtain ⟨a,ba,ca⟩ := hi_score he hu g
  obtain ⟨b,bb,cb⟩ := sp_score he g
  let p := fun x : Pair X => if Hi η B x then 0 else pay η M x
  let f := fun x : Pair X => if Hi η B x then a x else b x
  have ep : 0 < sep η := Qpos _ _
  have n : ∀ x, Sp η B F x → ¬Hi η B x := fun _ s h => disjoint_aux h s
  have pp : ∀ x, Sp η B F x → sep η ≤ pay η M x := fun _ h => pay_pos he h
  refine combine _ _ p f (both_pos A he g.nonneg) ep (B:=payBound M) ?_ ?_ ?_
  · intro x hx
    unfold p
    rcases hx with h|h
    · rw [ite_eq_left h,abs_zero]
      unfold payBound pBound
      positivity
    · rw [ite_eq_right (n x h)]
      exact pay_le he hm h
  · intro x hx
    unfold f
    rcases hx with h|h
    · rw [ite_eq_left h];exact ba _ h
    · rw [ite_eq_right (n x h)];exact bb _ h
  · intro w x y z hw hx hy hz hr ht
    have separate (x y z : Pair X) (hx : Aux η B F x) (hy : Aux η B F y)
        (hz : Aux η B F z) (ht : A.more.more.ap x y z) :
        sep η ≤ p x+p z-2*p y ∨
          (0 ≤ p x+p z-2*p y ∧
            ((Hi η B x ∧ Hi η B y ∧ Hi η B z) ∨
             (Sp η B F x ∧ Sp η B F y ∧ Sp η B F z))) := by
      unfold p
      rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz
      · simp only [ite_eq_left hx,ite_eq_left hy,ite_eq_left hz]
        right
        exact ⟨by linarith,.inl ⟨hx,hy,hz⟩⟩
      · left
        simp only [ite_eq_left hx,ite_eq_left hy,ite_eq_right (n z hz)]
        linarith [pp z hz]
      · exact False.elim (impossible v hx hy hz ht)
      · left
        simp only [ite_eq_left hx,ite_eq_right (n y hy),ite_eq_right (n z hz)]
        linarith [mixed he hm v hz hy hx (Tri.symm ht.1) (Tri.symm ht.2.1)]
      · left
        simp only [ite_eq_right (n x hx),ite_eq_left hy,ite_eq_left hz]
        linarith [pp x hx]
      · left
        simp only [ite_eq_right (n x hx),ite_eq_left hy,ite_eq_right (n z hz)]
        linarith [pp x hx,pp z hz]
      · left
        simp only [ite_eq_right (n x hx),ite_eq_right (n y hy),ite_eq_left hz]
        linarith [mixed he hm v hx hy hz ht.1 ht.2.1]
      · right
        simp only [ite_eq_right (n x hx),ite_eq_right (n y hy),ite_eq_right (n z hz)]
        have cv := pay_convex hm hx hy hz ht.1 ht.2.1
        exact ⟨by linarith,.inr ⟨hx,hy,hz⟩⟩
    have g := separate w x y hw hx hy hr
    have j := separate x y z hx hy hz ht
    rcases g with g|⟨h1,g⟩
    · left
      rcases j with j|⟨j,_⟩ <;> linarith
    rcases j with j|⟨h2,j⟩
    · left; linarith
    right
    refine ⟨by linarith,?_⟩
    unfold f
    rcases g with ⟨a1,a2,a3⟩|⟨a1,a2,a3⟩ <;>
      rcases j with ⟨a4,_,a5⟩|⟨a4,_,a5⟩
    · simp only [ite_eq_left a1,ite_eq_left a2,ite_eq_left a3,ite_eq_left a5]
      linarith only [h1,h2,ca w x y z a1 a2 a3 a5 hr ht]
    · exact False.elim (disjoint_aux a2 a4)
    · exact False.elim (disjoint_aux a4 a2)
    · simp only [ite_eq_right (n w a1),ite_eq_right (n x a2),ite_eq_right (n y a3),ite_eq_right (n z a5)]
      linarith only [h1,h2,cb w x y z a1 a2 a3 a5 hr ht]
#print axioms aux_score
end DropFour
