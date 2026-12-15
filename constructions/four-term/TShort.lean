import TTransfer
noncomputable section
namespace DropFour
open Finset
variable {N U : ℕ} {T : Finset ℕ}

lemma truncate_interval (hN : 0 < N) (hU : N ≤ U) (h : T ⊆ Icc 1 U) (p : Free4 T) :
    ∃ F : Finset ℕ, F ⊆ Icc 1 N ∧ Free4 F ∧ N*T.card ≤ 2*U*F.card := by
  let slices := range (U/N+1)
  let A := fun i => T.filter (fun x => x/N = i)
  have hm : Set.MapsTo (fun x => x/N) ↑T ↑slices := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (h hi)).2))
  obtain ⟨i,_,hb⟩ := exists_max_image slices (fun j => (A j).card)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have len : T.card ≤ (U/N+1)*(A i).card := by
    rw [card_eq_sum_card_fiberwise hm]
    have k := sum_le_card_nsmul slices (fun j => (A j).card) (A i).card hb
    rw [smul_eq_mul,show slices.card = _ from card_range _] at k
    exact k
  let f := fun x : ℕ => (x-N*i)+1
  have e (x : ℕ) (hx : x ∈ A i) : x ∈ T ∧ f x ≤ N ∧ x+1 = f x + N*i := by
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have u := Nat.mod_add_div x N
    rw [b] at u
    have hn := Nat.mod_lt x hN
    unfold f
    exact ⟨a,by omega,by omega⟩
  refine ⟨(A i).image f,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr ⟨by unfold f; omega,(e _ hx).2.1⟩
  · intro a ha b ha' c hc d hd he hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    obtain ⟨rp,_,re⟩ := e r hr
    obtain ⟨xp,_,xe⟩ := e x hx
    obtain ⟨yp,_,ye⟩ := e y hy
    obtain ⟨zp,_,ze⟩ := e z hz
    exact congrArg f (p x xp y yp z zp r rp (by omega) (by omega))
  · have inj : Set.InjOn f ↑(A i) := by
      intro x hx y hy he
      have h1 := (e x hx).2.2
      have h2 := (e y hy).2.2
      omega
    rw [card_image_of_injOn inj]
    apply le_trans (Nat.mul_le_mul_left _ len)
    rw [← mul_assoc,Nat.mul_add,Nat.mul_one]
    exact Nat.mul_le_mul_right _ (by have := Nat.mul_div_le U N; omega)

#print axioms truncate_interval
end DropFour
