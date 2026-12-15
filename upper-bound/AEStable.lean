import AEGreedy
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]

lemma close_char {W U : Finset G} (hw : W.Nonempty) (sub : W ⊆ U)
    {x : G} (shift : ∀ z ∈ W, z+x ∈ U)
    (h : 100000000*size U ≤ 100000001*size W) :
    baseAt W x := by
  intro χ big
  let T := W.image (fun z => z+x)
  have inj : Function.Injective (fun z : G => z+x) := add_left_injective x
  have st : T ⊆ U := by
    intro z hz
    obtain ⟨w,hw',rfl⟩ := mem_image.mp hz
    exact shift w hw'
  have eq : size T = size W := by simp only [T,size,card_image_of_injective _ inj]
  have gap (S : Finset G) (u : S ⊆ U) :
      ‖(∑ i ∈ U, χ i) - (∑ i ∈ S, χ i)‖ ≤ size U - size S := by
    rw [←sum_sdiff_eq_sub u]
    apply le_trans (norm_sum_le _ _)
    simp_rw [char_norm]
    simp [size,card_sdiff_of_subset u,Nat.cast_sub (card_le_card u)]
  have a := (norm_sub_le ((∑ i ∈ U, χ i) - (∑ i ∈ W, χ i))
      ((∑ i ∈ U, χ i) - (∑ i ∈ T, χ i))).trans
        (add_le_add (gap W sub) (gap T st))
  have p : (∑ y ∈ T, χ y) = (∑ y ∈ W, χ y)*χ x := by
    unfold T
    rw [sum_image inj.injOn,sum_mul]
    exact sum_congr rfl fun y _ => χ.map_add_eq_mul y x
  rw [sub_sub_sub_cancel_left,p,←mul_sub_one,←spec_sum hw,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (size_nonneg W),eq] at a
  have q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left big (size_nonneg W))
    (norm_nonneg (χ x-1))
  apply le_of_mul_le_mul_left _ (size_pos.mpr hw)
  linarith only [q,a,h,size_nonneg W]

#print axioms close_char
end ShiftRoth
