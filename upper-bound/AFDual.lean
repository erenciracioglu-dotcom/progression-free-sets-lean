import AFWide
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G : Type*} [AddCommGroup G] {S T M D W V X : Finset G}
variable {θ B l r : ℝ} {m : ℕ}

theorem dual_sample (ht : T.Nonempty) (hm : M.Nonempty) (hw : W.Nonempty)
    (hv : V.Nonempty) (hx : X.Nonempty) (pos : 0 < m) (th : 0 < θ)
    (c : size D*size D*exp (-((m:ℝ)*B)) ≤ size M*size T/32)
    (rows : Both S T M (1/10000)) (pl : 0 < l) (pr : 0 < r)
    (P Q : G → Finset G)
    (src : ∀ x ∈ X, P x ⊆ T ∧ Q x ⊆ M ∧ l ≤ size (P x) ∧ r ≤ size (Q x) ∧
      (∀ y ∈ P x, y+x ∈ W) ∧ (∀ z ∈ Q x, z+x ∈ V) ∧ failFrac S (P x) (Q x) ≤ θ)
    (guard : ∀ a ∈ X, ∀ x ∈ X, ∀ t ∈ M ×ˢ T, offset (a-x) t ∈ D ×ˢ D) :
    ∃ Z ⊆ X, ∃ a ∈ Z, size X*((l*r)^m/2) ≤ (size W*size V)^m * size Z ∧
      ∀ x ∈ Z, Wide S T M (P a) (Q a) θ B m (a-x) := by
  let C := fun x => successLists S D T M (P x) (Q x) θ B m
  let I := fun x => (C x).image (paired x)
  have sub : ∀ x ∈ X, I x ⊆ lists W V m := by
    intro x h b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    obtain ⟨_,_,_,_,a,d,_⟩ := src x h
    obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp hu).1
    exact mem_product.mpr ⟨shifted_good a i,shifted_good d j⟩
  have lower : ∀ x ∈ X, (l*r)^m/2 ≤ size (I x) := by
    intro x h
    obtain ⟨_,_,t,g,_,_,a⟩ := src x h
    rw [show size (I x) = size (C x) by simp only [size,I,card_image_of_injective _ (paired_inj x)]]
    apply le_trans _ (good_lists (size_pos.mp (pl.trans_le t)) (size_pos.mp (pr.trans_le g)) ht hm pos th c a)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul t g pr.le (size_nonneg _)) m) (by norm_num)
  obtain ⟨w,_,Z,zs,zn,count,use⟩ := common_ne hx (lists_ne hw hv m) I
    (show 0 < (l*r)^m/2 by positivity) sub lower
  obtain ⟨a,ha⟩ := zn
  rw [lists_size] at count
  refine ⟨Z,zs,a,ha,count,?_⟩
  intro x hx'
  obtain ⟨u,hu,eu⟩ := mem_image.mp (use a ha)
  obtain ⟨v,hv',ev⟩ := mem_image.mp (use x hx')
  have h := src x (zs hx')
  obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp hv').1
  exact wide ht hm pos rows (guard a (zs ha) x (zs hx')) (eu.trans ev.symm) hu
    (mem_product.mpr ⟨mem_seqs.mpr fun k => h.1 (mem_seqs.mp i k),
      mem_seqs.mpr fun k => h.2.1 (mem_seqs.mp j k)⟩)

#print axioms dual_sample
end ShiftRoth.Pair
