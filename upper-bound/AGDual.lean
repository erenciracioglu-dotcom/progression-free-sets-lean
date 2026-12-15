import AGWide
import AFTerminal
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {G : Type*} [AddCommGroup G] {S T M W V X : Finset G}
variable {θ e B l r : ℝ} {m : ℕ}

def domain (W V : Finset G) (x : G) := translate V (-x) ×ˢ translate W (-x)

lemma in_window {A : Finset G} {a x t : G} (f : ∀ y ∈ A, y+a ∈ W)
    (h : t ∈ A) : t-(x-a) ∈ translate W (-x) :=
  mem_image.mpr ⟨t+a,f _ h,by abel⟩

theorem dual_sample (hw : W.Nonempty) (hv : V.Nonempty) (hx : X.Nonempty)
    (sym : Sym S) (par : Tune e B θ m)
    (c : size W*size V*exp (-((m:ℝ)*(e*B))) ≤ e*(l*r)/1000)
    (pl : 0 < l) (pr : 0 < r)
    (P Q : G → Finset G)
    (src : ∀ x ∈ X, P x ⊆ T ∧ Q x ⊆ M ∧ l ≤ size (P x) ∧ r ≤ size (Q x) ∧
      (∀ y ∈ P x, y+x ∈ W) ∧ (∀ z ∈ Q x, z+x ∈ V) ∧ failFrac S (P x) (Q x) ≤ θ) :
    ∃ Z ⊆ X, ∃ a ∈ Z, size X*((l*r)^m*(e/2)) ≤ (size W*size V)^m * size Z ∧
      ∀ x ∈ Z, Wide S (P a) (Q a) (P x) (Q x) θ e B m (x-a) := by
  have pe := par.pos
  let C := fun x => successLists S (P x) (Q x) (domain W V x) θ e B (l*r) m
  let I := fun x => (C x).image (paired x)
  have sub : ∀ x ∈ X, I x ⊆ lists W V m := by
    intro x h b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    obtain ⟨_,_,_,_,a,d,_⟩ := src x h
    obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp hu).1
    exact mem_product.mpr ⟨shifted_good a i,shifted_good d j⟩
  have lower : ∀ x ∈ X, (l*r)^m*(e/2) ≤ size (I x) := by
    intro x h
    obtain ⟨_,_,t,g,_,_,a⟩ := src x h
    have pay : size (domain W V x)*exp (-((m:ℝ)*(e*B))) ≤ e*(l*r)/1000 := by
      rwa [domain,size_product,size_translate,size_translate,mul_comm (size V)]
    rw [show size (I x) = size (C x) by simp only [size,I,card_image_of_injective _ (paired_inj x)]]
    apply le_trans _ (good_lists (size_pos.mp (pl.trans_le t)) (size_pos.mp (pr.trans_le g))
      sym par (mul_pos pl pr) pay a)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul t g pr.le (size_nonneg _)) m) (by positivity)
  obtain ⟨w,_,Z,zs,zn,count,use⟩ := common_ne hx (lists_ne hw hv m) I
    (show 0 < (l*r)^m*(e/2) by positivity) sub lower
  obtain ⟨a,ha⟩ := zn
  rw [lists_size] at count
  refine ⟨Z,zs,a,ha,count,?_⟩
  intro x hx'
  obtain ⟨u,hu,eu⟩ := mem_image.mp (use x hx')
  obtain ⟨v,hv',ev⟩ := mem_image.mp (use a ha)
  obtain ⟨_,_,t,g,o,d,_⟩ := src a (zs ha)
  have pa := size_pos.mp (pl.trans_le t)
  have qa := size_pos.mp (pr.trans_le g)
  refine wide pa qa pe ?_ (eu.trans ev.symm) hu hv' ?_
  · intro b hb
    obtain ⟨i,j⟩ := mem_product.mp hb
    exact mem_product.mpr ⟨in_window d i,in_window o j⟩
  · rw [mul_comm (size (Q a))]
    exact mul_le_mul t g pr.le (size_nonneg _)

#print axioms dual_sample
end ShiftRoth.Pair.Moving
