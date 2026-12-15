import AFDual
import AFHold
import AFTerminal
import AFGrow
import AECount
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical


variable {G : Type*} [AddCommGroup G] {S Q D T M W V X Z : Finset G}
  {θ c C h t B : ℝ}

def Zone (D Q T M : Finset G) :=
  ∀ z ∈ T ∪ M, ∀ x ∈ Q, ∀ y ∈ Q, z+(x-y) ∈ D

def Located (Q X : Finset G) := ∃ a, ∀ x ∈ X, a-x ∈ Q

lemma Zone.offsets (g : Zone D Q T M) (p : Located Q X)
    {a x z : G} (ha : a ∈ X) (hx : x ∈ X) (hz : z ∈ T ∪ M) :
    z-(a-x) ∈ D := by
  obtain ⟨w,q⟩ := p
  convert g z hz _ (q a ha) _ (q x hx) using 1
  abel

structure Package (S Q T M X W V : Finset G) (θ c C h : ℝ) : Prop where
  nx : X.Nonempty
  whereX : Located Q X
  amount : Paid (size Q) (size X) h
  left : Paid (size W) (size T) C
  right : Paid (size V) (size M) C
  sets : ∀ x ∈ X, ∃ P R, Fits S T M W V θ c x P R

def Packed (S Q T M : Finset G) (θ c C h : ℝ) :=
  ∃ X W V, Package S Q T M X W V θ c C h

lemma initial (fin : Fine S T M t) (g : Zone D Q T M)
    (sym : Sym Q) (q : (0:G) ∈ Q)
    (a : Paid (size D) (size T) C) (b : Paid (size D) (size M) C) :
    Packed S Q T M (eps t) 0 C 0 := by
  refine ⟨Q,D,D,⟨0,q⟩,⟨0,fun x hx => by simpa using sym x hx⟩,
    Paid.refl _,a,b,fun x hx => ⟨T,M,Subset.rfl,Subset.rfl,Paid.refl _,Paid.refl _,?_,?_,fin.dense⟩⟩
  · intro y hy
    simpa using g y (mem_union.mpr (.inl hy)) x hx 0 q
  · intro y hy
    simpa using g y (mem_union.mpr (.inr hy)) x hx 0 q

def core (c : ℝ) (T : Finset G) := exp (-c)*size T

omit [AddCommGroup G] in
lemma core_pos (c : ℝ) (ht : T.Nonempty) : 0 < core c T :=
  mul_pos (exp_pos _) (size_pos.mpr ht)

lemma Package.sources (p : Package S Q T M X W V θ c C h)
    (ht : T.Nonempty) (hm : M.Nonempty) :
    W.Nonempty ∧ V.Nonempty ∧ ∃ P R : G → Finset G,
    ∀ x ∈ X, P x ⊆ T ∧ R x ⊆ M ∧ core c T ≤ size (P x) ∧ core c M ≤ size (R x) ∧
      (∀ y ∈ P x, y+x ∈ W) ∧ (∀ z ∈ R x, z+x ∈ V) ∧ failFrac S (P x) (R x) ≤ θ := by
  choose! P R f using p.sets
  obtain ⟨x,hx⟩ := p.nx
  obtain ⟨_,_,i,j,a,b,_⟩ := f x hx
  obtain ⟨y,hy⟩ := size_pos.mp (i.pos (size_pos.mpr ht))
  obtain ⟨z,hz⟩ := size_pos.mp (j.pos (size_pos.mpr hm))
  refine ⟨⟨_,a y hy⟩,⟨_,b z hz⟩,P,R,?_⟩
  intro u hu
  obtain ⟨r,s,e,d,o,k,l⟩ := f u hu
  exact ⟨r,s,Paid.neg_bound.mp e,Paid.neg_bound.mp d,o,k,l⟩

def Match (S Q T M : Finset G) (c h : ℝ) :=
  ∃ Y ⊆ T, ∃ H ⊆ M, Y.Nonempty ∧ H.Nonempty ∧
    Paid (size T) (size Y) c ∧ Paid (size M) (size H) c ∧
    ∃ Z ⊆ Q, ∃ a ∈ Z, Paid (size Q) (size Z) h ∧
      ∀ x ∈ Z, 9999/10000 ≤ rate S Y H (x-a)

lemma Match.relax {u v : ℝ} (p : Match S Q T M c h) (i : c ≤ u) (j : h ≤ v) :
    Match S Q T M u v := by
  obtain ⟨Y,yt,H,hm,yn,hn,y,r,Z,z,a,k,e,d⟩ := p
  exact ⟨Y,yt,H,hm,yn,hn,y.relax (size_nonneg _) i,r.relax (size_nonneg _) i,
    Z,z,a,k,e.relax (size_nonneg _) j,d⟩

lemma Located.inside (p : Located Q X) (s : Sym Q) (z : Z ⊆ X)
    {a : G} (ha : a ∈ Z) {f : G → Prop} (ok : ∀ x ∈ Z, f (x-a)) :
    ∃ U ⊆ Q, ∃ b ∈ U, size U = size Z ∧ ∀ x ∈ U, f (x-b) := by
  obtain ⟨w,r⟩ := p
  refine ⟨Z.image (fun x => x-w),?_,a-w,mem_image.mpr ⟨a,ha,rfl⟩,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    simpa using s _ (r x (z hx))
  · unfold size
    rw [card_image_of_injective _ (fun a b h => sub_left_inj.mp h)]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [sub_sub_sub_cancel_right]
    exact ok _ hx

end ShiftRoth.Pair
