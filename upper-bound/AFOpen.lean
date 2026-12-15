import AFPack
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical


lemma weak_num {x y J b : ℝ} (hy : 0 ≤ y) (hj : 100 ≤ J)
    (p : Paid x y (J+J)) (h : 20*J ≤ b) :
    x*exp (-b) ≤ y/32 := by
  rw [← two_mul] at p
  have i := cost_numeric hy hj p (c:= -b) (by linarith)
  linarith

variable {G : Type*} [AddCommGroup G] {S Q D T M X P R : Finset G}
    {J C c h θ B t K : ℝ} {m : ℕ}

structure Selected (S Q T M X P R : Finset G) (θ B c h : ℝ) (m : ℕ) : Prop where
  nx : X.Nonempty
  loc : Located Q X
  sub : X ⊆ (Q ×ˢ Q).image (fun p => p.1 - p.2)
  amount : Paid (size Q) (size X) h
  p : P ⊆ T
  r : R ⊆ M
  left : Paid (size T) (size P) c
  right : Paid (size M) (size R) c
  wide : ∀ d ∈ X, Wide S T M P R θ B m d

theorem select_shifts (pk : Packed S Q T M θ c C h) (fin : Fine S T M t)
    (g : Zone D Q T M) (s : Sym Q) (hJ : 100 ≤ J) (th : 0 < θ)
    (l : Paid (size D) (size T) J) (r : Paid (size D) (size M) J)
    (pm : 0 < m) (lm : 20*J ≤ m*B) :
    ∃ X P R, Selected S Q T M X P R θ B c (h+(2+m*((C+c)+(C+c)))) m := by
  obtain ⟨Z,W,V,f⟩ := pk
  obtain ⟨hw,hv,P,R,src⟩ := f.sources fin.ft fin.fm
  have pl := core_pos c fin.ft
  have pr := core_pos c fin.fm
  have cost := weak_num (mul_nonneg (size_nonneg _) (size_nonneg _)) hJ
    (r.prod l (size_nonneg _) (size_nonneg _)) lm
  obtain ⟨Y,y,a,ha,syz,e⟩ := dual_sample fin.ft fin.fm hw hv f.nx pm th cost fin.both pl pr P R src
    (by
      intro a ha x hx z hz
      obtain ⟨i,j⟩ := mem_product.mp hz
      exact mem_product.mpr ⟨g.offsets f.whereX ha hx (mem_union.mpr (.inr i)),
        g.offsets f.whereX ha hx (mem_union.mpr (.inl j))⟩)
  obtain ⟨eq,ne,sub,loc⟩ := shift_subset s f.whereX y ha
  obtain ⟨pt,rm,u,v,_⟩ := src _ (y ha)
  refine ⟨_,P a,R a,ne,loc,sub,?_,pt,rm,Paid.neg_bound.mpr u,Paid.neg_bound.mpr v,?_⟩
  · rw [eq]
    exact f.amount.trans (Paid.sample (mul_pos pl pr) (size_nonneg _)
      ((f.left.trans (Paid.exp_mul _ c)).prod (f.right.trans (Paid.exp_mul _ c))
        pl.le (size_nonneg _)) (mul_nonneg (size_nonneg _) (size_nonneg _)) syz)
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact e _ hx

def Small (S X P M : Finset G) (K B : ℝ) :=
  avg X (outside S P (heavy X P (exp K)) M) ≤ exp (-(100*B))

lemma heavy_paid (hx : X.Nonempty) (sub : P ⊆ T) (K : ℝ) :
    Paid (size (heavy X P (exp K))) (size T) K := by
  unfold Paid
  rw [mul_comm (exp K)]
  exact (heavy_bound hx (exp_pos K) P).trans
    (mul_le_mul_of_nonneg_right (size_mono sub) (exp_pos _).le)

theorem Selected.shrink (f : Selected S Q T M X P R θ B c h m)
    (ht : T.Nonempty) (hm : M.Nonempty)
    (th : 0 < θ) (up : θ ≤ 1/1000000) (hb : 1 ≤ B) (le : B ≤ m*θ)
    (a : Small S X P M K B) (b : Small S X R T K B) :
    Packed S Q T M (100000*θ) (c+3000*B) K (h+2) := by
  obtain ⟨Z,z,nz,sz,k⟩ := compress (size_pos.mp (f.left.pos (size_pos.mpr ht)))
    (size_pos.mp (f.right.pos (size_pos.mpr hm))) ht hm f.nx th up hb le f.wide a b
  obtain ⟨w,i⟩ := f.loc
  refine ⟨Z,_,_,nz,⟨w,fun _ hx => i _ (z hx)⟩,f.amount.trans
    (Paid.by_factor (size_nonneg _) (b:=2) (by linarith only [sz]) (by norm_num)),
    heavy_paid f.nx f.p K,heavy_paid f.nx f.r K,?_⟩
  intro d hd
  obtain ⟨U,V,u,v,r,s,j,l,o⟩ := k d hd
  exact ⟨U,V,u.trans f.p,v.trans f.r,f.left.trans r,f.right.trans s,j,l,o⟩

#print axioms select_shifts
#print axioms Selected.shrink
end ShiftRoth.Pair
