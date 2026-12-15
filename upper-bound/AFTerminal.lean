import AFTuples
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G : Type*} [AddCommGroup G] {S T M W V X D : Finset G}
variable {A R A' : Finset G} {l r : ℝ} {m n : ℕ} {x a : G}

def δ : ℝ := 1/1000000

lemma trans_ne (hp : A.Nonempty) (x : G) : (translate A x).Nonempty :=
  size_pos.mp (by rw [size_translate]; exact size_pos.mpr hp)

lemma dst (hR : R.Nonempty) (hA : A.Nonempty)
    (pos : 0 < m) (pn : 0 < n) (hr : r ≤ size R)
    (inV : ∀ z ∈ R, z+a ∈ V) (inD : ∀ z ∈ R, z-(x-a) ∈ D)
    (h : failFrac S A R ≤ 1/1000000)
    {u : Fin m → G} {v : Fin n → G}
    (p1 : u ∈ tested S A D r δ m) (p2 : u ∈ tested S A' D r δ m)
    (q1 : v ∈ tested S (translate A a) V r δ n)
    (q2 : v ∈ tested S (translate A' x) V r δ n) :
    9999/10000 ≤ rate S A R (x-a) := by
  have d0 : 0 < δ := by norm_num [δ]
  have b1 := abs_le.mp (tested_rate hR pos d0 hr p1 _ inD)
  have b2 := abs_le.mp (tested_rate hR pos d0 hr p2 _ inD)
  have g : ∀ z ∈ R, z- -a ∈ V := by simpa using inV
  have b3 := abs_le.mp (tested_rate hR pn d0 hr q1 (-a) g)
  have b4 := abs_le.mp (tested_rate hR pn d0 hr q2 (-a) g)
  rw [rate_trans,sub_self,rate_fail hA hR] at b3
  rw [rate_trans] at b4
  unfold δ at b1 b2 b3 b4
  linarith only [b1,b2,b3,b4,h]

theorem unequal (ht : T.Nonempty) (hw : W.Nonempty) (hx : X.Nonempty)
    (pos : 0 < m) (pn : 0 < n) (pl : 0 < l) (pr : 0 < r)
    (c1 : 2*size D*(2*exp (-(m:ℝ)*δ^2)) ≤ δ*r)
    (c2 : 2*size V*(2*exp (-(n:ℝ)*δ^2)) ≤ δ*r)
    (P Q : G → Finset G)
    (src : ∀ x ∈ X, P x ⊆ T ∧ Q x ⊆ M ∧ l ≤ size (P x) ∧ r ≤ size (Q x) ∧
      (∀ y ∈ P x, y+x ∈ W) ∧ (∀ z ∈ Q x, z+x ∈ V) ∧ failFrac S (P x) (Q x) ≤ 1/1000000)
    (guard : ∀ a ∈ X, ∀ x ∈ X, ∀ z ∈ M, z-(x-a) ∈ D) :
    ∃ Z ⊆ X, ∃ a ∈ Z, size X*(l^m/2*(l^n/2)) ≤ (size T^m*size W^n)*size Z ∧
      ∀ x ∈ Z, 9999/10000 ≤ rate S (P a) (Q a) (x-a) := by
  let C := fun x => tested S (P x) D r δ m ×ˢ tested S (translate (P x) x) V r δ n
  have sub : ∀ x ∈ X, C x ⊆ seqs T m ×ˢ seqs W n := by
    intro x h b hb
    obtain ⟨u,v⟩ := mem_product.mp hb
    have t := mem_seqs.mp (mem_filter.mp u).1
    have q := mem_seqs.mp (mem_filter.mp v).1
    obtain ⟨p,_,_,_,w,_⟩ := src x h
    refine mem_product.mpr ⟨mem_seqs.mpr (fun i => p (t i)),mem_seqs.mpr (fun i => ?_)⟩
    have y := w _ (translate_mem.mp (q i))
    simpa only [sub_add_cancel] using y
  have low : ∀ x ∈ X, l^m/2*(l^n/2) ≤ size (C x) := by
    intro x h
    obtain ⟨_,_,p,_⟩ := src x h
    have ne := size_pos.mp (pl.trans_le p)
    have d0 : 0 < δ := by norm_num [δ]
    have du : δ ≤ 1 := by norm_num [δ]
    unfold C
    rw [size_product]
    apply mul_le_mul _ _ (by positivity) (size_nonneg _)
    · exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ pl.le p m) (by norm_num)).trans
        (tested_bound ne pr pos d0 du c1)
    have p' : l ≤ size (translate (P x) x) := by rw [size_translate]; exact p
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ pl.le p' n) (by norm_num)).trans
      (tested_bound (trans_ne ne x) pr pn d0 du c2)
  obtain ⟨w,_,Z,zs,zn,count,use⟩ := common_ne hx ((seq_ne ht m).product (seq_ne hw n))
    C (by positivity : 0 < l^m/2*(l^n/2)) sub low
  obtain ⟨a,ha⟩ := zn
  rw [size_product,size_seqs,size_seqs] at count
  refine ⟨Z,zs,a,ha,count,?_⟩
  intro x h
  obtain ⟨_,e,b,c,_,v,z⟩ := src a (zs ha)
  obtain ⟨u1,t1⟩ := mem_product.mp (use a ha)
  obtain ⟨u2,t2⟩ := mem_product.mp (use x h)
  exact dst (size_pos.mp (pr.trans_le c)) (size_pos.mp (pl.trans_le b)) pos pn c v
    (fun i hi => guard a (zs ha) x (zs h) _ (e hi)) z u1 u2 t1 t2

#print axioms unequal
end ShiftRoth.Pair
