import AHSift
import AGGrow
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G I : Type*} [AddCommGroup G] [Fintype G]
variable {X : Finset I} {M : Finset G} {t u v b w : ℝ}

lemma sym (h : G → ℝ) (b w : ℝ) : Sym (level (kernel h b) w) := by
  intro x hx
  have e : diffK h (-x) = diffK h x := by simpa using diff_even h 0 x
  rw [mem_level,kernel,e]
  rw [mem_level,kernel] at hx
  exact hx

theorem sift_fine {h : G → ℝ} {g : ℝ} (hx : X.Nonempty) (hm : M.Nonempty) (x : I → G)
    (bh : Bound h b g) (hu : 1 ≤ u) (hv : 0 ≤ v) (ht : 1 ≤ t)
    {n : ℕ} (tiny : 40000000000*(10^12*t)*v^n ≤ 1)
    (large : size X*size M*u^n ≤ pairSum X M (fun i j => kernel h b (x i-j)^n)) :
    ∃ U ⊆ X, ∃ N ⊆ M, size X*exp (-(n*g))/16 ≤ size U ∧
      size M*exp (-(n*g))/16 ≤ size N ∧ Fine (level (kernel h b) (v*u)) (U.image x) N t := by
  have h0 : 0 < t := by linarith
  obtain ⟨L,sl,R,sr,l,r,bad⟩ := sift bh hx hm x hu hv
    (by positivity : 0 < 10^12*t) tiny large
  have pl := size_pos.mp ((div_pos (mul_pos (size_pos.mpr hx) (exp_pos _)) (by norm_num)).trans_le l)
  have pr := size_pos.mp ((div_pos (mul_pos (size_pos.mpr hm) (exp_pos _)) (by norm_num)).trans_le r)
  have z := bad_lim (F:=kernel h b) (x:=x) (w:=v*u) pl pr ht (by linarith only [bad])
  obtain ⟨U,hU,N,hN,lu,ln,ok⟩ := prune_labels (sym _ _ _) pl pr ht z
  exact ⟨U,hU.trans sl,N,hN.trans sr,by linarith only [l,lu],by linarith only [r,ln],ok⟩

variable {X : Finset G} {P : G → Finset G} {a : G} {η g : ℝ} {n : ℕ}
theorem grow {d : ℝ} {h : G → ℝ} (hx : X.Nonempty) (hp : ∀ x ∈ X, (P x).Nonempty) (hm : M.Nonempty)
    (bh : Bound h b d) (hg : 0 < g) (pe : 0 < η)
    (hw : 0 ≤ w) (hu : 1 ≤ u) (hv : 0 ≤ v) (ht : 1 ≤ t)
    (tiny : 40000000000*(10^12*t)*v^n ≤ 1) (mom : u^n ≤ η*w^n)
    (high : η ≤ Moving.spreadAvg (level (kernel h b) w) X P (Moving.heavy X P a g) M a) :
    ∃ U ⊆ (Moving.pool X P).image (Moving.label a), ∃ N ⊆ M,
      g*η*exp (-(n*d))/16 ≤ size U ∧ size M*exp (-(n*d))/16 ≤ size N ∧
      Fine (level (kernel h b) (v*u)) U N t := by
  let V := Moving.lit X P a (Moving.heavy X P a g)
  obtain ⟨c,d0⟩ := Moving.outside_large (F:=kernel h b) (w:=w) (W:=Moving.heavy X P a g) hx hp hm high
  have hn : V.Nonempty := size_pos.mp ((mul_pos (size_pos.mpr (Moving.pool_ne hx hp)) pe).trans_le c)
  have top := success_moment (Moving.label a) (F:=kernel h b) bh.kn hw d0 mom
  obtain ⟨U,uu,N,nn,lu,ln,ok⟩ := sift_fine hn hm (Moving.label a) bh hu hv ht tiny top
  have sub : U ⊆ Moving.pool X P := uu.trans (filter_subset _ _)
  have lim : ∀ i ∈ U, g*reps (Moving.pool X P) (Moving.label a) (Moving.label a i) ≤ size (Moving.pool X P) := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp (uu hi)
    exact le_of_not_ge (fun l => b (mem_filter.mpr ⟨mem_image_of_mem _ a,l⟩))
  refine ⟨_,image_mono (Moving.label a) sub,N,nn,?_,ln,ok⟩
  apply le_of_mul_le_mul_right _ (size_pos.mpr (Moving.pool_ne hx hp))
  apply le_trans _ (large_image (Moving.label a) sub lim hg.le)
  change _ ≤ size V at c
  have pc := (exp_pos (-((n:ℝ)*d))).le
  linarith only [mul_le_mul_of_nonneg_left lu hg.le,
    mul_le_mul_of_nonneg_right c (mul_nonneg hg.le pc)]


#print axioms grow
end ShiftRoth.Pair.Optimize

