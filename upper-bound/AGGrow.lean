import AGMass
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {G : Type*} [AddCommGroup G] [Fintype G] {X M W : Finset G} {P : G → Finset G}
  {a : G} {b g w t u v η : ℝ}

lemma outside_large (hx : X.Nonempty) (hp : ∀ x ∈ X, (P x).Nonempty) (hm : M.Nonempty)
    {F : G → ℝ} (h : η ≤ spreadAvg (level F w) X P W M a) :
    size (pool X P)*η ≤ size (lit X P a W) ∧
      size (lit X P a W)*size M*η ≤ pairSum (lit X P a W) M
        (fun i j => flag (w ≤ F (label a i-j))) := by
  have eq := mul_le_mul_of_nonneg_left h (mul_nonneg (size_nonneg (pool X P)) (size_nonneg M))
  rw [outside_eq hx hp hm] at eq
  simp only [mem_level] at eq
  constructor
  · apply le_of_mul_le_mul_right _ (size_pos.mpr hm)
    have d := eq.trans (pair_bound fun _ _ _ _ => flag_le _)
    linarith only [d]
  have t := size_mono (show lit X P a W ⊆ pool X P from filter_subset _ _)
  by_cases z : 0 ≤ η
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right t (size_nonneg _)) z) eq
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (size_nonneg _) (size_nonneg _))
    (le_of_not_ge z)).trans (pair_nonneg fun _ _ _ _ => flag_nn _)

variable {A : Finset G} {n : ℕ}

theorem grow (hx : X.Nonempty) (hp : ∀ x ∈ X, (P x).Nonempty) (hm : M.Nonempty)
    (ha : A.Nonempty) (hb : 0 < b) (hg : 0 < g) (pe : 0 < η)
    (hw : 0 ≤ w) (hu : 0 < u) (hv : 0 ≤ v) (ht : 1 ≤ t)
    (tiny : 40000000000*(10^8*t)*v^n ≤ 1) (mom : u^n ≤ η*w^n)
    (high : η ≤ spreadAvg (level (corr A b) w) X P (heavy X P a g) M a) :
    ∃ U ⊆ (pool X P).image (label a), ∃ N ⊆ M,
      g*η*((size A/b)*u)^n/8 ≤ size U ∧ size M*((size A/b)*u)^n/8 ≤ size N ∧
      Fine (level (corr A b) (v*u)) U N t := by
  let V := lit X P a (heavy X P a g)
  obtain ⟨c,d⟩ := outside_large (F:=corr A b) (w:=w) (W:=heavy X P a g) hx hp hm high
  have hn : V.Nonempty := size_pos.mp ((mul_pos (size_pos.mpr (pool_ne hx hp)) pe).trans_le c)
  have top := success_moment (label a) (F:=corr A b) (fun i => corr_nn A hb.le i) hw d mom
  obtain ⟨U,uu,N,nn,lu,ln,ok⟩ := sift_fine hn hm (label a) ha hb hu hv ht tiny top
  have sub : U ⊆ pool X P := uu.trans (filter_subset _ _)
  have lim : ∀ i ∈ U, g*reps (pool X P) (label a) (label a i) ≤ size (pool X P) := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp (uu hi)
    exact le_of_not_ge (fun l => b (mem_filter.mpr ⟨mem_image_of_mem _ a,l⟩))
  refine ⟨_,image_mono (label a) sub,N,nn,?_,ln,ok⟩
  apply le_of_mul_le_mul_right _ (size_pos.mpr (pool_ne hx hp))
  apply le_trans _ (large_image (label a) sub lim hg.le)
  change _ ≤ size V at c
  have pc : 0 ≤ (size A/b*u)^n :=
    pow_nonneg (mul_nonneg (div_nonneg (size_nonneg _) hb.le) hu.le) n
  linarith only [mul_le_mul_of_nonneg_left lu hg.le,
    mul_le_mul_of_nonneg_right c (mul_nonneg hg.le pc)]

#print axioms grow
end ShiftRoth.Pair.Moving
