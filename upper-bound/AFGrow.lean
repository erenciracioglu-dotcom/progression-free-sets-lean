import AFFine
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G : Type*} [AddCommGroup G] {X P M W S : Finset G} {b g w t u v η : ℝ}

def heavy (X P : Finset G) (g : ℝ) :=
  ((X ×ˢ P).image plus).filter fun z => size X ≤ g * reps (X ×ˢ P) plus z

lemma heavy_bound (hx : X.Nonempty) (hg : 0 < g) (P : Finset G) :
    size (heavy X P g) ≤ size P*g := large_zone hg hx _ (fun _ h => (mem_filter.mp h).2)

def lit (X P W : Finset G) := (X ×ˢ P).filter (fun i => plus i ∉ W)
lemma outside_eq (hx : X.Nonempty) (hp : P.Nonempty) (hm : M.Nonempty) (W S : Finset G) :
    size (X ×ˢ P)*size M*avg X (outside S P W M) =
    pairSum (lit X P W) M (fun i j => flag (plus i - j ∈ S)) := by
  let f := fun i : G × G => fun j : G => spr S W i.1 j i.2
  have h : avg X (outside S P W M) = avg (X ×ˢ P) (fun i => avg M (f i)) := by
    rw [pair_avg_eq]
    exact avg_congr fun _ _ => avg_swap _ _ _
  rw [h,←pair_avg (hx.product hp) hm]
  unfold pairSum lit
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases z : plus i ∈ W
  · simp only [f,spr,spark,plus] at *
    simp [z]
  simp only [f,spr,spark,plus] at *
  simp [z]

variable [Fintype G]
lemma outside_large (hx : X.Nonempty) (hp : P.Nonempty) (hm : M.Nonempty)
    {F : G → ℝ} (h : η ≤ avg X (outside (level F w) P W M)) :
    size (X ×ˢ P)*η ≤ size (lit X P W) ∧
      size (lit X P W)*size M*η ≤ pairSum (lit X P W) M
        (fun i j => flag (w ≤ F (plus i-j))) := by
  have a := mul_le_mul_of_nonneg_left h (mul_nonneg (size_nonneg (X ×ˢ P)) (size_nonneg M))
  rw [outside_eq hx hp hm] at a
  simp only [mem_level] at a
  constructor
  · apply le_of_mul_le_mul_right _ (size_pos.mpr hm)
    have d := a.trans (pair_bound fun _ _ _ _ => flag_le _)
    linarith only [d]
  have t := size_mono (show lit X P W ⊆ X ×ˢ P from filter_subset _ _)
  by_cases z : 0 ≤ η
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right t (size_nonneg _)) z) a
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (size_nonneg _) (size_nonneg _))
    (le_of_not_ge z)).trans (pair_nonneg fun _ _ _ _ => flag_nn _)

variable {A : Finset G} {n : ℕ}

theorem grow (hx : X.Nonempty) (hp : P.Nonempty) (hm : M.Nonempty)
    (ha : A.Nonempty) (hb : 0 < b) (hg : 0 < g) (pe : 0 < η)
    (hw : 0 ≤ w) (hu : 0 < u) (hv : 0 ≤ v) (ht : 1 ≤ t)
    (tiny : 40000000000*(10^8*t)*v^n ≤ 1) (mom : u^n ≤ η*w^n)
    (high : η ≤ avg X (outside (level (corr A b) w) P (heavy X P g) M)) :
    ∃ U ⊆ (X ×ˢ P).image plus, ∃ N ⊆ M,
      size P*g*η*((size A/b)*u)^n/8 ≤ size U ∧ size M*((size A/b)*u)^n/8 ≤ size N ∧
      Fine (level (corr A b) (v*u)) U N t := by
  let V := lit X P (heavy X P g)
  obtain ⟨c,d⟩ := outside_large (F:=corr A b) (w:=w) (W:=heavy X P g) hx hp hm high
  have hn : V.Nonempty := size_pos.mp ((mul_pos (size_pos.mpr (hx.product hp)) pe).trans_le c)
  have top := success_moment plus (F:=corr A b) (fun i => corr_nn A hb.le i) hw d mom
  obtain ⟨U,uu,N,nn,lu,ln,ok⟩ := sift_fine hn hm plus ha hb hu hv ht tiny top
  have sub : U ⊆ X ×ˢ P := uu.trans (filter_subset _ _)
  have lim : ∀ i ∈ U, g*reps (X ×ˢ P) plus (plus i) ≤ size X := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp (uu hi)
    exact le_of_not_ge (fun l => b (mem_filter.mpr ⟨mem_image_of_mem _ a,l⟩))
  refine ⟨_,image_mono plus sub,N,nn,?_,ln,ok⟩
  apply le_of_mul_le_mul_right _ (size_pos.mpr hx)
  apply le_trans _ (large_image plus sub lim hg.le)
  rw [size_product] at c
  change _ ≤ size V at c
  have pc : 0 ≤ (size A/b*u)^n :=
    pow_nonneg (mul_nonneg (div_nonneg (size_nonneg _) hb.le) hu.le) n
  linarith only [mul_le_mul_of_nonneg_left lu hg.le,
    mul_le_mul_of_nonneg_right c (mul_nonneg hg.le pc)]

#print axioms grow
end ShiftRoth.Pair
