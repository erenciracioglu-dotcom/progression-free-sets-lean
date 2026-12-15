import AIOpt
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t r j : ℝ} {W : ℝ → Finset G} {U Q X V : Finset G}

def Eligible (h : G → ℝ) (P : Finset G) (b z r : ℝ) (V : Finset G) :=
  V.Nonempty ∧ exp z*(1-1/(10^20*r)) ≤ self (smooth h V) b P

structure Choice (h : G → ℝ) (P : Finset G) (b z r j : ℝ) : Prop where
  jl : 1 ≤ j
  witness : ∃ V, Eligible h P b z r V ∧ Bound (smooth h V) b j
  least : ∀ V, Eligible h P b z r V → ∃ x, exp j ≤ max (exp 1) (b*smooth h V x)

omit [Fintype G] in
lemma identity_avg (h : G → ℝ) : smooth h {0} = h := by
  funext x
  simp [smooth,avg,size]

lemma exists_choice (o : Opt A U W b L D g z s t h P) (pr : 1 ≤ r) :
    ∃ j, Choice h P b z r j ∧ j ≤ L := by
  let f := fun (V : Finset G) x => max (exp 1) (b*smooth h V x)
  have rr : ∀ V, ∃ x, x ∈ (univ : Finset G) ∧ ∀ y ∈ (univ : Finset G), f V y ≤ f V x :=
    fun V => exists_max_image _ (f V) univ_nonempty
  choose x _ k using rr
  let T := univ.filter (Eligible h P b z r)
  have rv : 0 < r := by linarith
  have zero : Eligible h P b z r {0} := by
    refine ⟨singleton_nonempty _,?_⟩
    rw [identity_avg,o.val]
    exact mul_le_of_le_one_right (exp_pos _).le (by have : 0 ≤ 1/((10:ℝ)^20*r) := by positivity
                                                    linarith)
  have t0 : {0} ∈ T := mem_filter.mpr ⟨mem_univ _,zero⟩
  obtain ⟨V,hV,m⟩ := exists_min_image T (fun V => f V (x V)) ⟨_,t0⟩
  have ev := (mem_filter.mp hV).2
  have one : exp 1 ≤ f V (x V) := le_max_left _ _
  have a : 0 < f V (x V) := (exp_pos _).trans_le one
  have u := o.best.blend.smooth ev.1
  refine ⟨log (f V (x V)),⟨(le_log_iff_exp_le a).mpr one,
    ⟨V,ev,o.best.bound.bp,u.nn,u.one,?_⟩,?_⟩,?_⟩
  · intro y
    rw [exp_log a]
    exact (le_max_right (exp 1) _).trans (k V y (mem_univ y))
  · intro V' hv
    refine ⟨x V',?_⟩
    rw [exp_log a]
    exact m V' (mem_filter.mpr ⟨mem_univ _,hv⟩)
  · rw [log_le_iff_le_exp a]
    apply (m _ t0).trans
    unfold f
    rw [identity_avg]
    exact max_le (exp_le_exp.mpr (by linarith only [o.best.gl,o.best.gu]))
      ((o.best.bound.top _).trans (exp_le_exp.mpr o.best.gu))

#print axioms exists_choice
end ShiftRoth.Pair.Optimize.Levels
