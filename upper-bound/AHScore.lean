import AHMath
import AHBase
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L q D t : ℝ} {W : ℝ → Finset G} {U : Finset G}

def score (b L q D g t : ℝ) (h : G → ℝ) (P : Finset G) :=
  log (size P)-t + D*(phi L q (log (self h b P)) - log g/(1000*q))

structure Fits (A U : Finset G) (W : ℝ → Finset G) (b L g t : ℝ) (h : G → ℝ)
    (P : Finset G) : Prop where
  blend : Blend A h
  bound : Bound h b g
  gl : 1 ≤ g
  gu : g ≤ L
  tn : 0 ≤ t
  inU : P ⊆ U
  inW : P ⊆ W t
  ne : P.Nonempty
  high : 1 ≤ self h b P

structure Best (A U : Finset G) (W : ℝ → Finset G) (b L q D g t : ℝ) (h : G → ℝ)
    (P : Finset G) : Prop extends Fits A U W b L g t h P where
  wide : ∀ g' t' h' P', Fits A U W b L g' t' h' P' →
    score b L q D g' t' h' P' ≤ score b L q D g t h P + 1
  exactP : ∀ P', Fits A U W b L g t h P' →
    score b L q D g t h P' ≤ score b L q D g t h P

lemma Fits.level (c : Fits A U W b L g t h P) :
    0 ≤ log (self h b P) ∧ log (self h b P) ≤ g :=
  ⟨log_nonneg c.high,(log_le_iff_le_exp (by linarith only [c.high])).mpr (c.bound.cap c.ne)⟩

lemma Fits.upper (c : Fits A U W b L g t h P) (pl : Plan L q D) :
    score b L q D g t h P ≤ log (size U) + D*phi L q L := by
  have r : phi L q (log (self h b P)) ≤ phi L q L := by
    unfold phi
    have m := c.level.2.trans c.gu
    exact add_le_add (log_le_log (by linarith only [c.level.1]) (by linarith only [m]))
      (mul_le_mul_of_nonneg_left m (div_nonneg pl.qp.le pl.lp.le))
  have n := div_nonneg (log_nonneg c.gl) (show 0 ≤ 1000*q by linarith only [pl.qp])
  unfold score
  linarith only [log_le_log (size_pos.mpr c.ne) (size_mono c.inU), c.tn,
    mul_le_mul_of_nonneg_left r pl.dp.le,mul_nonneg pl.dp.le n]

theorem best_exists (pl : Plan L q D) {g₀ t₀ : ℝ} {h₀ : G → ℝ} {P₀ : Finset G}
    (seed : Fits A U W b L g₀ t₀ h₀ P₀) :
    ∃ g t h P, Best A U W b L q D g t h P := by
  let S : Set ℝ := {w | ∃ g t h P, Fits A U W b L g t h P ∧ score b L q D g t h P = w}
  have n : S.Nonempty := ⟨_,g₀,t₀,h₀,P₀,seed,rfl⟩
  have bd : BddAbove S := by
    refine ⟨log (size U) + D*phi L q L,?_⟩
    rintro _ ⟨g,t,h,P,c,rfl⟩
    exact c.upper pl
  obtain ⟨w,⟨g,t,h,P,c,rfl⟩,a⟩ := exists_lt_of_lt_csSup n
    (show sSup S-1 < sSup S by linarith)
  let T := U.powerset.filter (Fits A U W b L g t h)
  have ne : T.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr c.inU,c⟩⟩
  obtain ⟨Y,hy,best⟩ := exists_max_image T (score b L q D g t h) ne
  have aux : ∀ V, Fits A U W b L g t h V → score b L q D g t h V ≤ score b L q D g t h Y :=
    fun V k => best V (mem_filter.mpr ⟨mem_powerset.mpr k.inU,k⟩)
  refine ⟨g,t,h,Y,(mem_filter.mp hy).2,?_,aux⟩
  intro g' t' h' V k
  have up := le_csSup bd (show score b L q D g' t' h' V ∈ S from ⟨g',t',h',V,k,rfl⟩)
  linarith only [aux P c,up,a]

#print axioms best_exists
end ShiftRoth.Pair.Optimize

