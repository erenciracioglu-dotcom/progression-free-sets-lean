import AEBound
import AFRestart
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical
 ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]

def anchor (Z : Finset G) (o : G) (f : G → ℝ) (x : G) :=
  avg Z (fun y => f (x+(y-o)))

lemma coeff_anchor (Z : Finset G) (o : G) (f : G → ℝ) (χ : CharG G) :
    coeff (anchor Z o f) χ = coeff f χ * (conj (spec Z χ) * χ o) := by
  unfold anchor
  rw [coeff_avg Z (fun y x => f (x+(y-o)))]
  rw [show spec Z χ = ∑ z, (mass Z z:ℂ)*χ z from rfl,map_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [coeff_shift,map_mul,Complex.conj_ofReal,char_sub,map_mul,starRingEnd_self_apply]
  ring

lemma norm_anchor (Z : Finset G) (o : G) (f : G → ℝ) (χ : CharG G) :
    ‖coeff (anchor Z o f) χ‖ = ‖coeff f χ‖ * ‖spec Z χ‖ := by
  rw [coeff_anchor,norm_mul,norm_mul,Complex.norm_conj,char_norm,mul_one]

def ApproxSpec (Z V : Finset G) : Prop :=
  ∀ χ : CharG G, 1/20000 ≤ ‖spec Z χ‖ → ∀ x ∈ V, ‖χ x-1‖ ≤ 1/10000

lemma shift_bound {Z V : Finset G} (z : Z.Nonempty) (v : ApproxSpec Z V)
    {x : G} (hx : x ∈ V) (χ : CharG G) :
    ‖spec Z χ‖ * ‖conj (χ x) - 1‖ ≤ 1/10000 := by
  rw [show conj (χ x) - 1 = conj (χ x - 1) by simp, Complex.norm_conj]
  by_cases h : 1/20000 ≤ ‖spec Z χ‖
  · exact (mul_le_of_le_one_left (norm_nonneg _) (spec_bound z χ)).trans
      (v χ h x hx)
  · have a := norm_sub_le (χ x) 1
    rw [char_norm,norm_one] at a
    apply le_trans (mul_le_mul (le_of_not_ge h) a
      (norm_nonneg _) (by positivity))
    norm_num

lemma spectral_sq {Z V : Finset G} (z : Z.Nonempty) (v : ApproxSpec Z V)
    {x : G} (hx : x ∈ V) (f : G → ℝ) (o : G) :
    (∑ y, (anchor Z o f (y+x) - anchor Z o f y)^2) ≤
       (1/10000)^2 * ∑ y, f y ^ 2 := by
  have card : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ card
  rw [mul_left_comm (_:ℝ) ((1/10000:ℝ)^2),←parseval,←parseval,mul_sum]
  apply sum_le_sum
  intro χ _
  rw [coeff_sub,coeff_shift,←mul_sub_one,norm_mul,norm_anchor,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_assoc,mul_comm (1/10000:ℝ)]
  exact mul_le_mul_of_nonneg_left (shift_bound z v hx χ) (norm_nonneg _)


lemma anchor_mix (A Y M Z : Finset G) (o : G) (b : ℝ) (d : G) :
    anchor Z o (cross (corr A b) Y M) d =
      b * ∑ x, smear M (mass A) x * anchor Z o (smear Y (mass A)) (x+d) := by
  unfold anchor
  simp_rw [mix_identity]
  rw [mul_avg]
  unfold avg
  rw [sum_comm]
  simp only [add_assoc,Finset.sum_div,mul_div_assoc,Finset.mul_sum]

lemma anchor_on {A Y M Z V : Finset G} (z : Z.Nonempty) (v : ApproxSpec Z V)
    {x o : G} (hx : x ∈ V) {b σ : ℝ} (hb : 0 ≤ b)
    (hy : energy (corr A b) Y Y ≤ 2*σ) (hm : energy (corr A b) M M ≤ 2*σ)
    (signal : 994/1000*σ ≤ anchor Z o (cross (corr A b) Y M) 0) :
    993/1000*σ ≤ anchor Z o (cross (corr A b) Y M) x := by
  rw [self_identity] at hy hm
  rw [anchor_mix] at signal ⊢
  simp only [add_zero] at signal
  have lo := spectral_sq z v hx (smear Y (mass A)) o
  have p := energy_error _ _ _ hb hm hy lo
  simp only [mul_sub,sum_sub_distrib] at p
  linarith

lemma have_signal {Z Y M : Finset G} {F : G → ℝ} {o : G} {w σ : ℝ}
    (z : Z.Nonempty) (hf : ∀ x, 0 ≤ F x) (hs : 0 ≤ σ) (hw : 995/1000*σ ≤ w)
    (per : ∀ x ∈ Z, 9999/10000 ≤ rate (level F w) Y M (x-o)) :
    994/1000*σ ≤ anchor Z o (cross F Y M) 0 := by
  have h : ∀ d, 995/1000*σ * rate (level F w) Y M d ≤ cross F Y M d := by
    intro d
    unfold rate row cross
    rw [←mul_avg]
    apply avg_mono
    intro u _
    rw [←mul_avg]
    apply avg_mono
    intro v _
    unfold hit
    rw [show v-(u-d) = d+(v-u) by abel]
    by_cases hd : d+(v-u) ∈ level F w
    · rw [flag_one hd,mul_one]
      exact hw.trans (mem_level.mp hd)
    · rw [flag_zero hd,mul_zero]
      exact hf _
  apply avg_lower z
  intro x hx
  rw [zero_add]
  apply le_trans _ (h _)
  linarith only [mul_le_mul_of_nonneg_left (per x hx) hs,hs]

theorem from_anchor {A V Y M Z : Finset G} {b σ w : ℝ} {o : G}
    (hb : 0 ≤ b) (hs : 0 < σ)
    (ha : A.Nonempty) (hy : Y.Nonempty) (hm : M.Nonempty) (z : Z.Nonempty)
    (hv : V.Nonempty) (v : ApproxSpec Z V) (hw : 995/1000*σ ≤ w)
    (per : ∀ x ∈ Z, 9999/10000 ≤ rate (level (corr A b) w) Y M (x-o))
    (ey : energy (corr A b) Y Y ≤ 2*σ) (em : energy (corr A b) M M ≤ 2*σ) :
    ∃ x, 992/1000*σ ≤ b*avg V (fun u => mass A (x+u)) := by
  have h := have_signal z (corr_nn A hb) hs.le hw per
  have lower := avg_lower hv (fun x hx => anchor_on z v hx hb ey em h)
  by_contra! bad
  have upper : avg V (anchor Z o (cross (corr A b) Y M)) ≤ 992/1000*σ := by
    unfold anchor
    rw [avg_swap]
    exact avg_upper z (fun x _ => avg_cross_limit ha hy hm (fun i => (bad i).le) (x-o))
  linarith

#print axioms from_anchor
end ShiftRoth.Pair
