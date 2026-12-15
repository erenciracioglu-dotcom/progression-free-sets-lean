import AEMix
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical

variable {G : Type*} [Fintype G] [AddCommGroup G]

omit [AddCommGroup G] in
lemma energy_error (f g h : G → ℝ) {b σ : ℝ}
    (hb : 0 ≤ b) (hf : b * ∑ x, f x^2 ≤ 2*σ)
    (hg : b * ∑ x, g x^2 ≤ 2*σ)
    (hh : (∑ x, h x^2) ≤ (1/10000)^2 * ∑ x, g x^2) :
    -(1/1000*σ) ≤ b*∑ x, f x * h x := by
  have a : ∑ x, -(f x * h x) ≤ ∑ x, ((1/10000)*f x^2 + 10000*h x^2) := by
    apply sum_le_sum
    intro x _
    nlinarith [sq_nonneg (f x+10000*h x),sq_nonneg (f x-10000*h x)]
  rw [sum_neg_distrib,sum_add_distrib,←mul_sum,←mul_sum] at a
  linarith only [mul_le_mul_of_nonneg_left a hb, mul_le_mul_of_nonneg_left hh hb, hf,hg,
    mul_nonneg hb (sum_nonneg (s:=univ) (fun x _ => sq_nonneg (f x)))]

lemma smooth_lower_on {A Y M Z V : Finset G} (z : Z.Nonempty) (v : ApproxSpec Z V)
    {x : G} (hx : x ∈ V) {b σ : ℝ} (hb : 0 ≤ b)
    (hy : energy (corr A b) Y Y ≤ 2*σ) (hm : energy (corr A b) M M ≤ 2*σ)
    (signal : 994/1000*σ ≤ smooth Z (cross (corr A b) Y M) 10 0) :
    993/1000*σ ≤ smooth Z (cross (corr A b) Y M) 10 x := by
  rw [self_identity] at hy hm
  rw [smooth_mix] at signal ⊢
  simp only [add_zero] at signal
  have lo := spectral_sq z v hx (smear Y (mass A))
  have p := energy_error _ _ _ hb hm hy lo
  simp only [mul_sub,sum_sub_distrib] at p
  linarith

lemma avg_corr_limit {A V : Finset G} (hA : A.Nonempty) {b c : ℝ}
    (h : ∀ x, b*avg V (fun v => mass A (x+v)) ≤ c) (d : G) :
    avg V (fun v => corr A b (d+v)) ≤ c := by
  have eq : ∀ z, corr A b z = avg A (fun y => b*mass A (z+y)) := by
    intro z
    rw [mul_avg,←mass_avg]
    unfold corr
    congr 1
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  simp_rw [eq]
  rw [avg_swap]
  apply avg_upper hA
  intro y _
  rw [mul_avg]
  simpa only [add_right_comm d y] using h (d+y)

lemma avg_cross_limit {A Y M V : Finset G} (hA : A.Nonempty)
    (hy : Y.Nonempty) (hm : M.Nonempty) {b c : ℝ}
    (h : ∀ x, b*avg V (fun v => mass A (x+v)) ≤ c) (d : G) :
    avg V (fun v => cross (corr A b) Y M (v+d)) ≤ c := by
  unfold cross
  rw [avg_swap]
  apply avg_upper hm
  intro z _
  rw [avg_swap]
  apply avg_upper hy
  intro y _
  convert avg_corr_limit hA h (d+(y-z)) using 1
  apply avg_congr
  intro x _
  rw [show x+d+(y-z)=d+(y-z)+x by abel]

lemma avg_smooth_limit {A Y M V Z : Finset G} (hA : A.Nonempty)
    (hy : Y.Nonempty) (hm : M.Nonempty) (z : Z.Nonempty) {b c : ℝ}
    (h : ∀ x, b*avg V (fun v => mass A (x+v)) ≤ c) :
    avg V (smooth Z (cross (corr A b) Y M) 10) ≤ c := by
  have p := smooth_upper z (avg_cross_limit hA hy hm h) 10 0
  rw [smooth_avg Z 10 V (fun v d => cross (corr A b) Y M (v+d))] at p
  simp_rw [smooth_trans,add_zero] at p
  exact p

theorem from_period {A V Y M S Z : Finset G} {b σ : ℝ} (hb : 0 ≤ b) (hs : 0 < σ)
    (ha : A.Nonempty) (hy : Y.Nonempty) (hm : M.Nonempty) (z : Z.Nonempty)
    (hv : V.Nonempty) (v : ApproxSpec Z V)
    (top : ∀ d ∈ S, 995/1000*σ ≤ corr A b d)
    (start : ∀ y ∈ Y, (9999:ℝ)/10000 ≤ goodAt S M y)
    (per : Period S M Z Y) (ey : energy (corr A b) Y Y ≤ 2*σ)
    (em : energy (corr A b) M M ≤ 2*σ) :
    ∃ x, 992/1000*σ ≤ b*avg V (fun u => mass A (x+u)) := by
  have h := smooth_signal z hy per (corr_nn A hb) hs.le top start
  have lower := avg_lower hv (fun x hx => smooth_lower_on z v hx hb ey em h)
  by_contra! bad
  have upper := avg_smooth_limit ha hy hm z (fun x => (bad x).le)
  linarith

#print axioms from_period
end ShiftRoth
