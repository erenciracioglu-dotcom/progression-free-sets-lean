import AFMatrix
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G H : Type*} {P : Finset G} {Q : Finset H} {d : G → H → ℝ}
variable {m : ℕ} {s B : ℝ}

def lowRows (P : Finset G) (Q : Finset H) (d : G → H → ℝ) (f : H → ℝ) :=
  P.filter (fun y => avg Q (fun z => f z * d y z) ≤ 4/5 * avg Q f)

lemma small_decay {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/5) : exp (-x) ≤ 1-4/5*x := by
  have t := exp_est (x:= -x) (by rw [abs_neg,abs_of_nonneg hx]; linarith)
  nlinarith

lemma weight_drop {f : H → ℝ} (nn : ∀ z ∈ Q, 0 ≤ f z) (sp : 0 ≤ s)
    {y : G} (dn : ∀ z ∈ Q, 0 ≤ d y z) (du : ∀ z ∈ Q, s*d y z ≤ 1/5)
    (h : 4/5*avg Q f ≤ avg Q (fun z => f z*d y z)) :
    avg Q (fun z => f z*exp (-s*d y z)) ≤ exp (-64/100*s) * avg Q f := by
  have a : avg Q (fun z => f z*exp (-s*d y z)) ≤
      avg Q (fun z => f z-(4/5*s)*(f z*d y z)) := by
    apply avg_mono
    intro z hz
    rw [neg_mul]
    apply (mul_le_mul_of_nonneg_left (small_decay (mul_nonneg sp (dn z hz)) (du z hz))
      (nn _ hz)).trans
    exact le_of_eq (by ring)
  rw [avg_sub Q f (fun z => 4/5*s*(f z*d y z)),mul_avg] at a
  have b := mul_le_mul_of_nonneg_right (add_one_le_exp (-64/100*s)) (avg_nonneg nn)
  linarith only [a,mul_le_mul_of_nonneg_left h sp,b]

lemma numerical_gap (hb : 1 ≤ B) : 2 * exp (-(64*B)) ≤ exp (-(63*B)) := by
  have t := add_one_le_exp B
  apply (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ exp B) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  linarith

def capRows (P : Finset G) (Q : Finset H) (d : G → H → ℝ) (B : ℝ) :=
  ∀ f : H → ℝ, (∀ z ∈ Q, 0 ≤ f z) → (∀ z ∈ Q, f z ≤ 1) →
    exp (-(500*B)) ≤ avg Q f → size (lowRows P Q d f) ≤ exp (-(100*B))*size P

lemma matrix_step (hp : P.Nonempty) (hb : 1 ≤ B) (sp : 0 ≤ s) (ms : (m:ℝ)*s=100*B)
    (dn : ∀ y ∈ P, ∀ z ∈ Q, 0 ≤ d y z) (du : ∀ y ∈ P, ∀ z ∈ Q, s*d y z ≤ 1/5)
    (h : capRows P Q d B) :
    Shrinks P Q (fun y z => exp (-s*d y z)) m (exp (-(63*B))) (exp (-(500*B))^m) := by
  intro f fn fu
  have pn := avg_nonneg fn
  have trivial (y) (hy : y ∈ P) : avg Q (fun z => f z * exp (-s*d y z)) ≤ avg Q f := by
    apply avg_mono
    intro z hz
    exact mul_le_of_le_one_right (fn _ hz) (exp_le_one_iff.mpr (by
      rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg sp (dn y hy z hz))))
  have tn (y) : 0 ≤ avg Q (fun z => f z * exp (-s*d y z)) :=
    avg_nonneg fun z hz => mul_nonneg (fn _ hz) (exp_pos _).le
  by_cases pc : exp (-(500*B)) ≤ avg Q f
  · let U := lowRows P Q d f
    have u : avg P (fun y => flag (y ∈ U)) ≤ exp (-(100*B)) := by
      rw [avg_flag,div_le_iff₀ (size_pos.mpr hp)]
      apply le_trans _ (h f fn fu pc)
      exact size_mono fun _ hy => (mem_filter.mp hy).2
    have est : avg P (fun y => (avg Q (fun z => f z*exp (-s*d y z)))^m) ≤
        avg P (fun y => (flag (y ∈ U) + exp (-(64*B)))*(avg Q f)^m) := by
      apply avg_mono
      intro y hy
      by_cases g : y ∈ U
      · rw [flag_one g]
        exact (pow_le_pow_left₀ (tn y) (trivial y hy) m).trans
          (le_mul_of_one_le_left (pow_nonneg pn _) (by linarith [exp_pos (-(64*B))]))
      rw [flag_zero g,zero_add]
      have b : 4/5*avg Q f ≤ avg Q (fun z => f z*d y z) :=
        le_of_not_ge fun w => g (mem_filter.mpr ⟨hy,w⟩)
      have w := pow_le_pow_left₀ (tn y) (weight_drop fn sp (dn y hy) (du y hy) b) m
      rw [mul_pow,←exp_nat_mul,show (m:ℝ)*(-64/100*s) = -(64*B) by linarith only [ms]] at w
      exact w
    rw [avg_mul,avg_add P (fun y => flag (y ∈ U)) (fun _ => exp (-(64*B))),avg_const hp] at est
    apply le_trans est
    apply le_add_of_le_of_nonneg _ (pow_nonneg (exp_pos _).le _)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg pn _)
    linarith only [numerical_gap hb,u,
      exp_le_exp.mpr (by linarith : -(100*B) ≤ -(64*B))]
  apply le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (pow_nonneg pn _))
  exact avg_upper hp fun y hy =>
    pow_le_pow_left₀ (tn y) ((trivial y hy).trans (le_of_not_ge pc)) _

#print axioms matrix_step
end ShiftRoth.Pair
