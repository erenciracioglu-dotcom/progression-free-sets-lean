import AFMatrix
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical

variable {G H : Type*} {P : Finset G} {Q : Finset H} {d : G → H → ℝ}
variable {m : ℕ} {s B e : ℝ}

def lowRows (P : Finset G) (Q : Finset H) (d : G → H → ℝ) (f : H → ℝ) (e : ℝ) :=
  P.filter (fun y => avg Q (fun z => f z * d y z) ≤ (1+18*e)*avg Q f)

lemma small_decay {x : ℝ} (le : e ≤ 1/1000) (hx : 0 ≤ x) (hy : x ≤ e) : exp (-x) ≤ 1-(1-e)*x := by
  have t := exp_est (x:= -x) (by rw [abs_neg,abs_of_nonneg hx]; linarith)
  nlinarith

lemma weight_drop {f : H → ℝ} (nn : ∀ z ∈ Q, 0 ≤ f z) (sp : 0 ≤ s)
    (pe : 0 < e) (le : e ≤ 1/1000) {y : G} (dn : ∀ z ∈ Q, 0 ≤ d y z) (du : ∀ z ∈ Q, s*d y z ≤ e)
    (h : (1+18*e)*avg Q f ≤ avg Q (fun z => f z*d y z)) :
    avg Q (fun z => f z*exp (-s*d y z)) ≤ exp (-((1+16*e)*s)) * avg Q f := by
  have a : avg Q (fun z => f z*exp (-s*d y z)) ≤
      avg Q (fun z => f z-((1-e)*s)*(f z*d y z)) := by
    apply avg_mono
    intro z hz
    rw [neg_mul]
    apply (mul_le_mul_of_nonneg_left (small_decay le (mul_nonneg sp (dn z hz)) (du z hz))
      (nn _ hz)).trans
    exact le_of_eq (by ring)
  rw [avg_sub Q f (fun z => (1-e)*s*(f z*d y z)),mul_avg] at a
  have b := mul_le_mul_of_nonneg_right (add_one_le_exp (-((1+16*e)*s))) (avg_nonneg nn)
  have r := mul_le_mul_of_nonneg_left h (show 0 ≤ (1-e)*s from mul_nonneg (by linarith) sp)
  have q : 0 ≤ (e-18*e^2) := by nlinarith
  linarith only [a,b,r,mul_nonneg (mul_nonneg q sp) (avg_nonneg nn)]

lemma numerical_gap (hb : 1 ≤ e*B) : 2 * exp (-((1+16*e)*B)) ≤ exp (-((1+15*e)*B)) := by
  have t := add_one_le_exp (e*B)
  apply (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ exp (e*B)) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  linarith

def capRows (P : Finset G) (Q : Finset H) (d : G → H → ℝ) (B e : ℝ) :=
  ∀ f : H → ℝ, (∀ z ∈ Q, 0 ≤ f z) → (∀ z ∈ Q, f z ≤ 1) →
    exp (-(100*B)) ≤ avg Q f → size (lowRows P Q d f e) ≤ exp (-(100*B))*size P

lemma matrix_step (hp : P.Nonempty) (pe : 0 < e) (le : e ≤ 1/1000)
    (hb : 1 ≤ e*B) (sp : 0 ≤ s) (ms : (m:ℝ)*s=B)
    (dn : ∀ y ∈ P, ∀ z ∈ Q, 0 ≤ d y z) (du : ∀ y ∈ P, ∀ z ∈ Q, s*d y z ≤ e)
    (h : capRows P Q d B e) :
    Shrinks P Q (fun y z => exp (-s*d y z)) m (exp (-((1+15*e)*B))) (exp (-(100*B))^m) := by
  have pb : 0 < B := pos_of_mul_pos_right (by linarith : 0 < e*B) pe.le
  intro f fn fu
  have pn := avg_nonneg fn
  have trivial (y) (hy : y ∈ P) : avg Q (fun z => f z * exp (-s*d y z)) ≤ avg Q f := by
    apply avg_mono
    intro z hz
    exact mul_le_of_le_one_right (fn _ hz) (exp_le_one_iff.mpr (by
      rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg sp (dn y hy z hz))))
  have tn (y) : 0 ≤ avg Q (fun z => f z * exp (-s*d y z)) :=
    avg_nonneg fun z hz => mul_nonneg (fn _ hz) (exp_pos _).le
  by_cases pc : exp (-(100*B)) ≤ avg Q f
  · let U := lowRows P Q d f e
    have u : avg P (fun y => flag (y ∈ U)) ≤ exp (-(100*B)) := by
      rw [avg_flag,div_le_iff₀ (size_pos.mpr hp)]
      apply le_trans _ (h f fn fu pc)
      exact size_mono fun _ hy => (mem_filter.mp hy).2
    have est : avg P (fun y => (avg Q (fun z => f z*exp (-s*d y z)))^m) ≤
        avg P (fun y => (flag (y ∈ U) + exp (-((1+16*e)*B)))*(avg Q f)^m) := by
      apply avg_mono
      intro y hy
      by_cases g : y ∈ U
      · rw [flag_one g]
        exact (pow_le_pow_left₀ (tn y) (trivial y hy) m).trans
          (le_mul_of_one_le_left (pow_nonneg pn _) (by linarith [exp_pos (-((1+16*e)*B))]))
      rw [flag_zero g,zero_add]
      have b : (1+18*e)*avg Q f ≤ avg Q (fun z => f z*d y z) :=
        le_of_not_ge fun w => g (mem_filter.mpr ⟨hy,w⟩)
      have w := pow_le_pow_left₀ (tn y) (weight_drop fn sp pe le (dn y hy) (du y hy) b) m
      rw [mul_pow,←exp_nat_mul,show (m:ℝ)*(-((1+16*e)*s)) = -((1+16*e)*B) by rw [←ms]; ring] at w
      exact w
    rw [avg_mul,avg_add P (fun y => flag (y ∈ U)) (fun _ => exp (-((1+16*e)*B))),avg_const hp] at est
    apply le_trans est
    apply le_add_of_le_of_nonneg _ (pow_nonneg (exp_pos _).le _)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg pn _)
    linarith only [numerical_gap hb,u,
      exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right le pb.le] : -(100*B) ≤ -((1+16*e)*B))]
  apply le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (pow_nonneg pn _))
  exact avg_upper hp fun y hy =>
    pow_le_pow_left₀ (tn y) ((trivial y hy).trans (le_of_not_ge pc)) _

#print axioms matrix_step
end ShiftRoth.Pair.Moving
