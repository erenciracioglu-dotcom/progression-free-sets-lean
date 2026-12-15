import AFDrop
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G H : Type*} {P : Finset G} {Q : Finset H} {d : G → H → ℝ}
variable {m : ℕ} {s B : ℝ}

lemma matrix_numeric (hm : 0 < m) (hb : 1 ≤ B) :
    exp (-(63*B))^m + 2*exp (-(500*B))^m < exp (-(52*(m:ℝ)*B)) := by
  rw [←exp_nat_mul,←exp_nat_mul]
  have a : 1 ≤ (m:ℝ)*B :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) hb
  have b : exp ((m:ℝ)* -(500*B)) ≤ exp ((m:ℝ)* -(63*B)) := exp_le_exp.mpr (by linarith)
  have g : 3 < exp (11*(m:ℝ)*B) := by linarith only [a,add_one_le_exp (11*(m:ℝ)*B)]
  apply lt_of_le_of_lt (by linarith only [b] :
    exp ((m:ℝ)* -(63*B)) + 2*exp ((m:ℝ)* -(500*B)) ≤ 3 * exp ((m:ℝ)* -(63*B)))
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right g (exp_pos _))
  rw [←exp_add]
  congr 1
  ring

theorem rectangle_weights (hp : P.Nonempty) (hq : Q.Nonempty)
    (hm : 0 < m) (hb : 1 ≤ B) (sp : 0 ≤ s) (ms : (m:ℝ)*s=100*B)
    (dn : ∀ y ∈ P, ∀ z ∈ Q, 0 ≤ d y z) (du : ∀ y ∈ P, ∀ z ∈ Q, s*d y z ≤ 1/5)
    {ev : (Fin m → G) → (Fin m → H) → Prop}
    (good : ∀ u ∈ seqs P m, ∀ v ∈ seqs Q m, ev u v → rectangleTest d u v ≤ 1/2)
    (lb : exp (-(2*(m:ℝ)*B)) ≤ avg (seqs P m) (fun u => avg (seqs Q m) (fun v => flag (ev u v)))) :
    ∃ f : H → ℝ, (∀ z ∈ Q, 0 ≤ f z) ∧ (∀ z ∈ Q, f z ≤ 1) ∧
      exp (-(500*B)) ≤ avg Q f ∧ exp (-(100*B))*size P ≤ size (lowRows P Q d f) := by
  by_contra! bad
  have cap : capRows P Q d B := fun f fn fu x => (bad _ fn fu x).le
  have step := matrix_step hp hb sp ms dn du cap
  have a : 2*exp (-(63*B)) ≤ 1 := by
    rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [hb,add_one_le_exp (63*B)]
  have up := matrix_upper hp hq (fun _ _ _ _ => (exp_pos _).le)
    (fun y hy z hz => exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sp) (dn y hy z hz)))
    (exp_pos _).le a (by positivity : 0 ≤ exp (-(500*B))^m) step m
  have lo := matrix_lower hm sp good lb
  rw [←exp_add,show -s*((m:ℝ)*m)*(1/2) + -(2*(m:ℝ)*B) = -(52*(m:ℝ)*B)
      by linarith only [congrArg (fun x => (m:ℝ)*x) ms]] at lo
  exact (matrix_numeric hm hb).not_ge (lo.trans up)

#print axioms rectangle_weights
end ShiftRoth.Pair
