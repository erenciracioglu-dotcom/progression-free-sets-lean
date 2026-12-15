import AGDrop
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical

variable {G H : Type*} {P : Finset G} {Q : Finset H} {d : G → H → ℝ}
variable {m : ℕ} {s B e : ℝ}

lemma matrix_numeric (hm : 0 < m) (pe : 0 < e) (le : e ≤ 1/1000)
    (hb : 1 ≤ e*B) :
    exp (-((1+15*e)*B))^m + 2*exp (-(100*B))^m < exp (-((1+8*e)*(m:ℝ)*B)) := by
  rw [←exp_nat_mul,←exp_nat_mul]
  have a : 1 ≤ (m:ℝ)*(e*B) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) hb
  have pb : 0 < B := pos_of_mul_pos_right (by linarith : 0 < e*B) pe.le
  have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le pb.le) (show 0 ≤ (m:ℝ) by positivity)
  have b : exp ((m:ℝ)* -(100*B)) ≤ exp ((m:ℝ)* -((1+15*e)*B)) := exp_le_exp.mpr (by linarith)
  have g : 3 < exp (7*e*(m:ℝ)*B) := by linarith only [a,add_one_le_exp (7*e*(m:ℝ)*B)]
  apply lt_of_le_of_lt (by linarith only [b] :
    exp ((m:ℝ)* -((1+15*e)*B)) + 2*exp ((m:ℝ)* -(100*B)) ≤ 3 * exp ((m:ℝ)* -((1+15*e)*B)))
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right g (exp_pos _))
  rw [←exp_add]
  congr 1
  ring

theorem rectangle_weights (hp : P.Nonempty) (hq : Q.Nonempty)
    (hm : 0 < m) (pe : 0 < e) (le : e ≤ 1/1000)
    (hb : 1 ≤ e*B) (sp : 0 ≤ s) (ms : (m:ℝ)*s=B)
    (dn : ∀ y ∈ P, ∀ z ∈ Q, 0 ≤ d y z) (du : ∀ y ∈ P, ∀ z ∈ Q, s*d y z ≤ e)
    {ev : (Fin m → G) → (Fin m → H) → Prop}
    (good : ∀ u ∈ seqs P m, ∀ v ∈ seqs Q m, ev u v → rectangleTest d u v ≤ 1+6*e)
    (lb : exp (-(2*(m:ℝ)*(e*B))) ≤ avg (seqs P m) (fun u => avg (seqs Q m) (fun v => flag (ev u v)))) :
    ∃ f : H → ℝ, (∀ z ∈ Q, 0 ≤ f z) ∧ (∀ z ∈ Q, f z ≤ 1) ∧
      exp (-(100*B)) ≤ avg Q f ∧ exp (-(100*B))*size P ≤ size (lowRows P Q d f e) := by
  by_contra! bad
  have cap : capRows P Q d B e := fun f fn fu x => (bad _ fn fu x).le
  have step := matrix_step hp pe le hb sp ms dn du cap
  have a : 2*exp (-((1+15*e)*B)) ≤ 1 := by
    rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have pb : 0 < B := pos_of_mul_pos_right (by linarith : 0 < e*B) pe.le
    linarith only [pb,hb,add_one_le_exp ((1+15*e)*B)]
  have up := matrix_upper hp hq (fun _ _ _ _ => (exp_pos _).le)
    (fun y hy z hz => exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sp) (dn y hy z hz)))
    (exp_pos _).le a (by positivity : 0 ≤ exp (-(100*B))^m) step m
  have lo := matrix_lower hm sp good lb
  rw [←exp_add,show -s*((m:ℝ)*m)*(1+6*e) + -(2*(m:ℝ)*(e*B)) = -((1+8*e)*(m:ℝ)*B)
      by rw [←ms]; ring] at lo
  exact (matrix_numeric hm pe le hb).not_ge (lo.trans up)

#print axioms rectangle_weights
end ShiftRoth.Pair.Moving
