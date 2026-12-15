import AFRectangle
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G H : Type*} {P : Finset G} {Q : Finset H} {n m : ℕ}

lemma exp_sum_seq (hp : P.Nonempty) (f : G → ℝ) (n : ℕ) :
    avg (seqs P n) (fun u => ∑ i, f (u i)) = (n:ℝ)*avg P f := by
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    rw [decompose]
    simp only [Fin.sum_univ_succ,put,Fin.cons_zero,Fin.cons_succ]
    have eq (v : Fin n → G) :
        avg P (fun y => f y + ∑ i, f (v i)) = avg P f + ∑ i, f (v i) := by
      rw [avg_add _ f (fun _ => ∑ i, f (v i)),avg_const hp]
    simp_rw [eq]
    rw [avg_add (seqs P n) (fun _ => avg P f) (fun v => ∑ i, f (v i)),avg_const (seq_ne hp _),ih,
      Nat.cast_succ]
    ring

lemma mean_emp (hp : P.Nonempty) (f : G → ℝ) (hm : 0 < m) :
    avg (seqs P m) (fun u => empirical u f) = avg P f := by
  apply mul_left_cancel₀ (by positivity : (m:ℝ) ≠ 0)
  rw [←mul_avg]
  simp_rw [empirical_sum _ _ hm]
  exact exp_sum_seq hp f m

abbrev Lists (G H : Type*) (m : ℕ) := (Fin m → G) × (Fin m → H)

def lists (P : Finset G) (Q : Finset H) (m : ℕ) : Finset (Lists G H m) := seqs P m ×ˢ seqs Q m

lemma lists_ne (hp : P.Nonempty) (hq : Q.Nonempty) (m : ℕ) : (lists P Q m).Nonempty :=
  (seq_ne hp _).product (seq_ne hq _)

@[simp] lemma lists_size (P : Finset G) (Q : Finset H) (m : ℕ) :
    size (lists P Q m) = (size P*size Q)^m := by simp [lists,mul_pow]

lemma mean_rect (hp : P.Nonempty) (hq : Q.Nonempty) (hm : 0 < m)
    (d : G → H → ℝ) : avg (lists P Q m) (fun w => rectangleTest d w.1 w.2) =
      avg P (fun y => avg Q (d y)) := by
  rw [lists,pair_avg_eq]
  apply Eq.trans _ (mean_emp hp (fun y => avg Q (d y)) hm)
  apply avg_congr
  intro u _
  unfold rectangleTest
  change avg (seqs Q m) (fun v => avg univ (fun i => empirical v (d (u i)))) = _
  rw [avg_swap]
  exact avg_congr fun i _ => mean_emp hq (d (u i)) hm

lemma below_markov (_hp : P.Nonempty) {f : G → ℝ} {c r : ℝ} (hc : 0 < c)
    (nn : ∀ x ∈ P, 0 ≤ f x) (h : avg P f ≤ c*r) :
    avg P (fun x => flag (¬f x ≤ c)) ≤ r := by
  apply le_of_mul_le_mul_left _ hc
  exact (avg_prop_le P nn (fun _ _ b => le_of_not_ge b)).trans h

lemma union2 (hp : P.Nonempty) (p q : G → Prop) :
    1 - avg P (fun y => flag (¬p y)) - avg P (fun y => flag (¬q y)) ≤
      avg P (fun y => flag (p y ∧ q y)) := by
  rw [←avg_const hp 1,←avg_sub,←avg_sub]
  apply avg_mono
  intro x _
  by_cases a : p x <;> by_cases b : q x <;> norm_num [a,b]

lemma half_filter (hp : P.Nonempty) {p : G → Prop} [DecidablePred p]
    (h : 1/2 ≤ avg P (fun x => flag (p x))) :
    size P/2 ≤ size (P.filter p) := by
  rw [avg_flag,le_div_iff₀ (size_pos.mpr hp)] at h
  linarith

#print axioms mean_rect
end ShiftRoth.Pair
