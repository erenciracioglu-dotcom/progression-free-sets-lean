import AFBase
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G H : Type*} {P : Finset G} {Q : Finset H} {k : G → H → ℝ}
variable {m n : ℕ} {B : ℝ}

def value (Q : Finset H) (k : G → H → ℝ) (m : ℕ) (u : Fin n → G) :=
  (avg Q (fun z => ∏ i, k (u i) z))^m

def rectangleTest (d : G → H → ℝ) (u : Fin m → G) (v : Fin m → H) :=
  empirical u (fun y => empirical v (d y))

lemma list_product (u : Fin m → G) (v : Fin m → H) (d : G → H → ℝ) (s : ℝ) (hm : 0 < m) :
    (∏ j, ∏ i, exp (-s*d (u i) (v j))) =
      exp (-s*((m:ℝ)*m)*rectangleTest d u v) := by
  rw [prod_comm]
  simp_rw [←exp_sum,←mul_sum]
  have e : (m:ℝ)*m*rectangleTest d u v = ∑ i, ∑ j, d (u i) (v j) := by
    unfold rectangleTest
    rw [mul_assoc,empirical_sum _ _ hm,mul_sum]
    simp_rw [empirical_sum _ _ hm]
  rw [mul_assoc (-s),e]

lemma matrix_lower {d : G → H → ℝ} {s D b : ℝ}
    {ev : (Fin m → G) → (Fin m → H) → Prop} (hm : 0 < m) (hs : 0 ≤ s)
    (good : ∀ u ∈ seqs P m, ∀ v ∈ seqs Q m, ev u v → rectangleTest d u v ≤ D)
    (lb : b ≤ avg (seqs P m) (fun u => avg (seqs Q m) (fun v => flag (ev u v)))) :
    exp (-s*((m:ℝ)*m)*D)*b ≤ avg (seqs P m) (value Q (fun y z => exp (-s*d y z)) m) := by
  apply (mul_le_mul_of_nonneg_left lb (exp_pos _).le).trans
  rw [←mul_avg]
  apply avg_mono
  intro u hu
  unfold value
  rw [←seq_power,←mul_avg]
  apply avg_mono
  intro v hv
  rw [list_product _ _ _ _ hm]
  by_cases e : ev u v
  · rw [flag_one e,mul_one,exp_le_exp]
    exact mul_le_mul_of_nonpos_left (good _ hu _ hv e) (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hs) (by positivity))
  rw [flag_zero e,mul_zero]
  exact (exp_pos _).le

def Shrinks (P : Finset G) (Q : Finset H) (k : G → H → ℝ) (m : ℕ) (b D : ℝ) :=
  ∀ f : H → ℝ, (∀ z ∈ Q, 0 ≤ f z) → (∀ z ∈ Q, f z ≤ 1) →
    avg P (fun y => (avg Q (fun z => f z*k y z))^m) ≤ b*(avg Q f)^m+D

lemma matrix_upper (hp : P.Nonempty) (hq : Q.Nonempty)
    (kn : ∀ y ∈ P, ∀ z ∈ Q, 0 ≤ k y z) (ku : ∀ y ∈ P, ∀ z ∈ Q, k y z ≤ 1)
    {b D : ℝ} (bn : 0 ≤ b) (bc : 2*b ≤ 1) (dn : 0 ≤ D)
    (step : Shrinks P Q k m b D) (n : ℕ) :
    avg (seqs P n) (value Q k m) ≤ b^n + 2*D := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply avg_upper (seq_ne hp 0)
    intro v _
    simp only [value,Finset.univ_eq_empty,prod_empty,avg_const hq,one_pow]
    linarith
  | succ n ih =>
    rw [decompose]
    have h : avg (seqs P n) (fun v =>
         avg P (fun y => value Q k m (put y v))) ≤
        avg (seqs P n) (fun v => b*value Q k m v + D) := by
      apply avg_mono
      intro v hv
      let f := fun z => ∏ i, k (v i) z
      have nn (z) (hz : z ∈ Q) : 0 ≤ f z := prod_nonneg fun i _ => kn _ (mem_seqs.mp hv i) z hz
      have up (z) (hz : z ∈ Q) : f z ≤ 1 := by
        unfold f
        have w := prod_le_prod₀ (s:=univ) (f:=fun i => k (v i) z) (g:=fun _ => (1:ℝ))
          (fun i _ => kn _ (mem_seqs.mp hv i) z hz) (fun i _ => ku _ (mem_seqs.mp hv i) z hz)
        simpa using w
      apply le_trans _ (step f nn up)
      apply avg_mono
      intro y _
      unfold value
      apply le_of_eq
      congr 1
      apply avg_congr
      intro z _
      rw [Fin.prod_univ_succ]
      simp only [put,Fin.cons_zero,Fin.cons_succ,f,mul_comm]
    rw [avg_add _ (fun v => b * value Q k m v) (fun _ => D),
      avg_const (seq_ne hp n), mul_avg] at h
    rw [pow_succ']
    linarith only [h,mul_le_mul_of_nonneg_left ih bn,mul_le_mul_of_nonneg_right bc dn]

#print axioms matrix_upper
end ShiftRoth.Pair
