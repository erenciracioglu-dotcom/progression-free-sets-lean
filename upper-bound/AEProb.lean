import AEBase
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical
variable {G : Type*}

def empirical {m : ℕ} (u : Fin m → G) (f : G → ℝ) : ℝ :=
  avg univ (fun i => f (u i))

lemma empirical_mul {m : ℕ} (u : Fin m → G) (f : G → ℝ) (t : ℝ) :
    empirical u (fun x => t * f x) = t * empirical u f := mul_avg _ _ _

lemma empirical_sub {m : ℕ} (u : Fin m → G) (f : G → ℝ) (t : ℝ) (hm : 0 < m) :
    empirical u (fun x => f x - t) = empirical u f - t := by
  have h : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  exact (avg_sub _ (fun i => f (u i)) (fun _ => t)).trans
    (congrArg (_ - ·) (avg_const h t))

lemma empirical_sum {m : ℕ} (u : Fin m → G) (f : G → ℝ) (hm : 0 < m) :
    (m:ℝ) * empirical u f = ∑ i, f (u i) := by
  have h : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  simpa [size, empirical] using size_avg h (fun i => f (u i))

/-- Exponential Markov inequality for samples drawn with replacement. -/
theorem markov_exp {s : Finset G} (hs : s.Nonempty) {m : ℕ} (hm : 0 < m)
    (f : G → ℝ) (event : (Fin m → G) → Prop) (a b : ℝ)
    (h : avg s (fun x => exp (f x)) ≤ exp a)
    (he : ∀ u ∈ seqs s m, event u → b ≤ empirical u f) :
    (∑ u ∈ seqs s m, flag (event u)) ≤ size (seqs s m) * exp ((m:ℝ)*(a-b)) := by
  have hmgf : (∑ i ∈ s, exp (f i)) ≤ size s * exp a := by
    rw [← size_avg hs]
    exact mul_le_mul_of_nonneg_left h (size_nonneg s)
  calc
    _ ≤ ∑ u ∈ seqs s m, (∏ i, exp (f (u i))) * exp (-(m:ℝ)*b) := by
      apply sum_le_sum
      intro u hu
      rw [← exp_sum,← exp_add,← empirical_sum u f hm]
      by_cases v : event u
      · rw [flag_one v,← exp_zero,exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left (he u hu v) (Nat.cast_nonneg (α:=ℝ) m)]
      · rw [flag_zero v]
        exact (exp_pos _).le
    _ = (∑ i ∈ s, exp (f i))^m * exp (-(m:ℝ)*b) := by
      rw [← sum_mul,seq_sum s m (fun x => exp (f x))]
    _ ≤ (size s * exp a)^m * exp (-(m:ℝ)*b) := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sum_nonneg (fun _ _ => (exp_pos _).le)) hmgf m) (exp_pos _).le
    _ = _ := by
      rw [size_seqs,mul_pow,←exp_nat_mul,mul_assoc,←exp_add]
      ring_nf

lemma weak_tail {s : Finset G} (hs : s.Nonempty) {m : ℕ} (hm : 0 < m)
    (p : G → Prop) {B : ℝ} (hB : 10 ≤ B)
    (h : avg s (fun x => flag (p x)) ≤ exp (-B)) :
    (∑ u ∈ seqs s m, flag (1/2 ≤ empirical u (fun x => flag (p x)))) ≤
      size (seqs s m) * exp (-(m:ℝ)*B*2/5) := by
  let f := fun x => flag (p x)
  have hmgf : avg s (fun x => exp (B*f x)) ≤ exp 1 := by
    calc
      _ ≤ avg s (fun x => 1 + exp B * f x) := by
        apply avg_mono
        intro x _
        dsimp [f]
        by_cases hx : p x
        · rw [flag_one hx,mul_one,mul_one]
          linarith
        · simp [flag,hx]
      _ = 1 + exp B * avg s f := by
        rw [avg_add s (fun _ => 1) (fun x => exp B * f x), avg_const hs, mul_avg]
      _ ≤ exp 1 := by
        have he : exp B * exp (-B) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
        linarith [mul_le_mul_of_nonneg_left (show avg s f ≤ exp (-B) from h) (exp_pos B).le,
          add_one_le_exp 1]
  apply le_trans (markov_exp hs hm (fun x => B*f x) _ 1 (B*(1/2)) hmgf ?_)
  · apply mul_le_mul_of_nonneg_left _ (size_nonneg _)
    rw [exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α:=ℝ) m)]
  · intro u _ hu
    rw [empirical_mul]
    exact mul_le_mul_of_nonneg_left hu (by linarith)

lemma exp_est {x : ℝ} (h : |x| ≤ 1) : exp x ≤ 1+x+x^2 := by
  have z := (abs_le.mp (exp_bound h (n:=2) (by decide))).2
  norm_num [sum_range_succ,Nat.factorial, sq_abs] at z
  nlinarith [sq_nonneg x]

lemma centered_mgf {s : Finset G} (hs : s.Nonempty)
    (f : G → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1)
    {t : ℝ} (ht : |t| ≤ 1) :
    avg s (fun x => exp (t*(f x - avg s f))) ≤ exp (t^2) := by
  have h0 := avg_nonneg (s:=s) (f:=f) (fun x hx => (hf x hx).1)
  have h1 := avg_upper hs (f:=f) (c:=1) (fun x hx => (hf x hx).2)
  calc
    _ ≤ avg s (fun x => 1+t^2+t*(f x-avg s f)) := by
      apply avg_mono
      intro x hx
      have h : |f x - avg s f| ≤ 1 := abs_le.mpr ⟨by linarith [(hf x hx).1],
        by linarith [(hf x hx).2]⟩
      have ht' : |t*(f x-avg s f)| ≤ |t| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h
      have hsq := pow_le_pow_left₀ (abs_nonneg _) ht' 2
      rw [sq_abs,sq_abs] at hsq
      linarith [exp_est (ht'.trans ht)]
    _ ≤ exp (t^2) := by
      rw [avg_add s (fun _ => 1+t^2) (fun x => t*(f x-avg s f)),avg_const hs,
        mul_avg,avg_sub s f (fun _ => avg s f),avg_const hs]
      linarith [add_one_le_exp (t^2)]

lemma strong_tail {s : Finset G} (hs : s.Nonempty) {m : ℕ} (hm : 0 < m)
    (f : G → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    (∑ u ∈ seqs s m, flag (2*t < |empirical u f - avg s f|)) ≤
      size (seqs s m) * (2 * exp (-(m:ℝ)*t^2)) := by
  let b := t^2
  let plus := fun u : Fin m → G => 2*t < empirical u f - avg s f
  let minus := fun u : Fin m → G => empirical u f - avg s f < -(2*t)
  have pa : (∑ u ∈ seqs s m, flag (plus u)) ≤ size (seqs s m) * exp (-(m:ℝ)*t^2) := by
    have m1 := centered_mgf hs f hf (t:=t) (by rw [abs_of_pos h0]; exact h1)
    have a := markov_exp hs hm _ plus _ (2*t^2) m1 (by
      intro u _ hu
      rw [empirical_mul,empirical_sub u f _ hm]
      dsimp [plus] at hu
      nlinarith [mul_lt_mul_of_pos_left hu h0])
    convert a using 2
    congr 1
    ring
  have pb : (∑ u ∈ seqs s m, flag (minus u)) ≤ size (seqs s m) * exp (-(m:ℝ)*t^2) := by
    have m1 := centered_mgf hs f hf (t:=-t) (by rw [abs_neg,abs_of_pos h0]; exact h1)
    have a := markov_exp hs hm _ minus _ (2*t^2) m1 (by
      intro u _ hu
      rw [empirical_mul,empirical_sub u f _ hm]
      dsimp [minus] at hu
      nlinarith [mul_lt_mul_of_pos_left hu h0])
    convert a using 2
    congr 1
    ring
  calc
    _ ≤ ∑ u ∈ seqs s m, (flag (plus u)+flag (minus u)) := by
      apply sum_le_sum
      intro u _
      by_cases hp : plus u
      · rw [flag_one hp]; linarith [flag_le (2*t < |empirical u f - avg s f|), flag_nn (minus u)]
      by_cases hn : minus u
      · rw [flag_one hn]; linarith [flag_le (2*t < |empirical u f - avg s f|), flag_nn (plus u)]
      rw [flag_zero hp,flag_zero hn,flag_zero (not_lt.mpr (abs_le.mpr
        ⟨le_of_not_gt hn,le_of_not_gt hp⟩))]
      simp
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith

variable {H : Type*}

def exc (D : Finset H) (p : H → G → Prop) (u : G) :=
  ∑ z ∈ D, flag (p z u)

lemma many_good (D : Finset H) (Ω : Finset G) (p : H → G → Prop) {q b : ℝ} (hb : 0 < b)
    (tail : ∀ z ∈ D, (∑ u ∈ Ω, flag (p z u)) ≤ size Ω * q)
    (mass : 2 * size D * q ≤ b) :
    size Ω / 2 ≤ size (Ω.filter fun u => exc D p u ≤ b) := by
  have a : (∑ u ∈ Ω, exc D p u) ≤ size D * (size Ω*q) := by
    unfold exc
    rw [sum_comm]
    exact sum_bound tail
  have v : (∑ u ∈ Ω, b) ≤ ∑ u ∈ Ω, (b*flag (exc D p u ≤ b)+exc D p u) := by
    apply sum_le_sum
    intro u _
    by_cases hu : exc D p u ≤ b
    · rw [flag_one hu,mul_one]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => flag_nn _)
    · rw [flag_zero hu,mul_zero,zero_add]
      exact le_of_not_ge hu
  rw [sum_size_mul,sum_add_distrib,←mul_sum,sum_flag] at v
  apply le_of_mul_le_mul_left _ hb
  linarith [mul_le_mul_of_nonneg_right mass (size_nonneg Ω)]

end ShiftRoth

