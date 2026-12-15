import AGTune
import AFPrune
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {G : Type*} [AddCommGroup G] {P Q T M S : Finset G}
variable {D : Finset (G × G)} {m : ℕ} {B θ e b : ℝ}

def pass (S : Finset G) (θ e : ℝ) (w : Lists G G m) :=
  rectangleTest (bad S) w.1 w.2 ≤ (1+e)*θ
def test (S : Finset G) (θ e : ℝ) (w : Lists G G m) (a : G × G) :=
  pass S θ e w ∧ empirical w.1 (gaps S a.1) ≤ e ∧ empirical w.2 (gaps S a.2) ≤ e
def prob (S P Q : Finset G) (θ e : ℝ) (m : ℕ) (a : G × G) :=
  avg (lists P Q m) (fun w => flag (test S θ e w a))

def exception (S P Q : Finset G) (θ e B : ℝ) (w : Lists G G m) (a : G × G) :=
  test S θ e w a ∧ prob S P Q θ e m a < exp (-((m:ℝ)*(e*B)))

def excPairs (S P Q : Finset G) (D : Finset (G × G)) (θ e B : ℝ) (w : Lists G G m) :=
  ∑ a ∈ D, flag (exception S P Q θ e B w a)

lemma exp_exception (S : Finset G) (D : Finset (G × G)) (P Q : Finset G) (θ e B : ℝ) (m : ℕ) :
    avg (lists P Q m) (excPairs S P Q D θ e B) ≤ size D * exp (-((m:ℝ)*(e*B))) := by
  have h (a : G × G) (_ : a ∈ D) : avg (lists P Q m)
      (fun w => flag (exception S P Q θ e B w a)) ≤ exp (-((m:ℝ)*(e*B))) := by
    by_cases e : prob S P Q θ e m a < exp (-((m:ℝ)*(e*B)))
    · exact (avg_mono fun _ _ => flag_mono And.left).trans e.le
    simp only [exception,e,and_false,flag_zero (not_false),avg,sum_const_zero,zero_div]
    exact (exp_pos _).le
  have b := sum_bound h
  unfold avg excPairs
  rw [sum_comm]
  simpa only [avg, div_eq_mul_inv,←sum_mul] using b

def score (S M : Finset G) (v : Fin m → G) := avg M (fun z => empirical v (gaps S z))

lemma score_nn (S M : Finset G) (v : Fin m → G) : 0 ≤ score S M v :=
  avg_nonneg fun _ _ => avg_nonneg fun _ _ => bad_nn _ _ _

lemma score_avg (hp : P.Nonempty) (S Q : Finset G) (hm : 0 < m) :
    avg (seqs P m) (score S Q) = failFrac S P Q := by
  unfold score
  rw [avg_swap]
  simp_rw [mean_emp hp _ hm]
  rw [avg_swap]
  rfl

lemma miss_bound (h : Tune e B θ m) (hp : P.Nonempty)
    (g : failFrac S P Q ≤ θ) :
    avg (seqs P m) (fun u => flag (¬score S Q u ≤ e/100)) ≤ e/100 := by
  have pe := h.pos
  apply below_markov (seq_ne hp m) (by positivity) (fun _ _ => score_nn _ _ _)
  rw [score_avg hp S Q h.nat]
  linarith only [g,h.cap]

def successLists (S P Q : Finset G) (D : Finset (G × G)) (θ e B b : ℝ) (m : ℕ) :=
  (lists P Q m).filter fun w => (pass S θ e w ∧ excPairs S P Q D θ e B w ≤ b/8) ∧
    (score S Q w.1 ≤ e/100 ∧ score S P w.2 ≤ e/100)

theorem good_lists (hp : P.Nonempty) (hq : Q.Nonempty) (sym : Sym S)
    (h : Tune e B θ m) (pb : 0 < b)
    (c : size D*exp (-((m:ℝ)*(e*B))) ≤ e*b/1000) (g : failFrac S P Q ≤ θ) :
    (size P*size Q)^m*(e/2) ≤ size (successLists S P Q D θ e B b m) := by
  have z := lists_ne hp hq m
  have pe := h.pos
  have th := h.th
  have a : avg (lists P Q m) (fun w => flag (¬pass S θ e w)) ≤ 1-e*(3/4) := by
    apply below_markov z (show 0 < (1+e)*θ by positivity)
      (f:=fun w => rectangleTest (bad S) w.1 w.2)
    · exact fun _ _ => avg_nonneg fun _ _ => avg_nonneg fun _ _ => bad_nn _ _ _
    rw [mean_rect hp hq h.nat]
    unfold failFrac at g
    have q : 0 ≤ e*(1/4-3/4*e) := mul_nonneg pe.le (by linarith [h.lim])
    linarith only [g,mul_nonneg q th.le]
  have d : avg (lists P Q m)
      (fun w => flag (¬excPairs S P Q D θ e B w ≤ b/8)) ≤ e/100 := by
    apply below_markov z (f:=excPairs S P Q D θ e B) (by positivity : 0 < b/8)
      (fun _ _ => sum_nonneg fun _ _ => flag_nn _)
    exact (exp_exception _ _ _ _ _ _ _ _).trans (by linarith only [c,mul_pos pe pb])
  have g' : failFrac S Q P ≤ θ := by
    unfold failFrac
    rw [avg_swap]
    apply le_trans _ g
    exact avg_mono fun y _ => avg_mono fun x _ => (bad_swap sym x y).le
  have p : avg (lists P Q m) (fun w => flag (¬score S Q w.1 ≤ e/100)) ≤ e/100 := by
    rw [lists,pair_avg_eq]
    simp only [avg_const (seq_ne hq m)]
    exact miss_bound h hp g
  have q : avg (lists P Q m) (fun w => flag (¬score S P w.2 ≤ e/100)) ≤ e/100 := by
    rw [lists,pair_avg_eq]
    simp only [avg_const (seq_ne hp m)]
    exact miss_bound h hq g'
  have low := union2 z (fun w => pass S θ e w) (fun w => excPairs S P Q D θ e B w ≤ b/8)
  have high := union2 z (fun w => score S Q w.1 ≤ e/100) (fun w => score S P w.2 ≤ e/100)
  have both := union2 z (fun w => pass S θ e w ∧ excPairs S P Q D θ e B w ≤ b/8)
    (fun w => score S Q w.1 ≤ e/100 ∧ score S P w.2 ≤ e/100)
  rw [avg_compl z,avg_compl z] at both
  rw [←lists_size,mul_comm,successLists,←le_div_iff₀ (size_pos.mpr z),←avg_flag]
  linarith only [a,d,p,q,low,high,both,pe]

#print axioms good_lists
end ShiftRoth.Pair.Moving
