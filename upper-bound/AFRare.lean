import AFWide
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G : Type*} [AddCommGroup G] {P Q M T S W V : Finset G}
variable {B θ : ℝ} {m : ℕ} {d p q : G}

def spark (S W : Finset G) (d q y : G) := y+d ∉ W ∧ y+d-q ∈ S
def spr (S W : Finset G) (d q y : G) := flag (spark S W d q y)
def outside (S P W M : Finset G) (d : G) := avg M fun q => avg P (spr S W d q)

lemma rare_tail (hp : P.Nonempty) (pos : 0 < m) (hb : 1 ≤ B)
    (h : avg P (spr S W d q) ≤ exp (-(50*B))) :
    avg (seqs P m) (fun u => flag (1/10 ≤ empirical u (spr S W d q))) ≤
      exp (-(4*(m:ℝ)*B)) := by
  let f := spr S W d q
  have mgf : avg P (fun y => exp ((50*B)*f y)) ≤ exp 1 := by
    calc
      _ ≤ avg P (fun y => 1 + exp (50*B)*f y) := by
        apply avg_mono
        intro y _
        by_cases a : spark S W d q y
        · simp only [f,spr,flag_one a,mul_one]
          linarith
        simp [f,spr,a]
      _ = 1 + exp (50*B) * avg P f := by
        rw [avg_add P (fun _ => 1) (fun y => exp (50*B)*f y),avg_const hp,mul_avg]
      _ ≤ exp 1 := by
        have e : exp (50*B)*exp (-(50*B)) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
        linarith only [e,mul_le_mul_of_nonneg_left (show avg P f ≤ _ from h) (exp_pos (50*B)).le,
          add_one_le_exp 1]
  unfold avg
  rw [div_le_iff₀ (size_pos.mpr (seq_ne hp m)),mul_comm _ (size _)]
  refine le_trans (markov_exp hp pos _ _ 1 (50*B*(1/10)) mgf ?_) ?_
  · intro u _ hu
    rw [empirical_mul]
    exact mul_le_mul_of_nonneg_left hu (by linarith)
  apply mul_le_mul_of_nonneg_left _ (size_nonneg _)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) m)]

lemma miss_bound (_pos : 0 < m) {u : Fin m → G}
    (h : empirical u (gaps S (q-d)) ≤ 1/10) (t : empirical u (spr S W d q) < 1/10) :
    empirical u (miss (fun y => y+d ∈ W)) ≤ 1/5 := by
  have e : empirical u (miss (fun y => y+d ∈ W)) ≤
      empirical u (gaps S (q-d)) + empirical u (spr S W d q) := by
    unfold empirical
    rw [←avg_add]
    apply avg_mono
    intro i _
    simp only [miss,gaps,bad,spr,spark,show u i - (q-d) = u i+d-q by abel]
    by_cases b : u i+d ∈ W <;> by_cases c : u i+d-q ∈ S <;> norm_num [b,c]
  linarith

lemma enough (pos : 0 < m) (hb : 1 ≤ B) :
    exp (-(2*(m:ℝ)*B))+2*exp (-(4*(m:ℝ)*B)) ≤ exp (-((m:ℝ)*B)) := by
  have g := one_le_mul_of_one_le_of_one_le (show 1 ≤ (m:ℝ) by exact_mod_cast pos) hb
  have a : 2 ≤ exp ((m:ℝ)*B) := by linarith only [g,add_one_le_exp ((m:ℝ)*B)]
  have b := mul_le_mul_of_nonneg_right a (exp_pos (-(2*(m:ℝ)*B))).le
  have c := mul_le_mul_of_nonneg_right
    (show 2 ≤ exp (2*(m:ℝ)*B) by linarith only [g,add_one_le_exp (2*(m:ℝ)*B)])
    (exp_pos (-(4*(m:ℝ)*B))).le
  rw [←exp_add,show (m:ℝ)*B+ -(2*(m:ℝ)*B) = -((m:ℝ)*B) by ring] at b
  rw [←exp_add,show 2*(m:ℝ)*B+ -(4*(m:ℝ)*B) = -(2*(m:ℝ)*B) by ring] at c
  linarith only [b,c]

theorem many_lists (hp : P.Nonempty) (hq : Q.Nonempty) (pos : 0 < m) (hb : 1 ≤ B)
    (y : avg P (spr S W d q) ≤ exp (-(50*B)))
    (z : avg Q (spr S V d p) ≤ exp (-(50*B)))
    (t : exp (-((m:ℝ)*B)) ≤ prob S P Q θ m (offset d (q,p))) :
    exp (-(2*(m:ℝ)*B)) ≤ avg (seqs P m) (fun u => avg (seqs Q m) (fun v =>
      flag (Listed (fun i => i+d ∈ W) (fun j => j+d ∈ V) (bad S) θ u v))) := by
  let F := fun w : Lists G G m =>
    flag (Listed (fun i => i+d ∈ W) (fun j => j+d ∈ V) (bad S) θ w.1 w.2)
  let H := fun u : Fin m → G => flag (1/10 ≤ empirical u (spr S W d q))
  let K := fun v : Fin m → G => flag (1/10 ≤ empirical v (spr S V d p))
  have b : prob S P Q θ m (offset d (q,p)) ≤
      avg (lists P Q m) (fun w => F w + H w.1 + K w.2) := by
    apply avg_mono
    intro w _
    have hn : 0 ≤ H w.1 := flag_nn _
    have kn : 0 ≤ K w.2 := flag_nn _
    have fn : 0 ≤ F w := flag_nn _
    apply le_trans (b:=max (flag (test S θ w (offset d (q,p)))) (0:ℝ)) (le_max_left _ _)
    apply max_le _ (by linarith only [hn,kn,fn])
    by_cases i : 1/10 ≤ empirical w.1 (spr S W d q)
    · exact (flag_le _).trans (by linarith only [show H w.1=1 from flag_one i,fn,kn])
    by_cases j : 1/10 ≤ empirical w.2 (spr S V d p)
    · exact (flag_le _).trans (by linarith only [show K w.2=1 from flag_one j,fn,hn])
    apply le_trans _ (le_add_of_nonneg_right kn)
    apply le_trans _ (le_add_of_nonneg_right hn)
    apply flag_mono
    intro g
    exact ⟨miss_bound pos g.2.1 (lt_of_not_ge i),miss_bound pos g.2.2 (lt_of_not_ge j),g.1⟩
  rw [avg_add _ (fun w => F w+H w.1) (fun w => K w.2),
    avg_add _ F (fun w => H w.1),lists,pair_avg_eq _ _ F,pair_avg_eq _ _ (fun w => H w.1),
    pair_avg_eq _ _ (fun w => K w.2)] at b
  simp only [avg_const (seq_ne hq m),avg_const (seq_ne hp m),F,H,K] at b
  linarith only [enough pos hb,rare_tail hp pos hb y,rare_tail hq pos hb z,t,b]

#print axioms many_lists
end ShiftRoth.Pair
