import AGWide
import AGRectangle
import AFHold
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical

variable {G : Type*} [AddCommGroup G] {P Q M T S W V : Finset G}
variable {B θ e : ℝ} {m : ℕ} {d p q : G}

lemma rare_tail (hp : P.Nonempty) (pos : 0 < m) (hb : 1 ≤ B) (hh : 1 ≤ e*B)
    (h : avg P (spr S W d q) ≤ exp (-(50*B))) :
    avg (seqs P m) (fun u => flag (e ≤ empirical u (spr S W d q))) ≤
      exp (-(4*(m:ℝ)*(e*B))) := by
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
  refine le_trans (markov_exp hp pos _ _ 1 (50*B*(e)) mgf ?_) ?_
  · intro u _ hu
    rw [empirical_mul]
    exact mul_le_mul_of_nonneg_left hu (by linarith)
  apply mul_le_mul_of_nonneg_left _ (size_nonneg _)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m),Nat.cast_nonneg (α:=ℝ) m]

lemma miss_left (_pos : 0 < m) {u : Fin m → G}
    (h : empirical u (gaps S (q-d)) ≤ e) (t : empirical u (spr S W d q) < e) :
    empirical u (miss (fun y => y+d ∈ W)) ≤ 2*e := by
  have e : empirical u (miss (fun y => y+d ∈ W)) ≤
      empirical u (gaps S (q-d)) + empirical u (spr S W d q) := by
    unfold empirical
    rw [←avg_add]
    apply avg_mono
    intro i _
    simp only [miss,gaps,bad,spr,spark,show u i - (q-d) = u i+d-q by abel]
    by_cases b : u i+d ∈ W <;> by_cases c : u i+d-q ∈ S <;> norm_num [b,c]
  linarith

theorem many_lists (hp : P.Nonempty) (hq : Q.Nonempty) (pos : 0 < m) (hb : 1 ≤ B) (hh : 1 ≤ e*B)
    (y : avg P (spr S W d q) ≤ exp (-(50*B)))
    (z : avg Q (spr S V d p) ≤ exp (-(50*B)))
    (t : exp (-((m:ℝ)*(e*B))) ≤ prob S P Q θ e m (offset d (q,p))) :
    exp (-(2*(m:ℝ)*(e*B))) ≤ avg (seqs P m) (fun u => avg (seqs Q m) (fun v =>
      flag (Listed (fun i => i+d ∈ W) (fun j => j+d ∈ V) (bad S) θ e u v))) := by
  let F := fun w : Lists G G m =>
    flag (Listed (fun i => i+d ∈ W) (fun j => j+d ∈ V) (bad S) θ e w.1 w.2)
  let H := fun u : Fin m → G => flag (e ≤ empirical u (spr S W d q))
  let K := fun v : Fin m → G => flag (e ≤ empirical v (spr S V d p))
  have b : prob S P Q θ e m (offset d (q,p)) ≤
      avg (lists P Q m) (fun w => F w + H w.1 + K w.2) := by
    apply avg_mono
    intro w _
    have hn : 0 ≤ H w.1 := flag_nn _
    have kn : 0 ≤ K w.2 := flag_nn _
    have fn : 0 ≤ F w := flag_nn _
    apply le_trans (b:=max (flag (test S θ e w (offset d (q,p)))) (0:ℝ)) (le_max_left _ _)
    apply max_le _ (by linarith only [hn,kn,fn])
    by_cases i : e ≤ empirical w.1 (spr S W d q)
    · exact (flag_le _).trans (by linarith only [show H w.1=1 from flag_one i,fn,kn])
    by_cases j : e ≤ empirical w.2 (spr S V d p)
    · exact (flag_le _).trans (by linarith only [show K w.2=1 from flag_one j,fn,hn])
    apply le_trans _ (le_add_of_nonneg_right kn)
    apply le_trans _ (le_add_of_nonneg_right hn)
    apply flag_mono
    intro g
    exact ⟨miss_left pos g.2.1 (lt_of_not_ge i),miss_left pos g.2.2 (lt_of_not_ge j),g.1⟩
  rw [avg_add _ (fun w => F w+H w.1) (fun w => K w.2),
    avg_add _ F (fun w => H w.1),lists,pair_avg_eq _ _ F,pair_avg_eq _ _ (fun w => H w.1),
    pair_avg_eq _ _ (fun w => K w.2)] at b
  simp only [avg_const (seq_ne hq m),avg_const (seq_ne hp m),F,H,K] at b
  linarith only [enough pos hh,rare_tail hp pos hb hh y,rare_tail hq pos hb hh z,t,b]

theorem compress_one (hp : P.Nonempty) (hq : Q.Nonempty) (ht : T.Nonempty) (hm : M.Nonempty)
    (h : Tune e B θ m)
    (wide : Wide S T M P Q θ e B m d)
    (a : outside S P W M d ≤ exp (-(80*B)))
    (b : outside S Q V T d ≤ exp (-(80*B))) :
    ∃ U R, Fits S P Q W V ((1+20*e)*θ) (200*B) d U R := by
  have hb : 1 ≤ B := by linarith [h.big]
  have ee := event_reduce hm hb (f:=fun z => avg P (spr S W d z))
    (fun _ _ => avg_nonneg fun _ _ => flag_nn _) a
  have f := event_reduce ht hb (f:=fun y => avg Q (spr S V d y))
    (fun _ _ => avg_nonneg fun _ _ => flag_nn _) b
  obtain ⟨⟨z,y⟩,_,r,g,t⟩ : ∃ r ∈ M ×ˢ T, avg P (spr S W d r.1) ≤ exp (-(50*B)) ∧
        avg Q (spr S V d r.2) ≤ exp (-(50*B)) ∧
        exp (-((m:ℝ)*(e*B))) ≤ prob S P Q θ e m (offset d r) := by
    by_contra! no
    let H := fun z => flag (¬ avg P (spr S W d z) ≤ exp (-(50*B)))
    let K := fun y => flag (¬ avg Q (spr S V d y) ≤ exp (-(50*B)))
    have g : 3/4 ≤ avg (M ×ˢ T) (fun r => H r.1+K r.2) := by
      apply le_trans wide
      apply avg_mono
      intro r hr
      have n1 : 0 ≤ H r.1 := flag_nn _
      have n2 : 0 ≤ K r.2 := flag_nn _
      by_cases i : avg P (spr S W d r.1) ≤ exp (-(50*B))
      · by_cases j : avg Q (spr S V d r.2) ≤ exp (-(50*B))
        · rw [flag_zero (no r hr i j).not_ge]
          exact add_nonneg n1 n2
        exact (flag_le _).trans (by linarith only [show K r.2=1 from flag_one j,n1])
      exact (flag_le _).trans (by linarith only [show H r.1=1 from flag_one i,n2])
    rw [avg_add (M ×ˢ T) (fun r => H r.1) (fun r => K r.2),pair_avg_eq,pair_avg_eq] at g
    simp only [avg_const ht,avg_const hm,H,K] at g
    linarith only [ee,f,g]
  have lower := many_lists hp hq h.nat hb h.high r g t
  obtain ⟨U,R,a1,b1,x,y,c1,c2,p⟩ := rectangle hp hq (bad_nn _) (bad_le _) h lower
  exact ⟨U,R,a1,b1,c1,c2,x,y,p⟩

#print axioms compress_one
end ShiftRoth.Pair.Moving
