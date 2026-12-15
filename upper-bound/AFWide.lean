import AFTest
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G : Type*} [AddCommGroup G] {P Q T M D S : Finset G}
variable {m : ℕ} {B θ : ℝ} {d a x : G}

def offset (d : G) (t : G × G) := (t.1-d,t.2-d)

def Wide (S T M P Q : Finset G) (θ B : ℝ) (m : ℕ) (d : G) :=
  3/4 ≤ avg (M ×ˢ T) (fun t =>
      flag (exp (-((m:ℝ)*B)) ≤ prob S P Q θ m (offset d t)))

lemma gap_shift {u v : Fin m → G} (he : moves u a = moves v x) (S : Finset G) (z : G) :
    empirical u (gaps S (z-(a-x))) = empirical v (gaps S z) := by
  apply avg_congr
  intro i _
  have h : u i + a = v i + x := congrFun he i
  have k : u i - (z-(a-x)) = v i - z := by
    rw [show u i - (z-(a-x)) = (u i + a) - x - z by abel,h,add_sub_cancel_right]
  simp only [gaps,bad,k]

lemma few_misses (hm : M.Nonempty) (hh : Good S T M (1/10000))
    {u : Fin m → G} (pos : 0 < m) (hu : u ∈ seqs T m) :
    avg M (fun z => flag (¬empirical u (gaps S z) ≤ 1/10)) ≤ 1/100 := by
  apply below_markov hm (by norm_num : (0:ℝ) < 1/10)
    (f:=fun z => empirical u (gaps S z))
  · exact fun _ _ => avg_nonneg fun _ _ => flag_nn _
  unfold empirical
  rw [avg_swap]
  exact avg_upper (fin_ne pos) fun i _ => (hh _ (mem_seqs.mp hu i)).trans (by norm_num)

lemma shift_count {f : G × G → Prop} (ht : T.Nonempty) (hm : M.Nonempty)
    (g : ∀ t ∈ M ×ˢ T, offset d t ∈ D ×ˢ D)
    (h : (∑ t ∈ D ×ˢ D, flag (f t)) ≤ size M*size T/8) :
    avg (M ×ˢ T) (fun t => flag (f (offset d t))) ≤ 1/8 := by
  unfold avg
  rw [div_le_iff₀ (size_pos.mpr (hm.product ht)),sum_flag,size_product]
  rw [sum_flag] at h
  have r : size ((M ×ˢ T).filter fun t => f (offset d t)) ≤ size ((D ×ˢ D).filter f) := by
    unfold size
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (offset d)
    · intro t h'
      obtain ⟨p,q⟩ := mem_filter.mp h'
      exact mem_filter.mpr ⟨g t p,q⟩
    · intro t _ u _ eq
      have e1 : t.1-d = u.1-d := congrArg Prod.fst eq
      have e2 : t.2-d = u.2-d := congrArg Prod.snd eq
      exact Prod.ext (sub_left_injective e1) (sub_left_injective e2)
  linarith only [r,h]

def paired (x : G) (w : Lists G G m) := (moves w.1 x,moves w.2 x)
lemma paired_inj (x : G) : Function.Injective (paired (m:=m) x) := by
  intro u v e
  exact Prod.ext (moves_inj x (congrArg Prod.fst e)) (moves_inj x (congrArg Prod.snd e))

lemma wide (ht : T.Nonempty) (hm : M.Nonempty) (pos : 0 < m)
    (rows : Both S T M (1/10000))
    (guard : ∀ t ∈ M ×ˢ T, offset (a-x) t ∈ D ×ˢ D)
    {u v : Lists G G m} (he : paired a u = paired x v)
    (hu : u ∈ successLists S D T M P Q θ B m) (hv : v ∈ lists T M m) :
    Wide S T M P Q θ B m (a-x) := by
  obtain ⟨_,passu,cnt⟩ := mem_filter.mp hu
  let f := exception S P Q θ B u
  have c : avg (M ×ˢ T) (fun t => flag (f (offset (a-x) t))) ≤ 1/8 :=
    shift_count ht hm guard cnt
  let A := fun z => flag (¬empirical v.1 (gaps S z) ≤ 1/10)
  let C := fun y => flag (¬empirical v.2 (gaps S y) ≤ 1/10)
  have r1 : avg M A ≤ 1/100 := few_misses hm rows.1 pos (mem_product.mp hv).1
  have r2 : avg T C ≤ 1/100 := few_misses ht rows.2 pos (mem_product.mp hv).2
  let L := fun t : G × G => flag (f (offset (a-x) t))
  have p : 3/4 ≤ avg (M ×ˢ T) (fun t => 1-A t.1-C t.2-L t) := by
    rw [avg_sub _ (fun t : G × G => 1-A t.1-C t.2) L,
      avg_sub _ (fun t : G × G => 1-A t.1) (fun t => C t.2),
      avg_sub _ (fun _ => 1) (fun t : G × G => A t.1),avg_const (hm.product ht),
      pair_avg_eq _ _ (fun t => A t.1),pair_avg_eq _ _ (fun t => C t.2)]
    simp only [avg_const ht,avg_const hm]
    dsimp only [L]
    linarith only [r1,r2,c]
  apply le_trans p
  apply avg_mono
  intro t _
  have la : 0 ≤ A t.1 := flag_nn _
  have lc : 0 ≤ C t.2 := flag_nn _
  have ll : 0 ≤ L t := flag_nn _
  by_cases y : empirical v.1 (gaps S t.1) ≤ 1/10
  · by_cases z : empirical v.2 (gaps S t.2) ≤ 1/10
    · have e : test S θ u (offset (a-x) t) := by
        refine ⟨passu,?_,?_⟩
        · exact (gap_shift (show moves u.1 a = moves v.1 x from congrArg Prod.fst he) S t.1).trans_le y
        exact (gap_shift (show moves u.2 a = moves v.2 x from congrArg Prod.snd he) S t.2).trans_le z
      by_cases b : exp (-((m:ℝ)*B)) ≤ prob S P Q θ m (offset (a-x) t)
      · rw [flag_one b]
        linarith only [la,lc,ll]
      have zl : L t = 1 := flag_one (show f (offset (a-x) t) from ⟨e,lt_of_not_ge b⟩)
      exact le_trans (by linarith only [la,lc,zl] : _ ≤ (0:ℝ)) (flag_nn _)
    have zc : C t.2 = 1 := flag_one z
    exact le_trans (by linarith only [la,ll,zc] : _ ≤ (0:ℝ)) (flag_nn _)
  have za : A t.1 = 1 := flag_one y
  exact le_trans (by linarith only [lc,ll,za] : _ ≤ (0:ℝ)) (flag_nn _)

#print axioms wide
end ShiftRoth.Pair
