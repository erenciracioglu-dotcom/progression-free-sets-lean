import AFWide
import AGTest
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {G : Type*} [AddCommGroup G] {P Q T M S : Finset G} {D U : Finset (G × G)}
variable {m : ℕ} {B θ e b : ℝ} {d a x : G}

def Wide (S T M P Q : Finset G) (θ e B : ℝ) (m : ℕ) (d : G) :=
  3/4 ≤ avg (M ×ˢ T) (fun t =>
      flag (exp (-((m:ℝ)*(e*B))) ≤ prob S P Q θ e m (offset d t)))

lemma few_misses (hm : M.Nonempty) (pe : 0 < e)
    {u : Fin m → G} (h : score S M u ≤ e/100) :
    avg M (fun z => flag (¬empirical u (gaps S z) ≤ e)) ≤ 1/100 := by
  apply below_markov hm pe (fun _ _ => avg_nonneg fun _ _ => bad_nn _ _ _)
  exact le_trans h (le_of_eq (by ring))

lemma shift_count {f : G × G → Prop} (ht : T.Nonempty) (hm : M.Nonempty)
    (g : ∀ t ∈ M ×ˢ T, offset d t ∈ D)
    (h : (∑ t ∈ D, flag (f t)) ≤ size M*size T/8) :
    avg (M ×ˢ T) (fun t => flag (f (offset d t))) ≤ 1/8 := by
  unfold avg
  rw [div_le_iff₀ (size_pos.mpr (hm.product ht)),sum_flag,size_product]
  rw [sum_flag] at h
  have r : size ((M ×ˢ T).filter fun t => f (offset d t)) ≤ size ((D).filter f) := by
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

lemma wide (ht : T.Nonempty) (hm : M.Nonempty) (pe : 0 < e)
    (guard : ∀ t ∈ M ×ˢ T, offset (a-x) t ∈ D)
    {u v : Lists G G m} (he : paired a u = paired x v)
    (hu : u ∈ successLists S P Q D θ e B b m) (hv : v ∈ successLists S T M U θ e B b m)
    (small : b ≤ size M*size T) :
    Wide S T M P Q θ e B m (a-x) := by
  obtain ⟨_,⟨passu,cnt⟩,_⟩ := mem_filter.mp hu
  obtain ⟨_,_,i,j⟩ := mem_filter.mp hv
  let f := exception S P Q θ e B u
  have c : avg (M ×ˢ T) (fun t => flag (f (offset (a-x) t))) ≤ 1/8 :=
    shift_count ht hm guard (cnt.trans (by linarith only [small]))
  let A := fun z => flag (¬empirical v.1 (gaps S z) ≤ e)
  let C := fun y => flag (¬empirical v.2 (gaps S y) ≤ e)
  have r1 : avg M A ≤ 1/100 := few_misses hm pe i
  have r2 : avg T C ≤ 1/100 := few_misses ht pe j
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
  by_cases y : empirical v.1 (gaps S t.1) ≤ e
  · by_cases z : empirical v.2 (gaps S t.2) ≤ e
    · have ev : test S θ e u (offset (a-x) t) := by
        refine ⟨passu,?_,?_⟩
        · exact (gap_shift (show moves u.1 a = moves v.1 x from congrArg Prod.fst he) S t.1).trans_le y
        exact (gap_shift (show moves u.2 a = moves v.2 x from congrArg Prod.snd he) S t.2).trans_le z
      by_cases b : exp (-((m:ℝ)*(e*B))) ≤ prob S P Q θ e m (offset (a-x) t)
      · rw [flag_one b]
        linarith only [la,lc,ll]
      have zl : L t = 1 := flag_one (show f (offset (a-x) t) from ⟨ev,lt_of_not_ge b⟩)
      exact le_trans (by linarith only [la,lc,zl] : _ ≤ (0:ℝ)) (flag_nn _)
    have zc : C t.2 = 1 := flag_one z
    exact le_trans (by linarith only [la,ll,zc] : _ ≤ (0:ℝ)) (flag_nn _)
  have za : A t.1 = 1 := flag_one y
  exact le_trans (by linarith only [lc,ll,za] : _ ≤ (0:ℝ)) (flag_nn _)

#print axioms wide
end ShiftRoth.Pair.Moving
