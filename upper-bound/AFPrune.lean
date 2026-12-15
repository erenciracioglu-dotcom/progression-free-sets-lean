import AFSift
import AETransfer
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G I : Type*} [AddCommGroup G]
variable {S T M : Finset G} {X : Finset I} {x : I → G} {t : ℝ}

def eps (t : ℝ) := 1/(10^12*t)
lemma eps_pos (h : 1 ≤ t) : 0 < eps t := by
  have u : 0 < t := by linarith
  unfold eps
  positivity
lemma eps_lim (h : 1 ≤ t) : eps t ≤ 1/1000000 := by
  unfold eps
  rw [div_le_iff₀ (by linarith)]
  linarith
lemma eps_inflate (h : 0 < t) : 100000 * eps t = eps (t/100000) := by
  unfold eps
  field_simp

lemma bad_swap (s : Sym S) (y z : G) : bad S y z = bad S z y := by
  have e : y-z ∈ S ↔ z-y ∈ S := by
    constructor <;> intro h <;> simpa using s _ h
  unfold bad
  rw [e]

structure Fine (S T M : Finset G) (t : ℝ) : Prop where
  ft : T.Nonempty
  fm : M.Nonempty
  both : Both S T M (1/10000)
  dense : failFrac S T M ≤ eps t

lemma Fine.swap (s : Sym S) (h : Fine S T M t) : Fine S M T t := by
  refine ⟨h.fm,h.ft,⟨h.both.2,h.both.1⟩,?_⟩
  unfold failFrac
  rw [avg_swap]
  exact le_trans (avg_mono fun i _ => avg_mono fun j _ => (bad_swap s j i).le) h.dense

lemma neglect {E : Finset I} (he : E.Nonempty) (f : I → ℝ)
    (fn : ∀ i ∈ E, 0 ≤ f i) {a : ℝ} (p : 0 < a) (h : avg E f ≤ a/2) :
    ∃ U ⊆ E, U.Nonempty ∧ size E/2 ≤ size U ∧ ∀ i ∈ U, f i ≤ a := by
  let g := fun i => f i ≤ a
  have q : avg E (fun i => flag (¬g i)) ≤ 1/2 :=
    below_markov he p fn (by linarith)
  rw [avg_compl he g] at q
  have v := half_filter he (p:=g) (by linarith)
  exact ⟨_,filter_subset _ _,size_pos.mp ((half_pos (size_pos.mpr he)).trans_le v),v,
    fun _ h => (mem_filter.mp h).2⟩

lemma prune_cols (s : Sym S) (ht : T.Nonempty) (hm : M.Nonempty) (h : 1 ≤ t)
    (p : Good S T M (eps t/2)) :
    ∃ N ⊆ M, size M/2 ≤ size N ∧ Fine S T N t := by
  have e : avg M (fun z => avg T (bad S z)) ≤ (1/10000)/2 := by
    rw [avg_swap]
    apply avg_upper ht
    intro y hy
    apply (avg_mono (s:=M) (fun z _ => (bad_swap s z y).le)).trans
    exact (p y hy).trans (by linarith only [eps_lim h])
  obtain ⟨N,sub,ne,card,col⟩ := neglect hm _ (fun _ _ => avg_nonneg (fun _ _ => bad_nn _ _ _))
    (by norm_num : (0:ℝ) < 1/10000) e
  have r : Good S T N (eps t) := by
    intro y hy
    have u := p y hy
    unfold avg at u ⊢
    rw [div_le_iff₀ (size_pos.mpr hm)] at u
    rw [div_le_iff₀ (size_pos.mpr ne)]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => bad_nn S y z)).trans
      (by linarith only [u,mul_le_mul_of_nonneg_left card (eps_pos h).le])
  refine ⟨N,sub,card,ht,ne,⟨fun i hi => (r i hi).trans (by linarith [eps_lim h]),col⟩,
    avg_upper ht r⟩

lemma prune_labels (s : Sym S) (hx : X.Nonempty) (hm : M.Nonempty) (h : 1 ≤ t)
    (e : avg X (fun i => avg M (bad S (x i))) ≤ eps t/4) :
    ∃ U ⊆ X, ∃ N ⊆ M, size X/2 ≤ size U ∧ size M/2 ≤ size N ∧ Fine S (U.image x) N t := by
  obtain ⟨U,sub,ne,card,row⟩ := neglect hx _ (fun _ _ => avg_nonneg (fun _ _ => bad_nn _ _ _))
    (half_pos (eps_pos h)) (e.trans (by linarith))
  have p : Good S (U.image x) M (eps t/2) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact row i hi
  obtain ⟨N,su,c,f⟩ := prune_cols s (ne.image x) hm h p
  exact ⟨U,sub,N,su,card,c,f⟩

#print axioms prune_labels
end ShiftRoth.Pair
