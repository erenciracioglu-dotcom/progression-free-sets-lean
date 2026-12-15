import AERestart
import AEWeak
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G : Type*} [AddCommGroup G]
variable {m : ℕ}

lemma changed_domain {D M : Finset G} (hM : M.Nonempty) (f : G → Prop) (d : G)
    (hD : ∀ z ∈ M, z-d ∈ D)
    (hsize : (∑ z ∈ D, flag (f z)) ≤ size M / 100) :
    avg M (fun z => flag (f (z-d))) ≤ 1/100 := by
  unfold avg
  apply (div_le_iff₀ (size_pos.mpr hM)).2
  rw [sum_flag]
  rw [sum_flag] at hsize
  have k : size (M.filter fun z => f (z-d)) ≤ size (D.filter f) := by
    unfold size
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => z-d)
    · intro z hz
      have a := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨hD _ (mem_filter.mp hz).1,a⟩
    · intro z _ w _ h
      simpa [sub_eq_add_neg] using h
  linarith

lemma weak_local {S T T' M D H : Finset G} {B : ℝ} {u v : Fin m → G} {a x : G}
    (hm : 0 < m) (hM : M.Nonempty)
    (he : moves u a = moves v x)
    (hu : u ∈ weakTuples S T H D B m) (hv : v ∈ seqs T' m)
    (hg : ∀ y ∈ T', (99:ℝ)/100 ≤ goodAt S M y)
    (ml : size H ≤ size M) (hD : ∀ z ∈ M, z-(a-x) ∈ D) :
    9/10 * exp (-B) ≤ rate S T M (a-x) := by
  obtain ⟨_,hh⟩ := mem_filter.mp hu
  let e := fun z => errWeak S T B z u
  have excp := changed_domain hM e (a-x) hD (hh.trans (by linarith))
  have high := empirical_good hm hv hg
  have h : avg M (fun z => exp (-B) * (2 * empirical v (hit S z) - 1 -
          flag (e (z-(a-x))))) ≤ rate S T M (a-x) := by
    apply avg_mono
    intro z _
    rw [← empirical_shift he]
    exact low_hit _ _ hm
  rw [mul_avg,avg_sub,avg_sub, mul_avg,avg_const hM] at h
  apply le_trans _ h
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

theorem weak_inside {S W X : Finset G} (T M : G → Finset G) (hX : X.Nonempty)
    (hW : W.Nonempty) (hM : ∀ x ∈ X, M x |>.Nonempty)
    (hm : 0 < m) {B q : ℝ} (hB : 10 ≤ B) (hq : 0 < q)
    (ht : ∀ x ∈ X, q ≤ size (T x))
    (hw : ∀ x ∈ X, ∀ y ∈ T x, y+x ∈ W)
    (hg : ∀ x ∈ X, ∀ y ∈ T x, (99:ℝ)/100 ≤ goodAt S (M x) y)
    (hD : ∀ x ∈ X, ∀ z ∈ M x, z+x ∈ W)
    (hcost : ∀ x ∈ X, 2 * size W * exp (-(m:ℝ)*B*2/5) ≤ size (M x) / 100) :
    ∃ Z ⊆ X, ∃ a ∈ Z, size X * (q^m/2) ≤ size W^m * size Z ∧
      ∀ x ∈ Z, 9/10 * exp (-B) ≤ rate S (T x) (M a) (x-a) := by
  obtain ⟨r,hr,small⟩ := exists_min_image X (fun x => size (M x)) hX
  let Tu := fun x => weakTuples S (T x) (M r) (translate W (-x)) B m
  let Img := fun x => (Tu x).image (fun u => moves u x)
  have sub : ∀ x ∈ X, Img x ⊆ seqs W m := by
    intro x hx w hw'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw'
    exact shifted_good (hw x hx) (mem_filter.mp hu).1
  have lower : ∀ x ∈ X, q^m/2 ≤ size (Img x) := by
    intro x hx
    have eq : size (Img x) = size (Tu x) := by
      simp only [size,Img,card_image_of_injective _ (moves_inj x)]
    rw [eq]
    have hp := lt_of_lt_of_le hq (ht x hx)
    have hc : 2*size (translate W (-x))*exp (-(m:ℝ)*B*2/5) ≤ size (M r)/100 := by
      rw [size_translate]
      exact hcost r hr
    apply le_trans _ (weak_tuple_bound (S:=S) (size_pos.mp hp) (hM r hr) hm hB hc)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hq.le (ht x hx) m) (by norm_num)
  have hu : (seqs W m).Nonempty := size_pos.mp (by rw [size_seqs]; exact pow_pos (size_pos.mpr hW) _)
  obtain ⟨w,_,Z,zsub,zne,count,inw⟩ := common_ne hX hu Img
    (show 0 < q^m/2 by positivity) sub lower
  obtain ⟨a,ha⟩ := zne
  rw [size_seqs] at count
  refine ⟨Z,zsub,a,ha,count,?_⟩
  intro x hx
  obtain ⟨u,hu,eu⟩ := mem_image.mp (inw a ha)
  obtain ⟨v,hv,ev⟩ := mem_image.mp (inw x hx)
  apply weak_local hm (hM a (zsub ha)) (ev.trans eu.symm) hv (mem_filter.mp hu).1
    (hg a (zsub ha)) (small a (zsub ha))
  intro z hz
  rw [translate_mem]
  convert hD a (zsub ha) z hz using 2
  abel

#print axioms weak_inside
end ShiftRoth.Pair.Optimize

