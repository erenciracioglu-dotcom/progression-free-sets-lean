import AEProb

noncomputable section
namespace ShiftRoth
open Real Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G]
variable {m : ℕ}

def hit (S : Finset G) (z y : G) := flag (y-z ∈ S)
def row (S T : Finset G) (z : G) := avg T (hit S z)
def goodAt (S M : Finset G) (y : G) := avg M (fun z => hit S z y)
def rate (S T M : Finset G) (d : G) := avg M (fun z => row S T (z-d))
def errWeak (S T : Finset G) (B : ℝ) (z : G) (u : Fin m → G) :=
  1/2 ≤ empirical u (hit S z) ∧ row S T z < exp (-B)
def weakTuples (S T M D : Finset G) (B : ℝ) (n : ℕ) :=
  (seqs T n).filter fun u => exc D (errWeak S T B) u ≤ size M / 100

def moves (u : Fin m → G) (x : G) : Fin m → G := fun i => u i + x
lemma moves_inj (x : G) : Function.Injective (fun u : Fin m → G => moves u x) := by
  intro u v heq
  ext i
  exact add_right_cancel (congrFun heq i)

lemma empirical_good {S T M : Finset G} (hm : 0 < m) {u : Fin m → G}
    (hu : u ∈ seqs T m) (hg : ∀ y ∈ T, (99:ℝ)/100 ≤ goodAt S M y) :
    (99:ℝ)/100 ≤ avg M (fun z => empirical u (hit S z)) := by
  unfold empirical
  rw [avg_swap]
  refine avg_lower ⟨⟨0,hm⟩,mem_univ _⟩ ?_
  intro i _
  exact hg _ (mem_seqs.mp hu i)

lemma empirical_shift {u v : Fin m → G} {a x : G}
    (he : moves u a = moves v x) (S : Finset G) (z : G) :
    empirical u (hit S (z-(a-x))) = empirical v (hit S z) := by
  unfold empirical
  apply avg_congr
  intro i _
  have h : u i + a = v i + x := congrFun he i
  have k : u i - (z-(a-x)) = v i - z := by
    rw [show u i - (z-(a-x)) = (u i + a) - x - z by abel, h,add_sub_cancel_right]
  simp only [hit,k]

lemma changed_points {D M : Finset G} (hM : M.Nonempty) (f : G → Prop) (d : G)
    (hD : ∀ z, f z → z ∈ D)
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
      exact mem_filter.mpr ⟨hD _ a,a⟩
    · intro z _ w _ h
      simpa [sub_eq_add_neg] using h
  linarith

lemma weak_tuple_bound {S T M D : Finset G} (hT : T.Nonempty) (hM : M.Nonempty)
    (hm : 0 < m) {B : ℝ} (hB : 10 ≤ B)
    (hcost : 2 * size D * exp (-(m:ℝ)*B*2/5) ≤ size M / 100) :
    size T ^ m / 2 ≤ size (weakTuples S T M D B m) := by
  rw [←size_seqs]
  apply many_good D _ _ (div_pos (size_pos.mpr hM) (by norm_num)) _ hcost
  intro z hz
  by_cases hr : row S T z < exp (-B)
  · apply le_trans _ (weak_tail hT hm (fun y => y-z ∈ S) hB hr.le)
    exact sum_le_sum (fun u _ => flag_mono And.left)
  · have v : ∀ u : Fin m → G, ¬errWeak S T B z u := fun u hu => hr hu.2
    have h0 := size_nonneg (seqs T m)
    simp_rw [flag_zero (v _)]
    rw [sum_const_zero]
    exact mul_nonneg h0 (exp_pos _).le

lemma low_hit {S T : Finset G} {B : ℝ} (z : G) (u : Fin m → G) (hm : 0 < m) :
    exp (-B) * (2*empirical u (hit S z) - 1 - flag (errWeak S T B z u)) ≤ row S T z := by
  have h0 : 0 ≤ row S T z := avg_nonneg (fun _ _ => flag_nn _)
  have h1 : empirical u (hit S z) ≤ 1 :=
    avg_upper ⟨⟨0,hm⟩,mem_univ _⟩ (fun _ _ => flag_le _)
  by_cases h : 1/2 ≤ empirical u (hit S z)
  · by_cases v : row S T z < exp (-B)
    · rw [flag_one (show errWeak S T B z u from ⟨h,v⟩)]
      exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)).trans h0
    · exact (mul_le_of_le_one_right (exp_pos _).le (by
        linarith [flag_nn (errWeak S T B z u)])).trans (le_of_not_gt v)
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by
      linarith [flag_nn (errWeak S T B z u)])).trans h0

lemma weak_transfer {S T T' M D : Finset G} {B : ℝ} {u v : Fin m → G} {a x : G}
    (hm : 0 < m) (hM : M.Nonempty)
    (he : moves u a = moves v x)
    (hu : u ∈ weakTuples S T M D B m) (hv : v ∈ seqs T' m)
    (hg : ∀ y ∈ T', (99:ℝ)/100 ≤ goodAt S M y)
    (hD : ∀ y ∈ T, ∀ z, y-z ∈ S → z ∈ D) :
    9/10 * exp (-B) ≤ rate S T M (a-x) := by
  obtain ⟨hu,hh⟩ := mem_filter.mp hu
  let e := fun z => errWeak S T B z u
  have heD : ∀ z, e z → z ∈ D := by
    intro z hz
    by_contra v
    have h : empirical u (hit S z) = 0 := by
      have a : ∀ i, hit S z (u i) = 0 := fun i => flag_zero
        (fun ht => v (hD _ (mem_seqs.mp hu i) z ht))
      simp [empirical,avg,a]
    linarith [hz.1]
  have excp := changed_points hM e (a-x) heD hh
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

lemma shifted_good {T W : Finset G} {x : G} (h : ∀ y ∈ T, y+x ∈ W)
    {u : Fin m → G} (hu : u ∈ seqs T m) : moves u x ∈ seqs W m := by
  exact mem_seqs.mpr (fun i => h _ (mem_seqs.mp hu i))

/-- Weak sampling with sources allowed to depend arbitrarily on the shifts.
The first output inequality is the lower bound on the number of shifts,
cleared of its cardinality denominators. -/
theorem weak_sample {S M D W X : Finset G} (T : G → Finset G) (hX : X.Nonempty)
    (hW : W.Nonempty) (hM : M.Nonempty)
    (hm : 0 < m) {B q : ℝ} (hB : 10 ≤ B) (hq : 0 < q)
    (ht : ∀ x ∈ X, q ≤ size (T x))
    (hw : ∀ x ∈ X, ∀ y ∈ T x, y+x ∈ W)
    (hg : ∀ x ∈ X, ∀ y ∈ T x, (99:ℝ)/100 ≤ goodAt S M y)
    (hD : ∀ x ∈ X, ∀ y ∈ T x, ∀ z, y-z ∈ S → z ∈ D)
    (hcost : 2 * size D * exp (-(m:ℝ)*B*2/5) ≤ size M / 100) :
    ∃ Z ⊆ X, ∃ a ∈ Z, size X * (q^m/2) ≤ size W^m * size Z ∧
      ∀ x ∈ Z, 9/10 * exp (-B) ≤ rate S (T a) M (a-x) := by
  let Tu := fun x => weakTuples S (T x) M D B m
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
    apply le_trans _ (weak_tuple_bound (S:=S) (size_pos.mp hp) hM hm hB hcost)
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
  exact weak_transfer hm hM (eu.trans ev.symm) hu (mem_filter.mp hv).1
    (hg x (zsub hx)) (hD a (zsub ha))

#print axioms weak_sample
end ShiftRoth
