import AEWeak
noncomputable section
namespace ShiftRoth
open Real Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] {m : ℕ}

def errStrong (S T : Finset G) (t : ℝ) (z : G) (u : Fin m → G) :=
  2*t < |empirical u (hit S z) - row S T z|

def strongTuples (S T M D : Finset G) (t : ℝ) (n : ℕ) :=
  (seqs T n).filter fun u => exc D (errStrong S T t) u ≤ t * size M

def eRate (S M : Finset G) (u : Fin m → G) (d : G) :=
  avg M (fun z => empirical u (hit S (z-d)))

lemma strong_tuple_bound {S T M D : Finset G} (hT : T.Nonempty) (hM : M.Nonempty)
    (hm : 0 < m) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    (hcost : 2 * size D * (2 * exp (-(m:ℝ)*t^2)) ≤ t * size M) :
    size T ^ m / 2 ≤ size (strongTuples S T M D t m) := by
  rw [←size_seqs]
  apply many_good D _ _ (mul_pos h0 (size_pos.mpr hM)) _ hcost
  intro z _
  exact strong_tail hT hm (hit S z) (fun _ _ => ⟨flag_nn _, flag_le _⟩) h0 h1

lemma shifted_mass {D M : Finset G} (hM : M.Nonempty) (f : G → Prop) (d : G)
    (hD : ∀ z, f z → z ∈ D) {t : ℝ}
    (hsize : (∑ z ∈ D, flag (f z)) ≤ t * size M) :
    avg M (fun z => flag (f (z-d))) ≤ t := by
  unfold avg
  apply (div_le_iff₀ (size_pos.mpr hM)).2
  rw [sum_flag]
  rw [sum_flag] at hsize
  apply le_trans _ hsize
  unfold size
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => z-d)
  · intro z hz
    have a := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨hD _ a,a⟩
  · intro z _ w _ h
    simpa [sub_eq_add_neg] using h

lemma strong_rate {S T M D : Finset G} (hM : M.Nonempty) (hm : 0 < m)
    {t : ℝ} (h0 : 0 < t) {u : Fin m → G} (hu : u ∈ strongTuples S T M D t m)
    (hD : ∀ y ∈ T, ∀ z, y-z ∈ S → z ∈ D) (d : G) :
    |eRate S M u d - rate S T M d| ≤ 3*t := by
  obtain ⟨hu,hs⟩ := mem_filter.mp hu
  let e := fun z => errStrong S T t z u
  have excD : ∀ z, e z → z ∈ D := by
    intro z hz
    by_contra h
    have a : ∀ y ∈ T, hit S z y = 0 := fun y hy => flag_zero (fun hv => h (hD _ hy z hv))
    have b : ∀ i, hit S z (u i) = 0 := fun i => a _ (mem_seqs.mp hu i)
    have aa : empirical u (hit S z) = 0 := by simp [empirical, avg, b]
    have bb : row S T z = 0 := by
      unfold row avg
      rw [sum_eq_zero a,zero_div]
    change 2*t < |empirical u (hit S z) - row S T z| at hz
    rw [aa,bb,sub_zero,abs_zero] at hz
    linarith
  have cost := shifted_mass hM e d excD hs
  have bound : ∀ z, |empirical u (hit S z) - row S T z| ≤ 2*t + flag (e z) := by
    intro z
    by_cases h : e z
    · rw [flag_one h]
      have hne : T.Nonempty := ⟨_,mem_seqs.mp hu ⟨0,hm⟩⟩
      have hl : 0 ≤ row S T z := avg_nonneg (fun _ _ => flag_nn _)
      have hh : row S T z ≤ 1 := avg_upper hne (fun _ _ => flag_le _)
      have wl : 0 ≤ empirical u (hit S z) := avg_nonneg (fun _ _ => flag_nn _)
      have wh : empirical u (hit S z) ≤ 1 :=
        avg_upper ⟨⟨0,hm⟩,mem_univ _⟩ (fun _ _ => flag_le _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [flag_zero h,add_zero]
      exact le_of_not_gt h
  let E := fun z => empirical u (hit S (z-d))
  let R := fun z => row S T (z-d)
  let A := fun z => 2*t + flag (e (z-d))
  have av : avg M A ≤ 3*t := by
    dsimp [A]
    rw [avg_add M (fun _ => 2*t),avg_const hM]
    linarith
  have b1 : avg M E - avg M R ≤ 3*t := by
    rw [←avg_sub]
    exact (avg_mono (fun z _ => (abs_le.mp (bound (z-d))).2)).trans av
  have b2 : avg M R - avg M E ≤ 3*t := by
    rw [←avg_sub]
    apply le_trans _ av
    apply avg_mono
    intro z _
    change row S T (z-d) - empirical u (hit S (z-d)) ≤ 2*t + flag (e (z-d))
    linarith [(abs_le.mp (bound (z-d))).1]
  change |avg M E - avg M R| ≤ _
  exact abs_le.mpr ⟨by linarith,b1⟩

lemma moved_rate (S M : Finset G) (u : Fin m → G) (x d : G) :
    eRate S M (moves u x) d = eRate S M u (d+x) := by
  apply avg_congr
  intro z _
  apply avg_congr
  intro i _
  simp only [hit,moves,show u i + x - (z-d) = u i - (z-(d+x)) by abel]

/-- The pair of simultaneous approximations needed for repeated shifts. -/
lemma compare_rates {a b A B C D E : ℝ} (x : ℝ)
    (h1 : |a-A| ≤ 3*x) (h2 : |b-B| ≤ 3*x)
    (h3 : |a-C| ≤ 3*x) (h4 : |b-D| ≤ 3*x)
    (h5 : |E-C| ≤ 3*x) (h6 : |E-D| ≤ 3*x) :
    |A-B| ≤ 18*x := by
  rw [abs_le] at *
  constructor <;> linarith

theorem double_transfer {A S M : Finset G} {V : G → Finset G} {U W : Fin m → G}
    {t : ℝ}
    (c : ∀ x ∈ A, ∀ d, |eRate S M U d - rate S (V x) M d| ≤ 3*t)
    (e : ∀ x ∈ A, ∀ d, |eRate S M W d - rate S (V x) M (d+x)| ≤ 3*t)
    {a x y : G} (ha : a ∈ A) (hx : x ∈ A) (hy : y ∈ A) (d : G) :
    |rate S (V a) M (d+(x-y)) - rate S (V a) M d| ≤ 18*t := by
  have k := compare_rates t (c a ha ((d-y)+x)) (c a ha ((d-y)+y))
    (c x hx ((d-y)+x)) (c y hy ((d-y)+y)) (e x hx (d-y)) (e y hy (d-y))
  rwa [sub_add_cancel, show d-y+x = d+(x-y) by abel] at k

theorem strong_sample {S M D W X Y : Finset G} (T : G → Finset G) (hX : X.Nonempty)
    (hW : W.Nonempty) (hM : M.Nonempty) (hY : Y.Nonempty)
    (hm : 0 < m) {t q : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (hq : 0 < q)
    (ht : ∀ x ∈ X, q ≤ size (T x))
    (hw : ∀ x ∈ X, ∀ y ∈ T x, y+x ∈ W)
    (hy : ∀ x ∈ X, T x ⊆ Y)
    (hD : ∀ x ∈ X, ∀ y ∈ T x, ∀ z, y-z ∈ S → z ∈ D)
    (hcost : 2 * size D * (2 * exp (-(m:ℝ)*t^2)) ≤ t * size M) :
    ∃ Z ⊆ X, Z.Nonempty ∧ size X * ((q^m/2)^2) ≤ (size Y^m * size W^m) * size Z ∧
      ∀ a ∈ Z, ∀ x ∈ Z, ∀ y ∈ Z, ∀ d : G,
      |rate S (T a) M (d+(x-y)) - rate S (T a) M d| ≤ 18*t := by
  let Tu := fun x => strongTuples S (T x) M D t m
  let Img := fun x => (Tu x) ×ˢ ((Tu x).image (fun u => moves u x))
  let U := (seqs Y m) ×ˢ (seqs W m)
  have sub : ∀ x ∈ X, Img x ⊆ U := by
    intro x hx w hw'
    obtain ⟨hu,hv⟩ := mem_product.mp hw'
    obtain ⟨v,hv,r⟩ := mem_image.mp hv
    refine mem_product.mpr ⟨mem_seqs.mpr (fun i => hy x hx (mem_seqs.mp (mem_filter.mp hu).1 i)),?_⟩
    rw [←r]
    exact shifted_good (hw x hx) (mem_filter.mp hv).1
  have lower : ∀ x ∈ X, (q^m/2)^2 ≤ size (Img x) := by
    intro x hx
    have eq : size ((Tu x).image fun u => moves u x) = size (Tu x) := by
      simp only [size,card_image_of_injective _ (moves_inj x)]
    have hp := lt_of_lt_of_le hq (ht x hx)
    dsimp only [Img]
    rw [size_product,eq,←sq]
    apply pow_le_pow_left₀ (by positivity)
    apply le_trans _ (strong_tuple_bound (S:=S) (size_pos.mp hp) hM hm h0 h1 hcost)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hq.le (ht x hx) m) (by norm_num)
  have hu : U.Nonempty := size_pos.mp (by
    dsimp only [U]
    rw [size_product,size_seqs,size_seqs]
    exact mul_pos (pow_pos (size_pos.mpr hY) _) (pow_pos (size_pos.mpr hW) _))
  obtain ⟨w,_,Z,zsub,zne,count,inw⟩ := common_ne hX hu Img
    (show 0 < (q^m/2)^2 by positivity) sub lower
  dsimp only [U] at count
  rw [size_product,size_seqs,size_seqs] at count
  have a : ∀ x ∈ Z, ∀ d, |eRate S M w.1 d - rate S (T x) M d| ≤ 3*t := by
    intro x hx
    exact strong_rate hM hm h0 (mem_product.mp (inw x hx)).1 (hD x (zsub hx))
  have b : ∀ x ∈ Z, ∀ d, |eRate S M w.2 d - rate S (T x) M (d+x)| ≤ 3*t := by
    intro x hx d
    obtain ⟨v,hv,e⟩ := mem_image.mp (mem_product.mp (inw x hx)).2
    rw [←e,moved_rate]
    exact strong_rate hM hm h0 hv (hD x (zsub hx)) _
  exact ⟨Z,zsub,zne,count,fun _ ha _ hx _ hy => double_transfer a b ha hx hy⟩

#print axioms strong_sample
end ShiftRoth
