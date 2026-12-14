import AEStrong
import AESift
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical
variable {G I : Type*}

def reps (P : Finset I) (f : I → G) (v : G) := size (P.filter (fun i => f i = v))

lemma reps_sum (P : Finset I) (f : I → G) (W : Finset G) :
    ∑ v ∈ W, reps P f v = size (P.filter fun i => f i ∈ W) := by
  unfold reps size
  rw [←Nat.cast_sum]
  exact congrArg (fun n : ℕ => (n:ℝ)) (sum_card_fiberwise_eq_card_filter P W f)

lemma small_image {P : Finset I} {f : I → G} {W : Finset G} {x g : ℝ}
    (h : ∀ v ∈ W, x ≤ g * reps P f v) (hg : 0 ≤ g) :
    size W * x ≤ g * size P := by
  refine (bound_sum h).trans ?_
  rw [←mul_sum,reps_sum]
  exact mul_le_mul_of_nonneg_left (size_mono (filter_subset _ _)) hg

lemma large_image {P U : Finset I} (f : I → G) (sub : U ⊆ P) {x g : ℝ}
    (h : ∀ i ∈ U, g * reps P f (f i) ≤ x) (hg : 0 ≤ g) :
    g * size U ≤ size (U.image f) * x := by
  have v : g * size U ≤ g * size (P.filter fun i => f i ∈ U.image f) :=
    mul_le_mul_of_nonneg_left
      (size_mono (fun i hi => mem_filter.mpr ⟨sub hi, mem_image_of_mem f hi⟩)) hg
  rw [←reps_sum, mul_sum] at v
  apply v.trans
  apply sum_bound
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact h i hi

def popular (X : Finset G) (T : G → Finset I) (q : ℝ) :=
  X.filter (fun x => q ≤ size (T x))

lemma many_popular {X : Finset G} {Y : Finset I} (hY : Y.Nonempty)
    (T : G → Finset I) (sub : ∀ x ∈ X, T x ⊆ Y)
    {q : ℝ} (hq : 0 ≤ q)
    (a : size X * size Y * (2*q) ≤ ∑ x ∈ X, size (T x)) :
    size X * q ≤ size (popular X T (size Y * q)) := by
  let v := fun x => size Y * q ≤ size (T x)
  have b : ∑ x ∈ X, size (T x) ≤ ∑ x ∈ X, (size Y * q + size Y * flag (v x)) := by
    apply sum_le_sum
    intro x hx
    by_cases h : v x
    · rw [flag_one h,mul_one]
      exact (size_mono (sub x hx)).trans (le_add_of_nonneg_left
        (mul_nonneg (size_nonneg _) hq))
    · rw [flag_zero h,mul_zero,add_zero]
      exact le_of_not_ge h
  rw [sum_add_distrib, sum_size_mul, ←mul_sum, sum_flag] at b
  apply le_of_mul_le_mul_left _ (size_pos.mpr hY)
  change size Y * (size X*q) ≤ size Y * size (X.filter v)
  linarith

variable [AddCommGroup G]

def plus (p : G × G) := p.2 + p.1
def land (T W : Finset G) (x : G) := T.filter (fun y => y+x ∈ W)

lemma lands_count (X T W : Finset G) :
    size ((X ×ˢ T).filter fun i => plus i ∈ W) = ∑ x ∈ X, size (land T W x) := by
  rw [←sum_flag,sum_product]
  simp_rw [sum_flag]
  rfl

lemma large_zone {X T : Finset G} {g : ℝ} (hg : 0 < g) (hx : X.Nonempty)
    (W : Finset G) (hW : ∀ v ∈ W, size X ≤ g * reps (X ×ˢ T) plus v) :
    size W ≤ size T * g := by
  have h := small_image hW hg.le
  rw [size_product] at h
  apply le_of_mul_le_mul_right _ (size_pos.mpr hx)
  linarith

lemma rate_success {S M T : Finset G} {F : G → ℝ} {w : ℝ} (d : G)
    (h : ∀ a ∈ S, w ≤ F a) :
    rate S T M d ≤ avg T (fun y => success F w M (y+d)) := by
  unfold rate row success
  rw [avg_swap]
  apply avg_mono
  intro y _
  apply avg_mono
  intro z _
  apply flag_mono
  intro a
  rw [show y+d-z = y-(z-d) by abel]
  exact h _ a

lemma rate_mass {X T M S : Finset G} (hT : T.Nonempty) (hM : M.Nonempty)
    {θ w : ℝ} {F : G → ℝ} (h : ∀ a ∈ S, w ≤ F a)
    (high : ∀ d ∈ X, θ ≤ rate S T M d) :
    size (X ×ˢ T) * size M * θ ≤
      pairSum (X ×ˢ T) M (fun i j => flag (w ≤ F (plus i - j))) := by
  have p : size X * θ ≤ ∑ x ∈ X, avg T (fun y => success F w M (y+x)) :=
    bound_sum (fun x hx => (high x hx).trans (rate_success x h))
  have p' := mul_le_mul_of_nonneg_left p (mul_nonneg (size_nonneg T) (size_nonneg M))
  rw [size_product]
  unfold pairSum
  rw [sum_product]
  convert p' using 1
  · ring
  · rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_comm (size T),mul_assoc,size_avg hT,mul_sum]
    apply sum_congr rfl
    intro y _
    exact (size_avg hM (fun z => flag (w ≤ F (y+x-z)))).symm

lemma retain {P : Finset I} {M : Finset G} (z : I → G)
    {θ w : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1)
    {F : G → ℝ} {W : Finset G}
    (high : size P * size M * (9/10*θ) ≤
      pairSum P M (fun i j => flag (w ≤ F (z i - j))))
    (light : size (P.filter (fun i => z i ∈ W)) ≤ size P * (θ/4)) :
    let V := P.filter (fun i => z i ∉ W)
    size P/2 ≤ size V ∧
    size V * size M * (θ/2) ≤ pairSum V M (fun i j => flag (w ≤ F (z i - j))) := by
  let U := P.filter (fun i => z i ∈ W)
  let V := P.filter (fun i => z i ∉ W)
  let f := fun i j => flag (w ≤ F (z i - j))
  have part (g : I → ℝ) : ∑ i ∈ U, g i + ∑ i ∈ V, g i = ∑ i ∈ P, g i := by
    unfold U V
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : z i ∈ W <;> simp [h]
  have p : size U + size V = size P := by simpa [size] using part (fun _ => 1)
  have b : pairSum U M f ≤ size U * size M := by
    simpa only [mul_one] using (pair_bound (X:=U) (Y:=M) (f:=f) (C:=1)
      (fun _ _ _ _ => flag_le _))
  have pp : pairSum U M f + pairSum V M f = pairSum P M f :=
    part (fun i => ∑ j ∈ M, f i j)
  change size U ≤ _ at light
  change _ ≤ pairSum P M f at high
  constructor
  · change size P / 2 ≤ size V
    linarith [mul_le_mul_of_nonneg_left ht (size_nonneg P), size_nonneg P]
  · change size V * size M * (θ/2) ≤ pairSum V M f
    have c : size V ≤ size P := size_mono (filter_subset _ _)
    linarith only [mul_le_mul_of_nonneg_right light (size_nonneg M),b,pp,high,
      mul_le_mul_of_nonneg_right c (mul_nonneg (size_nonneg M) hθ.le),
      mul_nonneg (mul_nonneg (size_nonneg P) (size_nonneg M)) hθ.le]

lemma success_moment {V : Finset I} {M : Finset G} (z : I → G)
    {F : G → ℝ} (hF : ∀ d, 0 ≤ F d) {θ w u : ℝ} (hw : 0 ≤ w)
    (high : size V * size M * θ ≤ pairSum V M (fun i j => flag (w ≤ F (z i - j))))
    {n : ℕ} (p : u^n ≤ θ * w^n) :
    size V * size M * u^n ≤ pairSum V M (fun i j => F (z i - j)^n) := by
  calc
    _ ≤ size V * size M * (θ * w^n) :=
      mul_le_mul_of_nonneg_left p (mul_nonneg (size_nonneg _) (size_nonneg _))
    _ ≤ pairSum V M (fun i j => flag (w ≤ F (z i - j))) * w^n := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right high (pow_nonneg hw n)
    _ ≤ _ := by
      unfold pairSum
      simp_rw [sum_mul]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases b : w ≤ F (z i-j)
      · rw [flag_one b,one_mul]
        exact pow_le_pow_left₀ hw b n
      · rw [flag_zero b,zero_mul]
        exact pow_nonneg (hF _) n

end ShiftRoth
