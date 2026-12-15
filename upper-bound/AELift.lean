import AEWindows
import AEAmplify
import AEPads
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical
variable {G : Type*}

lemma abs_power {C : Finset G} (hc : C.Nonempty) {x : ℝ} (hx : 0 ≤ x)
    (f : G → ℝ) (ha : x ≤ avg C (fun y => |f y|)) {n : ℕ} (hn : 0 < n) (ev : Even n) :
    size C * x^n ≤ ∑ y ∈ C, (f y)^n := by
  cases n with
  | zero => omega
  | succ n =>
    let c := ((n:ℝ)+1)*x^n
    have p : 0 ≤ c := by dsimp [c]; positivity
    have a := mul_le_mul_of_nonneg_left ha (size_nonneg C)
    rw [size_avg hc] at a
    calc
      _ ≤ ∑ y ∈ C, (x^(n+1)+c*(|f y|-x)) := by
        rw [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_size_mul,sum_size_mul]
        apply le_add_of_nonneg_right
        exact mul_nonneg p (sub_nonneg.mpr a)
      _ ≤ _ := by
        apply sum_le_sum
        intro y _
        have g := tangent hx (abs_nonneg (f y)) n
        rw [ev.pow_abs] at g
        exact g

variable [AddCommGroup G]

lemma move_sum {C V : Finset G} (d : G) (h : ∀ y ∈ C, y-d ∈ V)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ y ∈ C, f y ≤ ∑ a ∈ V, f (a+d) := by
  let t := fun y => y-d
  have inj : Function.Injective t := by
    intro x y v
    simpa [t] using v
  have sub : C.image t ⊆ V := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h _ hi
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun a => f (a+d)) sub
    (fun x _ _ => hf _))
  rw [sum_image inj.injOn]
  simp [t]

lemma moment_price {C V L : ℝ} (hc : 0 ≤ C) (cost : Paid V C (2*L))
    {n : ℕ} (hn : 20*L ≤ (n:ℝ)) :
    V * (2/5)^n ≤ C * (9/20)^n := by
  have b : exp (1/10)*(2/5) ≤ 9/20 := by
    have t := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
    norm_num at t ⊢
    linarith
  have v : V ≤ C * exp ((n:ℝ)*(1/10)) := by
    rw [mul_comm]
    exact (cost.relax hc (by linarith : 2*L ≤ (n:ℝ)*(1/10))).le_exp
  apply le_trans (mul_le_mul_of_nonneg_right v (show (0:ℝ) ≤ (2/5)^n by positivity))
  rw [exp_nat_mul,mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b n) hc

variable [Fintype G]

theorem sum_to_diff {C V X : Finset G} (hc : C.Nonempty) (hv : V.Nonempty)
    (guard : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ C, z-(x-y) ∈ V)
    (f : G → ℝ) {b L : ℝ} (hb : 0 ≤ b)
    (cost : Paid (size V) (size C) (2*L))
    (low : 9/20 ≤ avg C (fun y => |b*sumK f y|))
    {n : ℕ} (hn : 0 < n) (num : 20*L ≤ (n:ℝ)) (ev : Even n) :
    size X * size X * (2/5)^n ≤ pairSum X X (fun x y => (b*diffK f (x-y))^n) := by
  have a := (moment_price (size_nonneg C) cost num).trans
    (abs_power hc (by norm_num : (0:ℝ) ≤ 9/20) (fun y => b*sumK f y) low hn ev)
  apply le_of_mul_le_mul_left _ (size_pos.mpr hv)
  calc
    _ = pairSum X X (fun _ _ => size V * (2/5)^n) := by
      simp only [pairSum,sum_size_mul]
      ring
    _ ≤ pairSum X X (fun x y => ∑ z ∈ V, (b*sumK f (z+(x-y)))^n) := by
      apply pair_mono
      intro x hx y hy
      apply a.trans
      exact move_sum _ (guard _ hx _ hy) (fun t => (b*sumK f t)^n) (fun _ => ev.pow_nonneg _)
    _ = ∑ z ∈ V, pairSum X X (fun x y => (b*sumK f (z+(x-y)))^n) := by
      unfold pairSum
      rw [sum_comm (s:=V)]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ _ := sum_bound fun z _ => scaled_cmp X f n z hb

lemma avg_deficit {A B C : Finset G} (ha : A.Nonempty) (hB : B.Nonempty) (hc : C.Nonempty)
    {b : ℝ} (hb : 0 ≤ b) (pr : 999/1000 ≤ b/size B)
    (inc : ∀ d ∈ C, ∀ y ∈ A, d-y ∈ B)
    (few : b*avg C (sumK (mass A)) ≤ 1/2) :
    9/20 ≤ avg C (fun y => |b*sumK (balance A B) y|) := by
  have a : avg C (fun y => 999/1000-b*sumK (mass A) y) ≤
      avg C (fun y => |b*sumK (balance A B) y|) := by
    apply avg_mono
    intro y hy
    exact le_trans (by linarith only [balance_sum ha hB hb pr y (inc y hy)])
      (neg_le_abs _)
  rw [avg_sub C (fun _ => 999/1000),avg_const hc,mul_avg] at a
  linarith

theorem deficit_lift {A B C V X : Finset G} (ha : A.Nonempty) (hB : B.Nonempty)
    (hc : C.Nonempty) (hv : V.Nonempty)
    {b L : ℝ} (hb : 0 ≤ b) (pr : 999/1000 ≤ b/size B)
    (inc : ∀ d ∈ C, ∀ y ∈ A, d-y ∈ B)
    (pad : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ A, (x-y)+t ∈ B)
    (guard : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ C, z-(x-y) ∈ V)
    (cost : Paid (size V) (size C) (2*L))
    (few : b*avg C (sumK (mass A)) ≤ 1/2)
    {n : ℕ} (hn : 0 < n) (num : 20*L ≤ (n:ℝ)) (ev : Even n) :
    size X * size X * (109/100)^(4*n+1) ≤
      pairSum X X (fun x y => corr A b (x-y)^(4*n+1)) := by
  have ll := avg_deficit ha hB hc hb pr inc few
  have large := sum_to_diff hc hv guard _ hb cost ll hn num ev
  apply boost hn (fun j => scaled_pos X (balance A B) j hb) large
  intro x hx y hy
  refine balance_diff ha hB hb pr _ (pad x hx y hy) ?_
  rw [neg_sub]
  exact pad y hy x hx

#print axioms deficit_lift
end ShiftRoth
