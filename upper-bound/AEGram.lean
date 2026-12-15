import AESiftCore
noncomputable section
namespace ShiftRoth
open Finset
open scoped Classical

variable {I G : Type*} [Fintype G]
def innerM (f g : I → G → ℝ) (i j : I) := ∑ z, f i z * g j z
def feature (X : Finset I) (f : I → G → ℝ) (p : ℕ) (t : Fin p → G) :=
  ∑ i ∈ X, ∏ a, f i (t a)

lemma tensor_pair (X : Finset I) (f g : I → G → ℝ) (p : ℕ) :
    pairSum X X (fun i j => (innerM f g i j)^p) =
      ∑ t ∈ seqs (univ : Finset G) p, feature X f p t * feature X g p t := by
  unfold pairSum feature innerM
  simp_rw [←seq_sum univ p,prod_mul_distrib]
  rw [sum_comm (s:=X) (t:=X)]
  calc
    _ = ∑ j ∈ X, ∑ t ∈ seqs (univ : Finset G) p,
        ∑ i ∈ X, (∏ a, f i (t a))*(∏ a, g j (t a)) := by
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      simp_rw [←sum_mul,←mul_sum]

lemma tensor_pos (X : Finset I) (f : I → G → ℝ) (p : ℕ) :
    0 ≤ pairSum X X (fun i j => (innerM f f i j)^p) := by
  rw [tensor_pair]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

lemma tensor_cmp (X : Finset I) (f g : I → G → ℝ) (p : ℕ) :
    2 * pairSum X X (fun i j => (innerM f g i j)^p) ≤
      pairSum X X (fun i j => (innerM f f i j)^p) +
      pairSum X X (fun i j => (innerM g g i j)^p) := by
  rw [tensor_pair,tensor_pair,tensor_pair,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun u _ => by nlinarith [sq_nonneg (feature X f p u - feature X g p u)]

variable [AddCommGroup G]
def diffK (f : G → ℝ) (x : G) := ∑ y, f (x+y)*f y
def sumK (f : G → ℝ) (x : G) := ∑ y, f (x-y)*f y

lemma comp_sub_left (x : G) (f : G → ℝ) : ∑ y, f (x-y) = ∑ y, f y := by
  let e : Equiv.Perm G := ⟨(x-·),(x-·),fun _ => sub_sub_cancel _ _,fun _ => sub_sub_cancel _ _⟩
  exact Equiv.sum_comp e f

lemma diff_inner (f : G → ℝ) (x y : G) :
    innerM (fun i z => f (i+z)) (fun i z => f (i+z)) x y = diffK f (x-y) := by
  unfold innerM diffK
  rw [←Equiv.sum_comp (Equiv.addLeft y) (fun a => f (x-y+a) * f a)]
  apply sum_congr rfl
  intro a _
  change f (x+a)*f (y+a) = f (x-y+(y+a))*f (y+a)
  rw [show x-y+(y+a)=x+a by abel]

lemma diff_even (f : G → ℝ) (x y : G) : diffK f (x-y) = diffK f (y-x) := by
  rw [←diff_inner,←diff_inner]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma diff_pos (X : Finset G) (f : G → ℝ) (p : ℕ) :
    0 ≤ pairSum X X (fun x y => (diffK f (x-y))^p) := by
  have a := tensor_pos X (fun i z => f (i+z)) p
  simp_rw [diff_inner] at a
  exact a

lemma diff_cmp (X : Finset G) (f : G → ℝ) (p : ℕ) (a : G) :
    pairSum X X (fun x y => (sumK f (a+(x-y)))^p) ≤
      pairSum X X (fun x y => (diffK f (x-y))^p) := by
  let U := fun i z => f (i+(a-z))
  let V := fun i z => f (-i+z)
  have u : ∀ i j, innerM U U i j = diffK f (i-j) := by
    intro i j
    rw [←diff_inner]
    exact comp_sub_left a (fun t => f (i+t) * f (j+t))
  have v : ∀ i j, innerM V V i j = diffK f (i-j) := by
    intro i j
    change innerM (fun i z => f (i+z)) (fun i z => f (i+z)) (-i) (-j) = _
    rw [diff_inner,show -i - -j = j-i by abel,diff_even]
  have w : ∀ i j, innerM U V i j = sumK f (a+(i-j)) := by
    intro i j
    unfold sumK
    rw [←Equiv.sum_comp (Equiv.addLeft (-j)) (fun x => f (a+(i-j)-x)*f x)]
    apply sum_congr rfl
    intro z _
    change f (i+(a-z))*f (-j+z) = f (a+(i-j)-(-j+z))*f (-j+z)
    rw [show a+(i-j)-(-j+z)=i+(a-z) by abel]
  have t := tensor_cmp X U V p
  simp_rw [u,v,w] at t
  linarith

omit [Fintype G] [AddCommGroup G] in
lemma pair_mul (X : Finset G) (c : ℝ) (F : G → G → ℝ) :
    pairSum X X (fun x y => c * F x y) = c * pairSum X X F := by
  unfold pairSum
  simp_rw [←mul_sum]

lemma scaled_pos (X : Finset G) (f : G → ℝ) (p : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ pairSum X X (fun x y => (b * diffK f (x-y))^p) := by
  simp_rw [mul_pow,pair_mul]
  exact mul_nonneg (pow_nonneg hb _) (diff_pos X f p)

lemma scaled_cmp (X : Finset G) (f : G → ℝ) (p : ℕ) (a : G) {b : ℝ} (hb : 0 ≤ b) :
    pairSum X X (fun x y => (b * sumK f (a+(x-y)))^p) ≤
      pairSum X X (fun x y => (b * diffK f (x-y))^p) := by
  simp_rw [mul_pow,pair_mul]
  exact mul_le_mul_of_nonneg_left (diff_cmp X f p a) (pow_nonneg hb _)

#print axioms scaled_cmp
end ShiftRoth
