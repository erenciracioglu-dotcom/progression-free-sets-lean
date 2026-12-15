import AEGram
noncomputable section
namespace ShiftRoth
open Finset
variable {G : Type*}

def Moment (X : Finset G) (F : G → G → ℝ) (n m : ℕ) :=
  pairSum X X (fun x y => F x y ^ n * (999/1000 + F x y)^m)

variable {X : Finset G} {F : G → G → ℝ}

lemma moment_rec (X : Finset G) (F : G → G → ℝ) (n m : ℕ) :
    Moment X F n (m+1) =
    999/1000 * Moment X F n m + Moment X F (n+1) m := by
  unfold Moment pairSum
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

lemma moment_nn (h : ∀ n : ℕ, 0 ≤ pairSum X X (fun x y => F x y ^ n))
    (n m : ℕ) : 0 ≤ Moment X F n m := by
  induction m generalizing n with
  | zero => simpa only [Moment,pow_zero,mul_one] using h n
  | succ m ih =>
    rw [moment_rec]
    exact add_nonneg (mul_nonneg (by norm_num) (ih _)) (ih _)

lemma moment_four (h : ∀ n : ℕ, 0 ≤ pairSum X X (fun x y => F x y ^ n))
    (n m : ℕ) :
    39/10 * Moment X F (n+1) m ≤ Moment X F n (m+4) := by
  have e : Moment X F n (m+4) = 999/1000 * Moment X F n (m+3) + Moment X F (n+1) (m+3) :=
    moment_rec X F n (m+3)
  have lower (k j : ℕ) : 999/1000 * Moment X F k j ≤ Moment X F k (j+1) := by
    rw [moment_rec]
    exact le_add_of_nonneg_right (moment_nn h _ _)
  linarith only [e, moment_rec X F n (m+2), moment_rec X F n (m+1),
    moment_rec X F n m, lower (n+1) m, lower (n+1) (m+1), lower (n+1) (m+2),
    moment_nn h n m, moment_nn h (n+1) m]

lemma moment_boost (h : ∀ n : ℕ, 0 ≤ pairSum X X (fun x y => F x y ^ n))
    (n p : ℕ) :
    (39/10)^p * (999/1000) * pairSum X X (fun x y => F x y ^ (n+p)) ≤
        Moment X F n (4*p+1) := by
  induction p generalizing n with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,pow_zero,one_mul]
    rw [moment_rec X F n 0]
    apply le_trans _ (le_add_of_nonneg_right (moment_nn h _ _))
    simp only [Moment,pow_zero,mul_one,le_refl]
  | succ p ih =>
    rw [show 4*(p+1)+1 = (4*p+1)+4 by omega,show n+(p+1)=(n+1)+p by omega]
    apply le_trans _ (moment_four h n (4*p+1))
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (n+1)) (by norm_num : (0:ℝ) ≤ 39/10))
    exact le_of_eq (by ring)

lemma power_compare {p : ℕ} (hp : 0 < p) :
    ((109:ℝ)/100)^(4*p+1) ≤ (39/10)^p * (999/1000) * (2/5)^p := by
  cases p with
  | zero => omega
  | succ p =>
    rw [show 4*(p+1)+1=4*p+5 by omega,pow_add,pow_mul]
    calc
      (((109:ℝ)/100)^4)^p * (109/100)^5 ≤
          ((39/10)*(2/5))^p * (39/10*(999/1000)*(2/5)) := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (109/100)^4) (by norm_num) p
        · norm_num
        · positivity
        · positivity
      _ = (39/10)^(p+1) * (999/1000) * (2/5)^(p+1) := by rw [mul_pow]; ring

lemma boost {p : ℕ} (hp : 0 < p)
    (h : ∀ n : ℕ, 0 ≤ pairSum X X (fun x y => F x y ^ n))
    (high : size X * size X * (2/5)^p ≤ pairSum X X (fun x y => F x y ^ p))
    {W : G → G → ℝ} (hw : ∀ x ∈ X, ∀ y ∈ X, 999/1000 + F x y ≤ W x y) :
    size X * size X * (109/100)^(4*p+1) ≤ pairSum X X (fun x y => W x y ^ (4*p+1)) := by
  have od : Odd (4*p+1) := ⟨2*p,by omega⟩
  calc
    _ ≤ size X * size X * ((39/10)^p * (999/1000) * (2/5)^p) :=
      mul_le_mul_of_nonneg_left (power_compare hp) (mul_self_nonneg _)
    _ ≤ (39/10)^p * (999/1000) * pairSum X X (fun x y => F x y ^ p) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left high (show (0:ℝ) ≤ (39/10)^p * (999/1000) by positivity))
      exact le_of_eq (by ring)
    _ ≤ Moment X F 0 (4*p+1) := by simpa only [Nat.zero_add] using moment_boost h 0 p
    _ ≤ _ := by
      apply pair_mono
      intro x hx y hy
      rw [pow_zero,one_mul]
      exact od.pow_le_pow.mpr (hw x hx y hy)

#print axioms boost
end ShiftRoth
