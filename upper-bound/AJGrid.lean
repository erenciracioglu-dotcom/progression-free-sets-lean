import AJCount
noncomputable section
namespace RankinAP
open Finset
open scoped Classical
variable {d k n B t w j : ℕ}

lemma largeN (t : ℕ) : t < 2^t := by
  induction t with
  | zero => norm_num
  | succ t ih => rw [pow_succ]; omega

lemma capacity (pt : 0 < t) (w j : ℕ) :
    8*t * (2^(t^(j+1)-w))^2 ≤ 2^(8*t^(j+1)) := by
  have a : t ≤ t^(j+1) := le_self_pow₀ pt (by omega)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (largeN t).le)).trans
  rw [show (8:ℕ)=2^3 by norm_num,←pow_add,←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  norm_num
  omega

def grid (t j : ℕ) := 2^(8*t^(j+1))
def cost (w t j : ℕ) := 2^((8+j*(8*w+1))*t)

lemma step_cost (w t j : ℕ) (p : 0 < t) :
    (2^w)^(8*t) * (2*cost w t j) ≤ cost w t (j+1) := by
  unfold cost
  rw [←pow_mul,←pow_succ',←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  linarith

theorem grid_fit (length : 2^j*d < k) (width : 2^j*d+1 ≤ w) (big : w ≤ t) :
    Fits d k (grid t j) (cost w t j) := by
  have pt : 0 < t := by omega
  induction j generalizing d with
  | zero =>
    have eq : cost w t 0 = grid t 0 := by simp [cost,grid]
    rw [eq]
    exact small _ _ _ (by unfold grid; positivity)
  | succ j ih =>
    rw [pow_succ,mul_assoc] at length width
    have prior := ih length width
    have scale : 1 ≤ 2^j := one_le_pow₀ (by decide)
    have smallD := Nat.le_mul_of_pos_left (2*d) scale
    have len : 2*d < k := lt_of_le_of_lt smallD length
    have p : w ≤ t^(j+1) := big.trans (le_self_pow₀ pt (by omega))
    let m := 2^(t^(j+1)-w)
    let B := 2^(t^(j+1))
    let N := 8*t
    have eq : B = 2^w*m := by
      unfold B m
      rw [←pow_add,Nat.add_sub_of_le p]
    have cb : 2^(d+1)*m ≤ B := by
      rw [eq]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨Y,sub,safe,count⟩ := lifted prior (by unfold grid; positivity) len
      (capacity pt w j) cb
    have en : grid t (j+1) = B^N := by
      unfold grid B N
      rw [←pow_mul,pow_succ t (j+1)]
      ring_nf
    rw [en]
    refine ⟨Y,sub,safe,?_⟩
    rw [eq,mul_pow]
    apply le_trans (Nat.mul_le_mul_left _ count)
    rw [show (2^w)^N*(Y.card*(2*cost w t j)) = Y.card*((2^w)^N*(2*cost w t j)) by ring]
    exact Nat.mul_le_mul_left _ (step_cost _ _ _ pt)

#print axioms grid_fit
end RankinAP
