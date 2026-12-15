import AEBase
noncomputable section
namespace ShiftRoth
open Real

/-- The quantity on the right can be smaller by a factor of at most exp(c). -/
def Paid (x y c : ℝ) := x ≤ exp c * y

namespace Paid
variable {x y z b c d : ℝ}

lemma refl (x : ℝ) : Paid x x 0 := by simp [Paid]
lemma of_le (h : x ≤ y) : Paid x y 0 := by simpa [Paid] using h
lemma trans (h : Paid x y c) (v : Paid y z d) : Paid x z (c+d) := by
  unfold Paid at *
  rw [exp_add,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left v (exp_pos _).le)

lemma relax (h : Paid x y c) (hy : 0 ≤ y) (v : c ≤ d) : Paid x y d :=
  le_trans h (mul_le_mul_of_nonneg_right (exp_le_exp.mpr v) hy)

lemma left (h : Paid x y c) (v : z ≤ x) : Paid z y c := le_trans v h
lemma right (h : Paid x y c) (v : y ≤ z) : Paid x z c :=
  le_trans h (mul_le_mul_of_nonneg_left v (exp_pos _).le)

lemma pos (h : Paid x y c) (hx : 0 < x) : 0 < y :=
  pos_of_mul_pos_right (lt_of_lt_of_le hx h) (exp_pos _).le

lemma le_exp (h : Paid x y c) : x ≤ exp c * y := h
lemma neg_bound : Paid x y c ↔ exp (-c)*x ≤ y := by
  rw [Paid,exp_neg,inv_mul_le_iff₀ (exp_pos _)]

lemma inv_bound : Paid x y (-c) ↔ exp c * x ≤ y := by
  rw [neg_bound,neg_neg]

lemma scale (h : Paid x y c) (hb : 0 ≤ b) : Paid (b*x) (b*y) c := by
  unfold Paid at *
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h hb

lemma scale' (h : Paid x y c) (hb : 0 ≤ b) : Paid (x*b) (y*b) c := by
  unfold Paid at *
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right h hb

lemma pow (h : Paid x y c) (hx : 0 ≤ x) (m : ℕ) : Paid (x^m) (y^m) (m*c) := by
  unfold Paid
  rw [exp_nat_mul,←mul_pow]
  exact pow_le_pow_left₀ hx h _

lemma exp_mul (x c : ℝ) : Paid x (exp (-c)*x) c := neg_bound.mpr le_rfl

lemma by_factor (hy : 0 ≤ y) (h : x ≤ b*y) (p : b ≤ c+1) : Paid x y c :=
  h.trans (mul_le_mul_of_nonneg_right (p.trans (add_one_le_exp c)) hy)

lemma divide (hx : 0 ≤ x) (hb : 0 < b) : Paid x (x/b) b := by
  exact by_factor (div_nonneg hx hb.le) (by rw [mul_div_cancel₀ _ hb.ne']) (by linarith)

lemma sample {q v : ℝ} {m : ℕ} (qp : 0 < q) (yp : 0 ≤ y)
    (p : Paid v q c) (v0 : 0 ≤ v)
    (h : x * (q^m/2) ≤ v^m * y) :
    Paid x y (2 + m*c) := by
  have h1 : x * (q^m/2) ≤ exp (m*c)*q^m * y :=
    h.trans (mul_le_mul_of_nonneg_right (p.pow v0 m) yp)
  unfold Paid
  rw [exp_add]
  apply le_of_mul_le_mul_right _ (show 0 < q^m/2 by positivity)
  apply h1.trans
  have a : 2 ≤ exp 2 := by linarith [add_one_le_exp 2]
  linarith only [mul_le_mul_of_nonneg_right a
    (show 0 ≤ exp (m*c)*q^m*y by positivity)]

lemma sample2 {q v w : ℝ} {m : ℕ} (qp : 0 < q) (yp : 0 ≤ y)
    (v0 : 0 ≤ v) (w0 : 0 ≤ w) (p : Paid v q c) (r : Paid w q d)
    (h : x * ((q^m/2)^2) ≤ (v^m * w^m) * y) :
    Paid x y (4 + m*(c+d)) := by
  have h1 : x * ((q^m/2)^2) ≤ (exp (m*c)*q^m * (exp (m*d)*q^m)) * y :=
    h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (p.pow v0 m) (r.pow w0 m) (pow_nonneg w0 m) (by positivity)) yp)
  unfold Paid
  rw [exp_add,mul_add (m:ℝ),exp_add]
  apply le_of_mul_le_mul_right _ (show 0 < (q^m/2)^2 by positivity)
  apply h1.trans
  have a : 4 ≤ exp 4 := by linarith [add_one_le_exp 4]
  linarith only [mul_le_mul_of_nonneg_right a
    (show 0 ≤ exp (m*c)*exp (m*d)*(q^m)^2*y by positivity)]

end Paid

lemma ceil_cost {a b : ℝ} (hb : 0 < b) (h : b ≤ a) :
    ∃ m : ℕ, 0 < m ∧ a ≤ m*b ∧ m*b ≤ 2*a := by
  have ha := hb.trans_le h
  have p : 0 < a/b := div_pos ha hb
  refine ⟨⌈a/b⌉₊,Nat.ceil_pos.mpr p,(div_le_iff₀ hb).mp (Nat.le_ceil _),?_⟩
  have v := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one p.le) hb
  rw [add_mul,div_mul_cancel₀ _ hb.ne'] at v
  linarith

lemma big_exp : (1000000000000000:ℝ) ≤ exp 100 := by
  have p : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) p 100
  rw [←exp_nat_mul] at h
  norm_num at h
  linarith
end ShiftRoth
