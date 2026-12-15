import AHPrecision
import AERegular
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [Fintype G] [AddCommGroup G] {Γ : Finset (CharG G)}
variable {r u e a : ℝ} {Z : Finset G}

lemma multiple {x : G} (h : x ∈ ball Γ r) (n : ℕ) : n • x ∈ ball Γ (n*r) := by
  induction n with
  | zero => simpa only [zero_smul,Nat.cast_zero,zero_mul] using ball_zero Γ (le_refl (0:ℝ))
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ]
    exact ball_add ih h (by linarith)

lemma increase_accuracy (reg : Reg Γ r) (approx : ApproxSpec Z (ball Γ r))
    (ha : 10^80 ≤ a) (rate : 1 ≤ 10^13*a^2*e) (pos : 0 < e) :
    ∃ v, Reg Γ v ∧ Paid r v (5*log a) ∧ Accurate Z (ball Γ v) e := by
  have pa : 0 < a := by linarith
  have rp := reg.pos
  have bs : 2 ≤ a := by linarith
  have bp : 0 < r/a^4 := by positivity
  have bs2 : 1 ≤ a^4 := one_le_pow₀ (by linarith)
  obtain ⟨v,h1,h2,vreg⟩ := regularize Γ bp
    ((div_le_iff₀ (by positivity)).mpr (by linarith only [bs2,reg.cap]))
  refine ⟨v,vreg,?_,accurate vreg.ne ?_⟩
  · rw [Paid,show (5:ℝ)=((5:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log pa]
    have h3 : r ≤ 2*v*a^4 := (div_le_iff₀ (by positivity)).mp (by linarith only [h1])
    linarith only [h3,mul_le_mul_of_nonneg_right bs (mul_pos vreg.pos (pow_pos pa 4)).le]
  intro χ spec x hx
  obtain ⟨m,_,l,w⟩ := ceil_cost (b:=1) (a:=a^4/2) (by norm_num) (by linarith only [pow_le_pow_left₀ (by norm_num) bs 4])
  rw [mul_one] at l w
  refine improve χ m ?_ ?_
  · intro i hi
    have m1 : (i:ℝ) ≤ a^4 := by linarith only [w, show (i:ℝ) ≤ m from Nat.cast_le.mpr hi]
    have m2 : (i:ℝ)*v ≤ r := by
      linarith only [mul_le_mul_of_nonneg_right m1 vreg.pos.le,
        (le_div_iff₀ (by positivity)).mp h2]
    exact approx χ (by linarith) _ (ball_mono _ m2 (multiple hx i))
  · have z : 10^13*a^2 ≤ (m:ℝ) := by
      linarith only [l,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha 2) (sq_nonneg a),sq_nonneg a]
    exact rate.trans (mul_le_mul_of_nonneg_right z pos.le)

#print axioms increase_accuracy
end ShiftRoth.Pair.Optimize.Levels

