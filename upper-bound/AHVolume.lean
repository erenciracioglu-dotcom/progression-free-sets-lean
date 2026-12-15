import AHControl
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
 ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {Γ : Finset (CharG G)} {a L r t : ℝ}

lemma log_vol (sc : Scale L a) : L ≤ L^4*(log a)^3 := by
  have e : 8 ≤ L^3 := le_trans (by norm_num : (8:ℝ) ≤ 2^3)
    (pow_le_pow_left₀ (by norm_num) (by linarith [sc.large]) 3)
  have f := pow_le_pow_left₀ (by norm_num) sc.log_min 3
  have k := mul_le_mul e f (by norm_num) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left k sc.lp.le]

omit [Fintype G] in
lemma rank_cap (sc : Scale L a) (cap : t ≤ 100000*L)
    (rk : size Γ ≤ increment L a*t) : size Γ ≤ 10^167*L^3*(log a)^2 := by
  have lp := sc.lp
  have qp := sc.log_nn
  unfold increment at rk
  linarith only [rk,mul_le_mul_of_nonneg_left cap
    (show 0 ≤ L^2*(log a)^2 by positivity)]

omit [Fintype G] in
lemma rank_ok (sc : Scale L a) (cap : t ≤ 100000*L)
    (rk : size Γ ≤ increment L a*t) : rankOK Γ (a^12) := by
  unfold rankOK
  linarith only [rank_cap sc cap rk,room sc,show 0 ≤ (a^12)^9 by positivity]

lemma at_exit (sc : Scale L a) (rk : size Γ ≤ 10^167*L^3*(log a)^2) (cap : t ≤ 100000*L)
    (reg : Reg Γ r) (price : Paid 1 r (30000*t*log a + 8000*log a)) :
    Paid (size (univ : Finset G)) (size (ball Γ r)) (10^180*L^4*(log a)^3) := by
  have g : 100 ≤ L := sc.large
  have c : 11/r ≤ exp (10^11*L*log a) := by
    rw [div_le_iff₀ reg.pos]
    have h : 11 ≤ exp 10 := by linarith [add_one_le_exp 10]
    calc
      11 = 11*1 := by ring
      _ ≤ exp 10 * (exp (30000*t*log a + 8000*log a)*r) :=
          mul_le_mul h price.le_exp (by norm_num) (exp_pos _).le
      _ = exp (10+(30000*t*log a + 8000*log a))*r := by rw [exp_add (10:ℝ),mul_assoc (exp 10)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ reg.pos.le
        rw [exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_right cap sc.log_nn,
          mul_le_mul_of_nonneg_right g sc.log_nn,sc.log_min]
  have pr := reg.pos
  have w := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀
    (by positivity : 0 ≤ 11/r) c 2) Γ.card
  rw [←exp_nat_mul,←exp_nat_mul] at w
  have k : Paid (size (univ : Finset G)) (size (ball Γ r))
      (size Γ*(2*(10^11*L*log a))) := by
    apply (ball_volume Γ reg.pos reg.cap).trans
    apply mul_le_mul_of_nonneg_right _ (size_nonneg _)
    simpa only [size,Nat.cast_ofNat] using w
  apply k.relax (size_nonneg _)
  have q := mul_le_mul_of_nonneg_right (show size Γ ≤ 10^167*L^3*(log a)^2 from rk)
    (mul_nonneg sc.lp.le sc.log_nn)
  linarith only [q,log_vol sc,sc.large]

#print axioms at_exit
end ShiftRoth.Pair.Optimize
