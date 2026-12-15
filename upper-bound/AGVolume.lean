import AGControl
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical
 ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {Γ : Finset (CharG G)} {a L r t : ℝ}

lemma log_vol (sc : Scale L a) : L ≤ L^5*(log a)^4 := by
  have e : 16 ≤ L^4 := le_trans (by norm_num : (16:ℝ) ≤ 2^4)
    (pow_le_pow_left₀ (by norm_num) (by linarith [sc.large]) 4)
  have f := pow_le_pow_left₀ (by norm_num) sc.log_min 4
  have k := mul_le_mul e f (by norm_num) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left k sc.lp.le]

omit [Fintype G] in
lemma rank_cap (sc : Scale L a) (cap : t ≤ 100000*L)
    (rk : size Γ ≤ increment L a*t) : size Γ ≤ 10^118*L^4*(rateScale a)^3 := by
  have lp := sc.lp
  have qp := rate_pos sc
  unfold increment at rk
  linarith only [rk,mul_le_mul_of_nonneg_left cap
    (show 0 ≤ L^3*(rateScale a)^3 by positivity)]

omit [Fintype G] in
lemma rank_ok (sc : Scale L a) (cap : t ≤ 100000*L)
    (rk : size Γ ≤ increment L a*t) : rankOK Γ (a^12) := by
  unfold rankOK
  linarith only [rank_cap sc cap rk,room sc,show 0 ≤ (a^12)^9 by positivity]

lemma at_exit (sc : Scale L a) (rk : size Γ ≤ 10^118*L^4*(rateScale a)^3) (cap : t ≤ 100000*L)
    (reg : Reg Γ r) (price : Paid 1 r (30000*t*log a + 8000*log a)) :
    Paid (size (univ : Finset G)) (size (ball Γ r)) (10^142*L^5*(log a)^4) := by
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
  have q := mul_le_mul_of_nonneg_right (show size Γ ≤ 10^118*L^4*(rateScale a)^3 from rk)
    (mul_nonneg sc.lp.le sc.log_nn)
  have u := pow_le_pow_left₀ (rate_pos sc).le (rate_high sc) 3
  have lp := sc.lp
  have z := mul_le_mul_of_nonneg_left u (mul_nonneg (pow_nonneg lp.le 5) sc.log_nn)
  linarith only [q,z,log_vol sc,sc.large]

#print axioms at_exit
end ShiftRoth.Pair.Moving
