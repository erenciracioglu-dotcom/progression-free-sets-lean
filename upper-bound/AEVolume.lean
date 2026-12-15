import AECount
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]

variable {Γ : Finset (CharG G)} {a L r t : ℝ}

lemma Scale.log_min (sc : Scale L a) : 1/2 ≤ log a := by
  apply Real.exp_le_exp.mp
  rw [Real.exp_log sc.pos]
  apply (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans
  linarith [sc.big]

lemma Scale.log_vol (sc : Scale L a) : L ≤ a^11*log a := by
  have v : 2*L ≤ a^11 := by
    have h := pow_le_pow_right₀ (show 1 ≤ a by linarith [sc.big]) (show 3 ≤ 11 by decide)
    have z := mul_le_mul_of_nonneg_left sc.big sc.lp.le
    rw [←sc.sq] at *
    linarith only [h,z,sq_nonneg a]
  have ha := sc.pos
  linarith only [v,mul_le_mul_of_nonneg_left sc.log_min (show 0 ≤ a^11 by positivity)]

omit [Fintype G] in
lemma Scale.rank (sc : Scale L a) (cap : t ≤ 100000*L)
    (rk : size Γ ≤ 10^66*a^7*t) : rankOK Γ a := by
  have ha := sc.pos
  have g := mul_le_mul_of_nonneg_left cap (show 0 ≤ a^7 by positivity)
  rw [←sc.sq] at g
  unfold rankOK
  linarith only [rk,g,show 0 ≤ a^9 by positivity]

lemma at_exit (sc : Scale L a) (rk : rankOK Γ a) (cap : t ≤ 100000*L)
    (reg : Reg Γ r) (price : Paid 1 r (2400*t*log a + 602*log a)) :
    Paid (size (univ : Finset G)) (size (ball Γ r)) (10^101*a^11*log a) := by
  have g : 100 ≤ L := sc.large
  have c : 11/r ≤ exp (10^9*L*log a) := by
    rw [div_le_iff₀ reg.pos]
    have h : 11 ≤ exp 10 := by linarith [add_one_le_exp 10]
    calc
      11 = 11*1 := by ring
      _ ≤ exp 10 * (exp (2400*t*log a + 602*log a)*r) :=
          mul_le_mul h price.le_exp (by norm_num) (exp_pos _).le
      _ = exp (10+(2400*t*log a + 602*log a))*r := by rw [exp_add (10:ℝ),mul_assoc (exp 10)]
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
      (size Γ*(2*(10^9*L*log a))) := by
    apply (ball_volume Γ reg.pos reg.cap).trans
    apply mul_le_mul_of_nonneg_right _ (size_nonneg _)
    simpa only [size,Nat.cast_ofNat] using w
  apply k.relax (size_nonneg _)
  have q := mul_le_mul_of_nonneg_right (show size Γ ≤ 10^90*a^9 from rk)
    (mul_nonneg sc.lp.le sc.log_nn)
  rw [←sc.sq] at q ⊢
  have v := sc.log_vol
  linarith only [q,v,sc.large]

#print axioms at_exit
end ShiftRoth
