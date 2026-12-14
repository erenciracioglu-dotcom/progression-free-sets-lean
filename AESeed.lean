import AELift
import AERestart
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical

lemma high_sift_power {m : ℕ} (h : 10000 ≤ (m:ℝ)) :
    40000000000 * ((24:ℝ)/25)^m ≤ 1 := by
  have a : (24:ℝ)/25 ≤ exp (-(1/25)) := by linarith [add_one_le_exp (-(1/25))]
  have v : ((24:ℝ)/25)^m ≤ exp (-100) := by
    apply le_trans (pow_le_pow_left₀ (by norm_num) a m)
    rw [←exp_nat_mul,exp_le_exp]
    linarith
  rw [exp_neg] at v
  apply le_trans (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 40000000000))
  rw [←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [big_exp]

lemma seed_cost {x y β L : ℝ} {n : ℕ} (hx : 0 ≤ x) (hL : 100 ≤ L)
    (p : exp (-L) ≤ β) (num : (n:ℝ) ≤ 2000*L)
    (h : x * (β*(109/100))^n / 4 ≤ y) : Paid x y (10^14*L^2) := by
  have b := p.trans (le_mul_of_one_le_right (lt_of_lt_of_le (exp_pos _) p).le
    (show (1:ℝ) ≤ 109/100 by norm_num))
  have e : 4*exp (-(10^14*L^2)) ≤ (β*(109/100))^n := by
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le b n)
    apply le_trans (mul_le_mul_of_nonneg_right
      (show 4 ≤ exp 4 by linarith [add_one_le_exp 4]) (exp_pos _).le)
    rw [←exp_add,←exp_nat_mul,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right num (show 0 ≤ L by linarith)]
  rw [Paid.neg_bound]
  apply le_trans _ h
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left e hx)

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem few_to_ready {A B C V : Finset G} (ha : A.Nonempty) (hB : B.Nonempty)
    (hc : C.Nonempty) (hv : V.Nonempty)
    {b L a : ℝ} (sc : Scale L a) (hb : 0 < b) (pr : 999/1000 ≤ b/size B)
    (hβ : exp (-L) ≤ size A/b)
    {D Q : ℕ → Finset G} (bands : ∀ i, Band (D i) (D (i+1)) (Q i) L)
    (inc : ∀ d ∈ C, ∀ y ∈ A, d-y ∈ B)
    (pad : ∀ x ∈ D 0, ∀ y ∈ D 0, ∀ t ∈ A, (x-y)+t ∈ B)
    (guard : ∀ x ∈ D 0, ∀ y ∈ D 0, ∀ z ∈ C, z-(x-y) ∈ V)
    (cost : Paid (size V) (size C) (2*L))
    (few : b*avg C (sumK (mass A)) ≤ 1/2) :
    Ready (corr A b) Q L a := by
  have hl := sc.large
  obtain ⟨m,hm,ml,mu⟩ := ceil_cost (a:=100*L) (b:=1) (by norm_num) (by linarith)
  rw [mul_one] at ml mu
  have num : 20*L ≤ ((2*m:ℕ):ℝ) := by push_cast; linarith
  have huge : 10000 ≤ ((4*(2*m)+1:ℕ):ℝ) := by push_cast; linarith
  have upper : ((4*(2*m)+1:ℕ):ℝ) ≤ 2000*L := by push_cast; linarith
  have ev : Even (2*m) := ⟨m,by omega⟩
  have high := deficit_lift ha hB hc hv hb.le pr inc pad guard cost few
    (show 0 < 2*m by omega) num ev
  obtain ⟨P,sub,card,energy_p⟩ := sift_self (bands 0).dn ha hb
    (u:=109/100) (by norm_num) (show (0:ℝ) ≤ 24/25 by norm_num) (high_sift_power huge) high
  have price := seed_cost (size_nonneg _) hl hβ upper card
  have pne := size_pos.mp (price.pos (size_pos.mpr (bands 0).dn))
  exact full_sample sc ha hb hβ bands pne sub price (by linarith only [energy_p])

#print axioms few_to_ready
end ShiftRoth
