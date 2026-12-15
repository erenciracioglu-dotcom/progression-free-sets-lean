import SScale
noncomputable section
namespace DropThree
open Real

lemma scale_choice : ∃ c : ℝ, 0 < c ∧ loss*c+2/c = 2*√(2*loss) := by
  have h := loss_pos
  have h1 : (0:ℝ) < √(2*loss) := by positivity
  refine ⟨√(2*loss)/loss,by positivity,?_⟩
  field_simp
  nlinarith [sq_sqrt (show (0:ℝ) ≤ loss*2 by positivity),sq_sqrt (show (0:ℝ) ≤ 2*loss by positivity)]

def weight (δ : ℝ) := 2/δ+1
lemma pay_linear (δ t : ℝ) (hδ : 0 < δ) (ht : 0 ≤ t) :
    t+1 ≤ weight δ * exp (δ*t/2) := by
  have h : 1 ≤ exp (δ*t/2) := one_le_exp (by positivity)
  have b : t ≤ 2/δ * exp (δ*t/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    linarith [add_one_le_exp (δ*t/2)]
  unfold weight
  linarith

def fee (δ c d r : ℝ) :=
  2*exp (better*d)*weight δ*(1+8*(c*weight δ+d)*(2400000000000*2)^2*r)

lemma fee_positive {δ c d r : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    0 < fee δ c d r := by unfold fee weight; positivity

lemma square_cost {δ c t d k s r : ℝ} (hδ : 0 < δ) (hc : 0 < c) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hk : 0 ≤ k) (hs : 0 ≤ s)
    (ks : k ≤ c*t+d) (ss : s ≤ 2*exp (t/c)) :
    √t * (1+8*k*(2400000000000*s)^2*r) ≤
      weight δ*(1+8*(c*weight δ+d)*(2400000000000*2)^2*r)*exp (δ*t+2*t/c) := by
  let y := exp (δ*t/2)
  let u := exp (t/c)
  have y1 : 1 ≤ y := one_le_exp (by positivity)
  have u1 : 1 ≤ u := one_le_exp (by positivity)
  have y0 : 0 < y := by unfold y; positivity
  have u0 : 0 < u := by unfold u; positivity
  have a : t+1 ≤ weight δ*y := pay_linear _ _ hδ ht
  have b : √t ≤ weight δ*y := by
    apply le_trans _ a
    nlinarith [sq_sqrt ht,sq_nonneg (√t-1)]
  have z : k ≤ (c*weight δ+d)*y := by
    linarith [mul_le_mul_of_nonneg_left a hc.le,mul_le_mul_of_nonneg_left y1 hd]
  have q : 1 ≤ y*u^2 := one_le_mul_of_one_le_of_one_le y1 (one_le_pow₀ u1)
  have f : 0 < weight δ := by unfold weight; positivity
  calc
    _ ≤ (weight δ*y)*(y*u^2+8*((c*weight δ+d)*y)*(2400000000000*(2*u))^2*r) := by
      have su : s ≤ 2*u := ss
      gcongr
    _ = _ := by
      have e : exp (δ*t+2*t/c) = y^2*u^2 := by
        change _ = exp _ ^ 2 * exp _ ^ 2
        rw [sq,sq,← exp_add,← exp_add,← exp_add]
        congr 1; ring
      rw [e]
      ring

theorem absorb {c t m d k s r : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hk : 0 ≤ k) (hs : 0 ≤ s)
    (cm : loss*c+2/c = 2*√(2*loss)) (hm : m ≤ c*t+d) (hkm : k ≤ m)
    (ss : s ≤ 2*exp (t/c)) :
    √t * (2*exp (better*m)*(1+8*k*(2400000000000*s)^2*r)) ≤
      fee ((loss-better)*c) c d r * exp (2*√(2*loss)*t) := by
  let δ := (loss-better)*c
  have hδ : 0 < δ := mul_pos (sub_pos.mpr better_strict) hc
  have w := square_cost hδ hc ht hd hr hk hs (hkm.trans hm) ss
  have h : exp (better*m) ≤ exp (better*(c*t+d)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm better_pos.le)
  have e : exp (better*(c*t+d)) * exp (δ*t+2*t/c) =
      exp (better*d) * exp (2*√(2*loss)*t) := by
    rw [← exp_add,← exp_add,← cm]
    unfold δ
    congr 1
    ring
  rw [show ∀ a b : ℝ, √t * (2*a*b) = 2*a*(√t*b) by intros; ring]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    w (by positivity) (by positivity)) ?_
  unfold fee
  unfold δ at *
  apply le_of_eq
  linear_combination
    2*weight ((loss-better)*c)*(1+8*(c*weight ((loss-better)*c)+d)*(2400000000000*2)^2*r) * e

#print axioms absorb
end DropThree

