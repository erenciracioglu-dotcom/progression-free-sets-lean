import AERegular
import AEBudget
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]


variable {Γ : Finset (CharG G)} {r u a L : ℝ}

namespace Reg
lemma ne (h : Reg Γ r) : (ball Γ r).Nonempty := ball_ne _ h.pos.le
lemma plus (h : Reg Γ r) : (ball Γ (r+slack Γ*r)).Nonempty :=
  ball_ne _ (add_nonneg h.pos.le (mul_nonneg (slack_pos Γ).le h.pos.le))
lemma minus_pos (h : Reg Γ r) : 0 < r-slack Γ*r := by
  linarith only [h.pos,mul_le_mul_of_nonneg_right (slack_small Γ) h.pos.le]
lemma minus (h : Reg Γ r) : (ball Γ (r-slack Γ*r)).Nonempty :=
  ball_ne _ h.minus_pos.le
lemma stable (h : Reg Γ r) :
    100000000*size (ball Γ (r+slack Γ*r)) ≤ 100000001*size (ball Γ r) := by
  have a := size_mono (ball_mono Γ (sub_le_self r (mul_nonneg (slack_pos Γ).le h.pos.le)))
  linarith only [a,h.reg]
lemma up (h : Reg Γ r) : size (ball Γ (r+slack Γ*r)) ≤ 2*size (ball Γ r) := by
  linarith only [h.stable,size_nonneg (ball Γ r)]
lemma down (h : Reg Γ r) : size (ball Γ r) ≤ 2*size (ball Γ (r-slack Γ*r)) := by
  have a := size_mono (ball_mono Γ (le_add_of_nonneg_right
    (a:=r) (mul_nonneg (slack_pos Γ).le h.pos.le)))
  linarith only [a,h.reg,size_nonneg (ball Γ (r-slack Γ*r))]
lemma base (h : Reg Γ r) {x : G} (hx : x ∈ ball Γ (slack Γ*r)) :
    baseAt (ball Γ r) x :=
  close_char h.ne (ball_mono Γ (le_add_of_nonneg_right (mul_nonneg (slack_pos Γ).le h.pos.le)))
    (fun _ hy => ball_add hy hx le_rfl) h.stable
end Reg

def rankOK (Γ : Finset (CharG G)) (a : ℝ) := size Γ ≤ 10^90 * a^9

omit [Fintype G] in
lemma rank_bound (sc : Scale L a) (rk : rankOK Γ a) :
    10^80*a^9 ≤ slack Γ * exp (300*log a) := by
  have ha := sc.pos
  have u : 1 ≤ a^9 := one_le_pow₀ (by linarith [sc.big])
  have t : (4*(countSteps Γ : ℝ)) ≤ 10^103*a^9 := by
    unfold countSteps
    push_cast
    unfold rankOK size at rk
    linarith only [rk,u]
  have p : 0 < (countSteps Γ:ℝ) := by linarith [steps_bound Γ]
  apply le_of_mul_le_mul_left _ (show 0 < 4*(countSteps Γ:ℝ) by positivity)
  rw [←mul_assoc _ (slack Γ),slack_exact,one_mul,show (300:ℝ) = ((300:ℕ):ℝ) by norm_num,
    exp_nat_mul,exp_log ha]
  apply (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (10:ℝ)^80*a^9)).trans
  rw [show 10^103*a^9*(10^80*a^9) = 10^183 * a^18 by ring,show (300:ℕ) = 282+18 by decide,pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 183 ≤ 282)).trans
    (pow_le_pow_left₀ (by norm_num) sc.big _)

structure Thin (Γ : Finset (CharG G)) (a r u : ℝ) : Prop where
  reg : Reg Γ u
  le : u ≤ r
  small : ∀ m : ℝ, m ≤ 10^80*a^9 → m*u ≤ slack Γ*r
  cost : Paid r u (301*log a)

lemma Scale.log_nn (sc : Scale L a) : 0 ≤ log a := log_nonneg (by linarith [sc.big])
lemma Scale.gap (sc : Scale L a) : 10*L ≤ 10^80*a^9 := by
  have b := pow_le_pow_right₀ (show 1 ≤ a by linarith [sc.big]) (show 2 ≤ 9 by decide)
  rw [sc.sq] at b
  linarith only [b,sc.large]

lemma Thin.gap (h : Thin Γ a r u) (sc : Scale L a) : 10*u ≤ slack Γ*r :=
  h.small _ (by linarith [sc.gap,sc.large])

lemma narrow (sc : Scale L a) (rk : rankOK Γ a) (h : Reg Γ r) :
    ∃ u, Thin Γ a r u := by
  let q := exp (-(300*log a))*r
  have qp : 0 < q := mul_pos (exp_pos _) h.pos
  have small : q ≤ r := mul_le_of_le_one_left h.pos.le
    (exp_le_one_iff.mpr (by linarith [sc.log_nn]))
  obtain ⟨u,b,d,p⟩ := regularize Γ qp (small.trans h.cap)
  refine ⟨u,p,d.trans small,?_,?_⟩
  · intro m hm
    have g := hm.trans (rank_bound sc rk)
    apply (mul_le_mul_of_nonneg_right g p.pos.le).trans
    apply (mul_le_mul_of_nonneg_left d (mul_nonneg (slack_pos _).le (exp_pos _).le)).trans
    dsimp [q]
    rw [mul_assoc,←mul_assoc (exp _),←exp_add,add_neg_cancel,exp_zero,one_mul]
  · have w : Paid q u (log a) := by
      rw [Paid,exp_log sc.pos]
      linarith only [b,mul_le_mul_of_nonneg_right sc.big p.pos.le,p.pos]
    exact ((Paid.exp_mul r (300*log a)).trans w).relax p.pos.le (by linarith)

#print axioms narrow
end ShiftRoth
