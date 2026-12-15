import AFControl
import AGRestart
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical
 ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {a s L r : ℝ} {Γ : Finset (CharG G)}

def increment (L a : ℝ) := 10^113*L^3*(rateScale a)^3

lemma wider (sc : Scale L a) : Scale ((a^12)^2) (a^12) :=
  (show Sixth (a^6) a from ⟨sc.big,rfl⟩).wide

lemma room (sc : Scale L a) :
    10^119*L^4*(rateScale a)^3 ≤ 10^80*(a^12)^9 := by
  have ha := sc.pos
  have r := pow_le_pow_left₀ (rate_pos sc).le (rate_linear sc) 3
  apply le_trans (mul_le_mul_of_nonneg_left r (show 0 ≤ 10^119*L^4 by positivity))
  rw [←sc.sq,show (a^12)^9 = a^97*a^11 by ring]
  have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) sc.big 97
  linarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ a^11 by positivity),
    show 0 ≤ a^11 by positivity]

lemma num_characters (sc : Scale L a) (hs : 1 ≤ s) (hL : s ≤ 3*L) :
    ∃ m : ℕ, 1 ≤ (m:ℝ) ∧ 10^22*(costBound L (rateScale a) s+2+3) ≤ (m:ℝ) ∧
      (m:ℝ) ≤ increment L a*s ∧ 100000*(m:ℝ) ≤ 10^80*(a^12)^9 := by
  have hl : 1 ≤ L := by linarith [sc.large]
  have hq : 1 ≤ rateScale a := by linarith [rate_low sc]
  have one := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (n:=3) hl) (one_le_pow₀ (n:=3) hq)) hs
  unfold costBound increment
  obtain ⟨m,_,l,d⟩ := ceil_cost (a:=10^22*(10^90*L^3*(rateScale a)^3*s+2+3)) (b:=1)
    (by norm_num) (by linarith only [one])
  rw [mul_one] at l d
  have p : (m:ℝ) ≤ 10^113*L^3*(rateScale a)^3*s := by linarith only [d,one]
  refine ⟨m,by linarith only [l,one],l,p,?_⟩
  have lp := sc.lp
  have qp := rate_pos sc
  apply le_trans _ (room sc)
  linarith only [p,mul_le_mul_of_nonneg_left hL (show 0 ≤ L^3*(rateScale a)^3 by positivity),
    show 0 ≤ L^4*(rateScale a)^3 by positivity]

theorem control (sc : Scale L a) (rk : rankOK Γ (a^12)) (hr : Reg Γ r) (hs : 1 ≤ s)
    (hL : s ≤ 3*L) {Z : Finset G} (hz : Z.Nonempty) (sub : Z ⊆ ball Γ r)
    (cost : Paid (size (ball Γ r)) (size Z) (costBound L (rateScale a) s)) :
    ∃ Λ : Finset (CharG G), ∃ v, Reg Λ v ∧ size Λ ≤ size Γ + increment L a*s ∧
      Paid r v (8000*log a) ∧ ApproxSpec Z (ball Λ v) := by
  obtain ⟨m,hm,lim,upper,p⟩ := num_characters sc hs hL
  obtain ⟨w,hw⟩ := narrow (wider sc) rk hr
  obtain ⟨u,hu⟩ := narrow (wider sc) rk hw.reg
  have room := ball_room (m:=m) (s:=w) (t:=r+slack Γ*r) sub
    (add_le_add le_rfl (hw.small _ (by linarith only [hm,p])))
  have price : Paid (size (ball Γ (r+slack Γ*r))) (size Z) (costBound L (rateScale a) s+2) := by
    have x : Paid (size (ball Γ (r+slack Γ*r))) (size (ball Γ r)) 2 :=
      Paid.by_factor (size_nonneg _) hr.up (by norm_num)
    rw [add_comm _ (2:ℝ)]
    exact x.trans cost
  have q : (m:ℝ)*u ≤ 1/100000 := by
    have g := hu.small _ p
    linarith only [g,mul_le_mul_of_nonneg_right (slack_small Γ) hw.reg.pos.le,hw.reg.cap]
  obtain ⟨Λ,hΛ,c⟩ := local_chang hr.plus hw.reg.ne hz room price lim hu.reg.pos.le hm q
  obtain ⟨v,h1,h2,vreg⟩ := regularize (Γ ∪ Λ) hu.reg.pos hu.reg.cap
  refine ⟨Γ ∪ Λ,v,vreg,(shell_union _ _).trans (add_le_add le_rfl (hΛ.trans upper)),?_,?_⟩
  · have payment : Paid u v (log a) := by
      rw [Paid,exp_log sc.pos]
      linarith only [mul_le_mul_of_nonneg_right sc.big vreg.pos.le,h1,vreg.pos]
    exact ((hw.cost.trans hu.cost).trans payment).relax vreg.pos.le (by
      rw [log_pow]
      norm_num
      linarith [sc.log_nn])
  intro χ b x hx
  have f : v ≤ slack Γ*w := by linarith only [hu.gap (wider sc),h2,hu.reg.pos]
  exact c x (mem_ball.mp (ball_reduce subset_union_right h2 hx))
    (hw.reg.base (ball_reduce subset_union_left f hx)) χ b

#print axioms control
end ShiftRoth.Pair.Moving
