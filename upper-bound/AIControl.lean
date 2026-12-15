import AISizes
import AIAccuracy
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {a s L r : ℝ} {Γ : Finset (CharG G)}

theorem control (sc : Scale L a) (ha : 10^450 ≤ a) (rk : rankOK Γ (a^12)) (hr : Reg Γ r) (hs : 1 ≤ s)
    (hL : s ≤ L) {Z : Finset G} (hz : Z.Nonempty) (sub : Z ⊆ ball Γ r)
    (cost : Paid (size (ball Γ r)) (size Z) (maxCost L s)) :
    ∃ Λ : Finset (CharG G), ∃ v, Reg Λ v ∧ size Λ ≤ size Γ + increment L*max 1 (s/2) ∧
      Paid r v (8000*log a) ∧ ApproxSpec Z (ball Λ v) := by
  obtain ⟨m,hm,lim,upper,p⟩ := num_characters sc ha hs hL
  obtain ⟨w,hw⟩ := narrow (Moving.wider sc) rk hr
  obtain ⟨u,hu⟩ := narrow (Moving.wider sc) rk hw.reg
  have room := ball_room (m:=m) (s:=w) (t:=r+slack Γ*r) sub
    (add_le_add le_rfl (hw.small _ (by linarith only [hm,p])))
  have price : Paid (size (ball Γ (r+slack Γ*r))) (size Z) (maxCost L s+2) := by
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
  have f : v ≤ slack Γ*w := by linarith only [hu.gap (Moving.wider sc),h2,hu.reg.pos]
  exact c x (mem_ball.mp (ball_reduce subset_union_right h2 hx))
    (hw.reg.base (ball_reduce subset_union_left f hx)) χ b

#print axioms control
end ShiftRoth.Pair.Optimize.Levels
