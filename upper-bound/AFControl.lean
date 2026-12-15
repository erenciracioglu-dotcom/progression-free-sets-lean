import AEControl
import AFChang
import AFAnchor
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]

variable {a s L r : ℝ} {Γ : Finset (CharG G)}

lemma Sixth.lognn (sc : Sixth L a) : 0 ≤ log a := log_nonneg (by linarith [sc.big])

lemma Sixth.wide (sc : Sixth L a) : Scale ((a^12)^2) (a^12) := by
  have l : a^1 ≤ a^12 := pow_le_pow_right₀ (by linarith [sc.big]) (by decide)
  rw [pow_one] at l
  exact ⟨sc.big.trans l,rfl⟩

lemma Sixth.room (sc : Sixth L a) : 10^125*a^26 ≤ 10^80*(a^12)^9 := by
  rw [show (a^12)^9 = a^82*a^26 by ring,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have x := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) sc.big 82
  linarith only [x]

lemma num_characters (sc : Sixth L a) (hs : 1 ≤ s) (hL : s ≤ 3*L) :
    ∃ m : ℕ, 1 ≤ (m:ℝ) ∧ 10^22*(10^95*a^20*s+2+3) ≤ (m:ℝ) ∧
      (m:ℝ) ≤ 10^118*a^20*s ∧ 100000*(m:ℝ) ≤ 10^80*(a^12)^9 := by
  have ha := sc.ap
  have one : 1 ≤ a^20*s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [sc.big])) hs
  obtain ⟨m,_,l,d⟩ := ceil_cost (a:=10^22*(10^95*a^20*s+2+3)) (b:=1)
    (by norm_num) (by linarith only [one])
  rw [mul_one] at l d
  have p : (m:ℝ) ≤ 10^118*a^20*s := by linarith only [d,one]
  refine ⟨m,by linarith only [l,one],l,p,?_⟩
  rw [←sc.pow] at hL
  apply le_trans (b:=10^125*a^26)
  · linarith only [p,mul_le_mul_of_nonneg_left hL (show 0 ≤ a^20 by positivity),
      show 0 ≤ a^26 by positivity]
  exact sc.room

theorem control (sc : Sixth L a) (rk : rankOK Γ (a^12)) (hr : Reg Γ r) (hs : 1 ≤ s)
    (hL : s ≤ 3*L) {Z : Finset G} (hz : Z.Nonempty) (sub : Z ⊆ ball Γ r)
    (cost : Paid (size (ball Γ r)) (size Z) (10^95*a^20*s)) :
    ∃ Λ : Finset (CharG G), ∃ v, Reg Λ v ∧ size Λ ≤ size Γ + 10^118*a^20*s ∧
      Paid r v (8000*log a) ∧ ApproxSpec Z (ball Λ v) := by
  obtain ⟨m,hm,lim,upper,p⟩ := num_characters sc hs hL
  obtain ⟨w,hw⟩ := narrow sc.wide rk hr
  obtain ⟨u,hu⟩ := narrow sc.wide rk hw.reg
  have room := ball_room (m:=m) (s:=w) (t:=r+slack Γ*r) sub
    (add_le_add le_rfl (hw.small _ (by linarith only [hm,p])))
  have price : Paid (size (ball Γ (r+slack Γ*r))) (size Z) (10^95*a^20*s+2) := by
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
      rw [Paid,exp_log sc.ap]
      linarith only [mul_le_mul_of_nonneg_right sc.big vreg.pos.le,h1,vreg.pos]
    exact ((hw.cost.trans hu.cost).trans payment).relax vreg.pos.le (by
      rw [log_pow]
      norm_num
      linarith [sc.lognn])
  intro χ b x hx
  have f : v ≤ slack Γ*w := by linarith only [hu.gap sc.wide,h2,hu.reg.pos]
  exact c x (mem_ball.mp (ball_reduce subset_union_right h2 hx))
    (hw.reg.base (ball_reduce subset_union_left f hx)) χ b

#print axioms control
end ShiftRoth.Pair
