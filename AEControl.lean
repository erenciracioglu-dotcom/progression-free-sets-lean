import AEThin
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]

variable {a s L r : ℝ} {Γ : Finset (CharG G)}

lemma num_characters (sc : Scale L a) (hs : 1 ≤ s) (hL : s ≤ 3*L) :
    ∃ m : ℕ, 1 ≤ (m:ℝ) ∧ 100*(10^63*a^7*s+2+3) ≤ (m:ℝ) ∧
      (m:ℝ) ≤ 10^66*a^7*s ∧ 100000*(m:ℝ) ≤ 10^80*a^9 := by
  have ha := sc.pos
  have one : 1 ≤ a^7*s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [sc.big])) hs
  obtain ⟨m,_,l,d⟩ := ceil_cost (a:=100*(10^63*a^7*s+2+3)) (b:=1)
    (by norm_num) (by linarith only [one])
  rw [mul_one] at l d
  have p : (m:ℝ) ≤ 10^66*a^7*s := by linarith only [d,one]
  refine ⟨m,by linarith only [l,one],l,p,?_⟩
  rw [←sc.sq] at hL
  linarith only [p,mul_le_mul_of_nonneg_left hL (show 0 ≤ a^7 by positivity),
    show 0 ≤ a^9 by positivity]

omit [Fintype G] in
lemma shell_union (Γ Λ : Finset (CharG G)) : size (Γ ∪ Λ) ≤ size Γ + size Λ := by
  unfold size
  exact_mod_cast card_union_le Γ Λ

theorem control (sc : Scale L a) (rk : rankOK Γ a) (hr : Reg Γ r) (hs : 1 ≤ s)
    (hL : s ≤ 3*L) {Z : Finset G} (hz : Z.Nonempty) (sub : Z ⊆ ball Γ r)
    (cost : Paid (size (ball Γ r)) (size Z) (10^63*a^7*s)) :
    ∃ Λ : Finset (CharG G), ∃ v, Reg Λ v ∧ size Λ ≤ size Γ + 10^66*a^7*s ∧
      Paid r v (603*log a) ∧ ApproxSpec Z (ball Λ v) := by
  obtain ⟨m,hm,lim,upper,p⟩ := num_characters sc hs hL
  obtain ⟨w,hw⟩ := narrow sc rk hr
  obtain ⟨u,hu⟩ := narrow sc rk hw.reg
  have room := ball_room (m:=m) (s:=w) (t:=r+slack Γ*r) sub
    (add_le_add le_rfl (hw.small _ (by linarith only [hm,p])))
  have price : Paid (size (ball Γ (r+slack Γ*r))) (size Z) (10^63*a^7*s+2) := by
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
    exact ((hw.cost.trans hu.cost).trans payment).relax vreg.pos.le (by linarith)
  intro χ b x hx
  have f : v ≤ slack Γ*w := by linarith only [hu.gap sc,h2,hu.reg.pos]
  exact c x (mem_ball.mp (ball_reduce subset_union_right h2 hx))
    (hw.reg.base (ball_reduce subset_union_left f hx)) χ b

#print axioms control
end ShiftRoth
