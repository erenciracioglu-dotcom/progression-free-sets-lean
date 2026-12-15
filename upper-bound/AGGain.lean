import AGSeed
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {Γ : Finset (CharG G)} {a L b r u : ℝ}
variable {A C : Finset G}

theorem found_gain (sc : Scale L a) (ha : A.Nonempty) (hb : 0 < b)
    (rk : rankOK Γ (a^12)) (reg : Reg Γ r)
    (out : Found (corr A b) (ball Γ r) L a) :
    ∃ s, 1 ≤ s ∧ s ≤ 3*L ∧ ∃ Λ : Finset (CharG G), ∃ v, Reg Λ v ∧
      size Λ ≤ size Γ + increment L a*s ∧ Paid r v (8000*log a) ∧
      ∃ x, (1001/1000)*exp (s/100) ≤ b*avg (ball Λ v) (fun y => mass A (x+y)) := by
  obtain ⟨s,hs,sl,σ,high,Y,M,Z,hy,hm,sub,o,ho,cost,⟨w,hw,per⟩,ey,em⟩ := out
  have hz : Z.Nonempty := ⟨o,ho⟩
  obtain ⟨Λ,v,hv,card,charge,sp⟩ := control sc rk reg hs sl hz sub cost
  have ps : 0 < σ := by linarith [high.min hs]
  obtain ⟨x,hx⟩ := from_anchor hb.le ps ha hy hm hz hv.ne sp hw per ey em
  refine ⟨s,hs,sl,Λ,v,hv,card,charge,x,?_⟩
  linarith only [hx,high.gain hs,ps]

/-- Transfer from two concentric regular windows to a density increment. -/
theorem local_gain (sc : Scale L a) (rk : rankOK Γ (a^12))
    {e : G ≃+ G} (dbl : ∀ x, e x = x+x) (reg : Reg Γ r) (thin : Thin Γ (a^12) r u)
    (ha : A.Nonempty) (sub : A ⊆ ball Γ r)
    (hc : C.Nonempty) (subc : C ⊆ ball (pull e Γ) u)
    (α : exp (-L) ≤ size A/size (ball Γ r))
    (γ : exp (-L) ≤ size C/size (ball (pull e Γ) u))
    (few : size (ball Γ r)*avg C (sumK (mass A)) ≤ 1/2) :
    ∃ s, 1 ≤ s ∧ s ≤ 3*L ∧ ∃ Λ : Finset (CharG G), ∃ v, Reg Λ v ∧
      size Λ ≤ size Γ + increment L a*s ∧ Paid r v (20000*s*log a) ∧
      ∃ x, (1001/1000)*exp (s/100) ≤
        size (ball Γ r)*avg (ball Λ v) (fun y => mass A (x+y)) := by
  have reg' := thin.reg.pullback e
  have rk' := rk.pullback e
  obtain ⟨w,hw⟩ := narrow (wider sc) rk' reg'
  obtain ⟨q,hq⟩ := narrow (wider sc) rk' hw.reg
  have geo := one_path sc hw.reg hq
  have aux : ball (pull e Γ) w ⊆ ball Γ (2*u) := by
    exact Subset.trans (ball_mono _ hw.le) (doubled_sub dbl _ _)
  have hu := thin.reg.pos
  have uw := hw.reg.pos
  have inc : ∀ d ∈ C, ∀ y ∈ A, d-y ∈ ball Γ (r+slack Γ*r) := by
    intro d hd y hy
    exact ball_sub (doubled_sub dbl Γ u (subc hd)) (sub hy) (by linarith only [thin.gap (wider sc),hu])
  have pad : ∀ x ∈ ball (pull e Γ) w, ∀ y ∈ ball (pull e Γ) w, ∀ t ∈ A, (x-y)+t ∈ ball Γ (r+slack Γ*r) := by
    intro x hx y hy t ht
    exact ball_add (ball_sub (aux hx) (aux hy) le_rfl) (sub ht) (by linarith only [thin.gap (wider sc),hu])
  have guard : ∀ x ∈ ball (pull e Γ) w, ∀ y ∈ ball (pull e Γ) w, ∀ z ∈ C, z-(x-y) ∈
      ball (pull e Γ) (u+slack (pull e Γ)*u) := by
    intro x hx y hy z hz
    exact ball_sub (subc hz) (ball_sub hx hy le_rfl) (by linarith only [hw.gap (wider sc),uw])
  have hb := size_pos.mpr reg.ne
  have out := few_to_found ha reg.plus hc reg'.plus sc hb reg.padded_fraction α geo
    hw.reg.ne (by simp) hw.reg.up inc
    pad guard (reg'.padded_price sc γ) few
  obtain ⟨s,hs,hL,Λ,v,hv,card,cost,gain⟩ := found_gain sc ha hb rk' hq.reg out
  rw [pull_size] at card
  refine ⟨s,hs,hL,Λ,v,hv,card,?_,gain⟩
  apply (((thin.cost.trans hw.cost).trans hq.cost).trans cost).relax hv.pos.le
  rw [log_pow]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hs sc.log_nn,sc.log_nn]

#print axioms local_gain
end ShiftRoth.Pair.Moving
