import AISeed
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
open scoped ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {Γ : Finset (CharG G)} {a L b r u : ℝ}
variable {A C : Finset G}

theorem found_gain (sc : Scale L a) (bigA : 10^450 ≤ a)
    (rk : rankOK Γ (a^12)) (reg : Reg Γ r)
    (out : Found A (ball Γ r) b L) :
    ∃ s, 1 ≤ s ∧ s ≤ 3*L ∧ ∃ Λ : Finset (CharG G), ∃ v, Reg Λ v ∧
      size Λ ≤ size Γ + increment L*s ∧ Paid r v (8010*log a) ∧
      ∃ x, (1001/1000)*exp (s/100) ≤ b*avg (ball Λ v) (fun y => mass A (x+y)) := by
  obtain ⟨g,e,hg,gl,pe,lb,Z,sub,hz,cost,test⟩ := out
  obtain ⟨Λ,v,hv,card,charge,sp⟩ := control sc bigA rk reg hg gl hz sub cost
  obtain ⟨u,hu,pr,acc⟩ := increase_accuracy hv sp (by linarith only [bigA]) (by rw [sc.sq]; exact lb) pe
  refine ⟨max 1 (g/2),le_max_left _ _,max_le (by linarith only [sc.large]) (by linarith only [gl,sc.large]),
    Λ,u,hu,card,(charge.trans pr).relax hu.pos.le (by linarith only [sc.log_nn]),test _ hu.ne acc⟩

/-- Transfer from two concentric regular windows to a density increment. -/
theorem local_gain (sc : Scale L a) (bigA : 10^450 ≤ a) (rk : rankOK Γ (a^12))
    {e : G ≃+ G} (dbl : ∀ x, e x = x+x) (reg : Reg Γ r) (thin : Thin Γ (a^12) r u)
    (ha : A.Nonempty) (sub : A ⊆ ball Γ r)
    (hc : C.Nonempty) (subc : C ⊆ ball (pull e Γ) u)
    (α : exp (-L) ≤ size A/size (ball Γ r))
    (γ : exp (-L) ≤ size C/size (ball (pull e Γ) u))
    (few : size (ball Γ r)*avg C (sumK (mass A)) ≤ 1/2) :
    ∃ s, 1 ≤ s ∧ s ≤ 3*L ∧ ∃ Λ : Finset (CharG G), ∃ v, Reg Λ v ∧
      size Λ ≤ size Γ + increment L*s ∧ Paid r v (20000*s*log a) ∧
      ∃ x, (1001/1000)*exp (s/100) ≤
        size (ball Γ r)*avg (ball Λ v) (fun y => mass A (x+y)) := by
  have reg' := thin.reg.pullback e
  have rk' := rk.pullback e
  obtain ⟨w,hw⟩ := narrow (Moving.wider sc) rk' reg'
  obtain ⟨q,hq⟩ := narrow (Moving.wider sc) rk' hw.reg
  have geo := one_path sc hw.reg hq
  have aux : ball (pull e Γ) w ⊆ ball Γ (2*u) := by
    exact Subset.trans (ball_mono _ hw.le) (doubled_sub dbl _ _)
  have hu := thin.reg.pos
  have uw := hw.reg.pos
  have inc : ∀ d ∈ C, ∀ y ∈ A, d-y ∈ ball Γ (r+slack Γ*r) := by
    intro d hd y hy
    exact ball_sub (doubled_sub dbl Γ u (subc hd)) (sub hy) (by linarith only [thin.gap (Moving.wider sc),hu])
  have pad : ∀ x ∈ ball (pull e Γ) w, ∀ y ∈ ball (pull e Γ) w, ∀ t ∈ A, (x-y)+t ∈ ball Γ (r+slack Γ*r) := by
    intro x hx y hy t ht
    exact ball_add (ball_sub (aux hx) (aux hy) le_rfl) (sub ht) (by linarith only [thin.gap (Moving.wider sc),hu])
  have guard : ∀ x ∈ ball (pull e Γ) w, ∀ y ∈ ball (pull e Γ) w, ∀ z ∈ C, z-(x-y) ∈
      ball (pull e Γ) (u+slack (pull e Γ)*u) := by
    intro x hx y hy z hz
    exact ball_sub (subc hz) (ball_sub hx hy le_rfl) (by linarith only [hw.gap (Moving.wider sc),uw])
  have hb := size_pos.mpr reg.ne
  have out := few_to_found ha reg.plus hc reg'.plus sc bigA hb reg.padded_fraction α geo
    hw.reg.ne (by simp) hw.reg.up inc
    pad guard (reg'.padded_price sc γ) few
  obtain ⟨s,hs,hL,Λ,v,hv,card,cost,gain⟩ := found_gain sc bigA rk' hq.reg out
  rw [pull_size] at card
  refine ⟨s,hs,hL,Λ,v,hv,card,?_,gain⟩
  apply (((thin.cost.trans hw.cost).trans hq.cost).trans cost).relax hv.pos.le
  rw [log_pow]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hs sc.log_nn,sc.log_nn]

#print axioms local_gain
end ShiftRoth.Pair.Optimize.Levels
