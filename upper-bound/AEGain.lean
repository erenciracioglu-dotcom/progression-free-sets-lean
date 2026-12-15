import AELadder
import AEControl
import AEHom
import AESeed
import AEBound
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]

variable {Γ : Finset (CharG G)} {a L b r u : ℝ}
variable {A C : Finset G}

theorem ready_gain (sc : Scale L a) (ha : A.Nonempty) (hb : 0 < b)
    (rk : rankOK Γ a) {Q : ℕ → Finset G}
    (balls : ∀ i, ∃ v, Q i = ball Γ v ∧ Reg Γ v ∧
        Paid r v (((i:ℝ)+2)*(301*log a)))
    (out : Ready (corr A b) Q L a) :
    ∃ s, 1 ≤ s ∧ s ≤ 3*L ∧ ∃ Λ : Finset (CharG G), ∃ v, Reg Λ v ∧
      size Λ ≤ size Γ + 10^66*a^7*s ∧ Paid r v (1300*s*log a) ∧
      ∃ x, (1001/1000)*exp (s/100) ≤ b*avg (ball Λ v) (fun y => mass A (x+y)) := by
  obtain ⟨s,hs,sl,i,ix,σ,high,Y,M,S,Z,hy,hm,hz,sub,cost,top,start,per,ey,em⟩ := out
  obtain ⟨q,eq,reg,price⟩ := balls i
  rw [eq] at sub cost
  obtain ⟨Λ,v,hv,card,charge,sp⟩ := control sc rk reg hs sl hz sub cost
  have ps : 0 < σ := by linarith [high.min hs]
  obtain ⟨x,hx⟩ := from_period hb.le ps ha hy hm hz hv.ne sp top start per ey em
  have bound : ((i:ℝ)+2)*(301*log a) + 603*log a ≤ 1300*s*log a := by
    linarith only [mul_le_mul_of_nonneg_right ix sc.log_nn,mul_le_mul_of_nonneg_right hs sc.log_nn,
      sc.log_nn]
  refine ⟨s,hs,sl,Λ,v,hv,card,(price.trans charge).relax hv.pos.le bound,x,?_⟩
  linarith only [hx,high.gain hs,ps]

lemma Reg.padded_fraction (reg : Reg Γ r) :
    999/1000 ≤ size (ball Γ r)/size (ball Γ (r+slack Γ*r)) := by
  rw [le_div_iff₀ (size_pos.mpr reg.plus)]
  linarith only [reg.stable,size_nonneg (ball Γ r)]

lemma Reg.padded_price (reg : Reg Γ r) (sc : Scale L a)
    (h : exp (-L) ≤ size C/size (ball Γ r)) :
    Paid (size (ball Γ (r+slack Γ*r))) (size C) (2*L) := by
  have f : Paid (size (ball Γ r)) (size C) L :=
    Paid.neg_bound.mpr ((le_div_iff₀ (size_pos.mpr reg.ne)).mp h)
  have q : Paid (size (ball Γ (r+slack Γ*r))) (size (ball Γ r)) L :=
    Paid.by_factor (size_nonneg _) reg.up (by linarith [sc.large])
  exact (q.trans f).relax (size_nonneg _) (by linarith)

/-- Transfer from two concentric regular windows to a density increment. -/
theorem local_gain (sc : Scale L a) (rk : rankOK Γ a)
    {e : G ≃+ G} (dbl : ∀ x, e x = x+x) (reg : Reg Γ r) (thin : Thin Γ a r u)
    (ha : A.Nonempty) (sub : A ⊆ ball Γ r)
    (hc : C.Nonempty) (subc : C ⊆ ball (pull e Γ) u)
    (α : exp (-L) ≤ size A/size (ball Γ r))
    (γ : exp (-L) ≤ size C/size (ball (pull e Γ) u))
    (few : size (ball Γ r)*avg C (sumK (mass A)) ≤ 1/2) :
    ∃ s, 1 ≤ s ∧ s ≤ 3*L ∧ ∃ Λ : Finset (CharG G), ∃ v, Reg Λ v ∧
      size Λ ≤ size Γ + 10^66*a^7*s ∧ Paid r v (2000*s*log a) ∧
      ∃ x, (1001/1000)*exp (s/100) ≤
        size (ball Γ r)*avg (ball Λ v) (fun y => mass A (x+y)) := by
  have reg' := thin.reg.pullback e
  have rk' := rk.pullback e
  obtain ⟨w,hw⟩ := narrow sc rk' reg'
  obtain ⟨D,Q,eq,bands,balls⟩ := ladder sc rk' hw.reg
  have aux : D 0 ⊆ ball Γ (2*u) := by
    rw [eq]
    exact Subset.trans (ball_mono _ hw.le) (doubled_sub dbl _ _)
  have hu := thin.reg.pos
  have uw := hw.reg.pos
  have inc : ∀ d ∈ C, ∀ y ∈ A, d-y ∈ ball Γ (r+slack Γ*r) := by
    intro d hd y hy
    exact ball_sub (doubled_sub dbl Γ u (subc hd)) (sub hy) (by linarith only [thin.gap sc,hu])
  have pad : ∀ x ∈ D 0, ∀ y ∈ D 0, ∀ t ∈ A, (x-y)+t ∈ ball Γ (r+slack Γ*r) := by
    intro x hx y hy t ht
    exact ball_add (ball_sub (aux hx) (aux hy) le_rfl) (sub ht) (by linarith only [thin.gap sc,hu])
  have guard : ∀ x ∈ D 0, ∀ y ∈ D 0, ∀ z ∈ C, z-(x-y) ∈
      ball (pull e Γ) (u+slack (pull e Γ)*u) := by
    rw [eq]
    intro x hx y hy z hz
    exact ball_sub (subc hz) (ball_sub hx hy le_rfl) (by linarith only [hw.gap sc,uw])
  have hb := size_pos.mpr reg.ne
  have out := few_to_ready ha reg.plus hc reg'.plus sc hb reg.padded_fraction α bands inc
    pad guard (reg'.padded_price sc γ) few
  obtain ⟨s,hs,hL,Λ,v,hv,card,cost,gain⟩ := ready_gain sc ha hb rk' balls out
  rw [pull_size] at card
  refine ⟨s,hs,hL,Λ,v,hv,card,?_,gain⟩
  apply ((thin.cost.trans hw.cost).trans cost).relax hv.pos.le
  linarith only [mul_le_mul_of_nonneg_right hs sc.log_nn,sc.log_nn]

#print axioms local_gain
end ShiftRoth
