import AHWeak
import AIPrices
import AETransfer
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {L D g z s R J T K v B C c r j : ℝ}


lemma price_total (p : Level L D g z s R J T K v B r j) (c0 : K ≤ C)
    {m : ℕ} (cost : (m:ℝ)*B ≤ 2*(100*C)) :
    2 + (m:ℝ)*(2*C) + 2 ≤ charge C B := by
  unfold charge
  apply (le_div_iff₀ p.bp).mpr
  have cap : B ≤ C := by linarith only [p.bg,c0,p.bp]
  have ch : 10 ≤ C := by linarith only [p.bign,cap]
  linarith only [mul_le_mul_of_nonneg_right cost (show 0 ≤ C by linarith),
    cap,ch,mul_le_mul_of_nonneg_left ch (show 0 ≤ C by linarith)]

variable {G : Type*} [AddCommGroup G] {P U X S M Y : Finset G}

structure Pack (P U X : Finset G) (N : G → Finset G) (C c : ℝ) : Prop where
  ne : X.Nonempty
  inside : ∀ x ∈ X, N x ⊆ P
  cover : ∀ x ∈ X, ∀ y ∈ N x, y+x ∈ U
  count : ∀ x ∈ X, Paid (size P) (size (N x)) c
  bound : Paid (size U) (size P) C

theorem narrow_shifts (p : Level L D g z s R J T K v B r j) (pn : P.Nonempty)
    {N M : G → Finset G} (u : Pack P U X N C c)
    (c0 : K ≤ C) (cl : c ≤ C)
    (cover : ∀ x ∈ X, ∀ y ∈ M x, y+x ∈ U)
    (count : ∀ x ∈ X, Paid (size P) (size (M x)) c)
    (test : ∀ x ∈ X, ∀ y ∈ N x, 99/100 ≤ goodAt S (M x) y) :
    ∃ Z ⊆ X, ∃ a ∈ Z, Paid (size X) (size Z) (charge C B-2) ∧
      ∀ x ∈ Z, 9/10*exp (-B) ≤ rate S (N x) (M a) (x-a) := by
  have bg : B ≤ 100*C := by linarith only [p.bg,p.bp,c0]
  obtain ⟨m,hm,l,r⟩ := ceil_cost p.bp bg
  have h := size_pos.mpr pn
  have ni := fun x hx => size_pos.mp ((count x hx).pos h)
  obtain ⟨x,hx⟩ := u.ne
  obtain ⟨y,hy⟩ := ni x hx
  have hu : U.Nonempty := ⟨_,cover x hx y hy⟩
  let w := exp (-c)*size P
  have wp : 0 < w := mul_pos (exp_pos _) h
  have f : Paid (size U) w (2*C) :=
    (u.bound.trans (Paid.exp_mul _ c)).relax wp.le (by linarith only [cl])
  have cost : 2 * size U * exp (-(m:ℝ)*B*2/5) ≤ w/100 := by
    have b := cost_numeric wp.le (show 100 ≤ C by linarith only [p.huge,c0]) f
      (c:= -(m:ℝ)*B*2/5) (by linarith only [l,p.huge,c0])
    linarith only [b,wp]
  obtain ⟨Z,sub,a,ha,e,good⟩ := weak_inside N M u.ne hu ni hm
    (by linarith only [p.bign] : 10 ≤ B) wp (fun i hi => Paid.neg_bound.mp (u.count i hi))
    u.cover test cover (fun i hi => cost.trans
      (div_le_div_of_nonneg_right (Paid.neg_bound.mp (count i hi)) (by norm_num)))
  have pay := Paid.sample wp (size_nonneg Z) f (size_nonneg U) e
  exact ⟨Z,sub,a,ha,pay.relax (size_nonneg _) (by linarith only [price_total p c0 r]),good⟩

#print axioms narrow_shifts
end ShiftRoth.Pair.Optimize.Levels

