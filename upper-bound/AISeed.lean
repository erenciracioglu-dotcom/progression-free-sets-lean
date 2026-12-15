import AEGain
import AIControl
import AIFound
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
open scoped ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]

variable {Γ : Finset (CharG G)} {a L r u : ℝ}

lemma one_path (sc : Scale L a) (reg : Reg Γ r) (h : Thin Γ (a^12) r u) :
    Path (ball Γ (r+slack Γ*r)) (ball Γ u) (fun m => ball Γ (r+2*m*u)) (L^3) := by
  have up := h.reg.pos
  refine ⟨reg.plus,ball_zero _ up.le,ball_sym _ _,?_,?_,?_⟩
  · intro x y le
    exact ball_mono Γ (by linarith only [mul_le_mul_of_nonneg_right le up.le])
  · intro m le
    have l : a^12 ≤ a^26 := pow_le_pow_right₀ (by linarith [sc.big]) (by decide)
    have v : 2*m ≤ 10^80*(a^12)^9 := by
      apply le_trans _ (show Sixth (a^6) a from ⟨sc.big,rfl⟩).room
      rw [←sc.sq] at le
      linarith only [le,l,show 0 ≤ a^26 by positivity]
    exact ball_mono Γ (add_le_add le_rfl (h.small _ v))
  intro m k hk x hx y hy z hz
  exact ball_add hz (ball_sub hx hy le_rfl)
    (by linarith only [mul_le_mul_of_nonneg_right hk up.le])

theorem few_to_found {A B C V : Finset G} (ha : A.Nonempty) (hB : B.Nonempty)
    (hc : C.Nonempty) (hv : V.Nonempty)
    {b L a : ℝ} (sc : Scale L a) (bigA : 10^450 ≤ a) (hb : 0 < b) (pr : 999/1000 ≤ b/size B)
    (hβ : exp (-L) ≤ size A/b)
    {D Q U : Finset G} {W : ℝ → Finset G} (geo : Path D Q W (L^3))
    (nu : U.Nonempty) (subu : U ⊆ W 0) (big : size D ≤ 2*size U)
    (inc : ∀ d ∈ C, ∀ y ∈ A, d-y ∈ B)
    (pad : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ A, (x-y)+t ∈ B)
    (guard : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ C, z-(x-y) ∈ V)
    (cost : Paid (size V) (size C) (2*L))
    (few : b*avg C (sumK (mass A)) ≤ 1/2) :
    Found A Q b L := by
  have hl := sc.large
  obtain ⟨m,hm,ml,mu⟩ := ceil_cost (a:=100*L) (b:=1) (by norm_num) (by linarith)
  rw [mul_one] at ml mu
  have num : 20*L ≤ ((2*m:ℕ):ℝ) := by push_cast; linarith
  have huge : 10000 ≤ ((4*(2*m)+1:ℕ):ℝ) := by push_cast; linarith
  have upper : ((4*(2*m)+1:ℕ):ℝ) ≤ 2000*L := by push_cast; linarith
  have ev : Even (2*m) := ⟨m,by omega⟩
  have high := deficit_lift ha hB hc hv hb.le pr inc pad guard cost few
    (show 0 < 2*m by omega) num ev
  obtain ⟨P,sub,card,energy_p⟩ := sift_self nu ha hb
    (u:=109/100) (by norm_num) (show (0:ℝ) ≤ 24/25 by norm_num) (high_sift_power huge) high
  have price := seed_cost (size_nonneg _) hl hβ upper card
  have pne := size_pos.mp (price.pos (size_pos.mpr nu))
  have d : Paid (size D) (size U) 2 := Paid.by_factor (size_nonneg _) big (by norm_num)
  exact achieve (accounting sc bigA) geo ha hb hβ pne (sub.trans subu) ((d.trans price).relax (size_nonneg _)
    (by unfold budget; nlinarith only [hl])) (by linarith only [energy_p])

#print axioms few_to_found
end ShiftRoth.Pair.Optimize.Levels
