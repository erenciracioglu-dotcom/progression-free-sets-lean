import TAbsorb
import TResult
noncomputable section
namespace DropFour
open Real Finset

def Claim : Prop := ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
  ∃ T : Finset ℕ, T ⊆ Icc 1 N ∧
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, ∀ r ∈ T, x+z = 2*y → y+r = 2*z → x=z) ∧
    (N:ℝ)*√(√(log N)) * exp (-(2*√(2*log (200000/113479))*√(log N))) ≤ C*T.card

theorem uniform_bound (p : Supply) : Claim := by
  obtain ⟨D,R,hD,b⟩ := p
  obtain ⟨c,hc,cm⟩ := scale_choice
  let C := fee ((loss-better)*c) c D R
  have hC : 0 < C :=
    fee_positive (mul_pos (sub_pos.mpr better_strict) hc) hc (by positivity) (by positivity)
  refine ⟨C,hC,?_⟩
  intro N hn
  let t := √(log N)
  have ht : 0 ≤ t := sqrt_nonneg _
  obtain ⟨k,s,hs,ka,kb,sa,sb⟩ := parameters D hD hc ht
  have cover := covers hn hc ka sa
  obtain ⟨T,f,pf,g⟩ := b s k hs
  obtain ⟨F,u,h,w⟩ := truncate_interval hn cover f pf
  refine ⟨F,u,h,?_⟩
  have v := cancel_size hs g w
  have hk : (k:ℝ) ≤ ↑(D*k) := by
    exact_mod_cast (Nat.le_mul_of_pos_left k hD)
  have z := absorb hc ht (Nat.cast_nonneg D) (Nat.cast_nonneg R)
    (Nat.cast_nonneg k) (Nat.cast_nonneg s) cm kb hk sb
  let a := 2*√(2*loss)*t
  change (N:ℝ)*√t * exp (-a) ≤ C*F.card
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  calc
    _ ≤ (2*exp (better*↑(D*k))*(1+8*k*(2400000000000*s)^2*R)*F.card)*√t :=
      mul_le_mul_of_nonneg_right v (sqrt_nonneg _)
    _ = √t*(2*exp (better*↑(D*k))*(1+8*k*(2400000000000*s)^2*R))*F.card := by ring
    _ ≤ C*exp a*F.card := mul_le_mul_of_nonneg_right z (by positivity)
    _ = _ := by ring

theorem progression_free : Claim := uniform_bound blocks

#print Claim
#print axioms uniform_bound
#print axioms progression_free
end DropFour
