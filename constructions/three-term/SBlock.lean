import SRate
noncomputable section
namespace DropThree
open Finset Num

lemma overtake {a b : ℕ} (hb : 0 < b) (ha : b < a) (K : ℕ) :
    ∃ n : ℕ, b^n * K ≤ a^n := by
  have h1 : 0 < (b:ℝ) := by exact_mod_cast hb
  have h2 : 1 < (a:ℝ)/b := (one_lt_div h1).mpr (by exact_mod_cast ha)
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (K:ℝ) h2
  rw [div_pow,lt_div_iff₀ (by positivity : 0 < (b:ℝ)^n),mul_comm] at h
  exact ⟨n,by exact_mod_cast h.le⟩

lemma one_block {v : Profile} {S : Sums} (c : TrialOK v S) :
    ∃ d, 1345374000000^(d+1) ≤
      total (1/(10000000:ℝ)) d * 9999998^(d+1) := by
  let p : ℕ := 1345374000000
  let C : ℕ := 7200000000000
  obtain ⟨n,h⟩ := overtake (b:=4*p) (a:=538150*9999998) (by decide) (by decide) (C*p^3)
  have e := growth (η:=1/10000000) (by norm_num) c n
  let t := total (1/(10000000:ℝ)) (n+2)
  refine ⟨n+2,le_of_mul_le_mul_left ?_ (by positivity : 0 < 4^n*C)⟩
  change 4^n*C*p^(n+3) ≤ 4^n*C*(t*9999998^(n+3))
  calc
    _ = (4*p)^n*(C*p^3) := by rw [pow_add,mul_pow]; ring
    _ ≤ (538150*9999998)^n := h
    _ = 538150^n*9999998^n := by rw [mul_pow]
    _ ≤ (4^n*C*t)*9999998^(n+3) :=
      Nat.mul_le_mul e (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by ring

def Supply : Prop := ∃ D R : ℕ, 0 < D ∧ ∀ s k : ℕ, 0 < s →
    ∃ T : Finset ℕ, T ⊆ Icc 1 ((2400000000000*s)^(D*k)) ∧ Free3 T ∧
      (1345374000000*s)^(D*k) ≤ (1+8*k*(2400000000000*s)^2*R)*T.card

theorem supply {v : Profile} {S : Sums} (c : TrialOK v S) : Supply := by
  obtain ⟨d,h⟩ := one_block c
  obtain ⟨R,g⟩ := grid_transfer (q:=10000000) (by decide) d
  refine ⟨d+1,R,by omega,?_⟩
  intro s k hs
  obtain ⟨T,u,t,b⟩ := g s k hs
  have e : radix 10000000 s = 2400000000000*s := by unfold radix; ring
  have a : copies 10000000 s = 9999998*s := rfl
  rw [e,← pow_mul] at u
  rw [e,a] at b
  refine ⟨T,u,t,le_trans ?_ b⟩
  rw [pow_mul,mul_pow 1345374000000,mul_pow 9999998,← mul_assoc]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _

#print axioms supply
end DropThree

