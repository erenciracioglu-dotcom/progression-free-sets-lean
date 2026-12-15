import AIThin
import AIPrices
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {L D g z s R J T K v B C c r j : ℝ}

def spent (D J R r : ℝ) := 10^120*D*J + 10^120*D*J*(r/(10^16*R))
def allowed (T r : ℝ) := T/10^12-T/(10^14*r)

set_option maxRecDepth 4096
namespace Plane
variable (p : Plane L D g z s R J T)
include p

lemma first : charge (3*D) (wideCost D J) ≤ spent D J R 1 := by
  have jp := p.jp
  have dp := p.toPlan.dp
  have rp := p.rp
  unfold spent charge wideCost
  have u : 1000*(3*D)^2/(D/(10^100*J)) = 9000*10^100*D*J := by
    field_simp
    ring
  rw [u]
  linarith only [mul_pos dp jp,show 0 < 10^120*D*J*(1/(10^16*R)) by positivity]

lemma first_C : (broad D s)^2*s*1^2 ≤ 10^8*D^2 := by
  have sp := p.sp
  have dp := p.toPlan.dp
  unfold broad
  rw [div_pow,mul_pow,sq_sqrt sp.le]
  field_simp
  norm_num

lemma next_C (pr : 1 ≤ r) : width D s (r*10^16) ≤ width D s r ∧
    width D s r ^ 2 * s * (r*10^16)^2 ≤ 10^8*D^2 := by
  have sp := p.sp
  have dp := p.toPlan.dp
  have rp : 0 < r := by linarith
  unfold width
  refine ⟨div_le_div_of_nonneg_left dp.le (by positivity)
    (by linarith only [mul_pos sp rp]),?_⟩
  field_simp
  linarith only [p.toPoint.lo]

lemma next (pr : 1 ≤ r) (cap : C^2*s*r^2 ≤ 10^8*D^2) :
    spent D J R r + charge C (price D s R J r) ≤ spent D J R (r*10^16) := by
  have sp := p.sp
  have dp := p.toPlan.dp
  have rp : 0 < r := by linarith
  have up := p.rp
  have jp := p.jp
  have b : charge C (price D s R J r) ≤ 10^115*D*J*r/R := by
    unfold price charge
    field_simp
    linarith only [cap,sq_pos_of_pos dp]
  have e : 10^120*D*J*((r*10^16)/(10^16*R)) = 10^120*(D*J*r/R) := by field_simp
  have v : 10^120*D*J*(r/(10^16*R)) = 10^104*(D*J*r/R) := by field_simp
  unfold spent
  rw [v,e]
  rw [show 10^115*D*J*r/R = 10^115*(D*J*r/R) by ring] at b
  linarith only [b,show 0 < D*J*r/R by positivity]

lemma last (le : r ≤ R) : spent D J R (r*10^16) ≤ 10^121*D*J := by
  have e : r*10^16/(10^16*R) ≤ 1 :=
    (div_le_iff₀ (by linarith only [p.ro])).mpr (by linarith only [le])
  unfold spent
  linarith only [mul_le_mul_of_nonneg_left e (mul_pos p.toPlan.dp p.jp).le,
    mul_pos p.toPlan.dp p.jp]
end Plane

namespace Level
variable (p : Level L D g z s R J T K v B r j)
include p
lemma enough (a : c ≤ allowed T r) :
    c + fee j v + 10*B ≤ allowed T (r*10^16) ∧
    c + fee j v + 10*B ≤ T/10^9 := by
  have rp : 0 < r := by linarith only [p.one]
  have tp := p.tp
  have w : c + fee j v + 10*B ≤ allowed T (r*10^16) := by
    unfold allowed at a ⊢
    field_simp at a ⊢
    linarith only [a,p.budget_step,tp]
  refine ⟨w,w.trans ?_⟩
  unfold allowed
  linarith only [tp,show 0 < T/(10^14*(r*10^16)) by positivity]
end Level

#print axioms Plane.next
end ShiftRoth.Pair.Optimize.Levels
