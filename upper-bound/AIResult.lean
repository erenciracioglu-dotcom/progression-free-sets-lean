import AIRun
import AIEarn
import AICap
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}

def maxCost (L g : ℝ) := 10^490*L^2*g

def Found (A Q : Finset G) (b L : ℝ) :=
  ∃ g e, 1 ≤ g ∧ g ≤ L ∧ 0 < e ∧ 1 ≤ 10^13*L*e ∧
    ∃ Z ⊆ Q, Z.Nonempty ∧ Paid (size Q) (size Z) (maxCost L g) ∧
      ∀ V : Finset G, V.Nonempty → Accurate Z V e →
        ∃ x, 1001/1000*exp (max 1 (g/2)/100) ≤ b*smooth (mass A) V x

lemma total (p : Plane L D g z s R (10^64*j) T) (jl : 1 ≤ j) :
    10^121*D*(10^64*j)+4*T ≤ maxCost L j := by
  unfold maxCost
  have h := mul_le_mul_of_nonneg_right p.budget.le (show 0 ≤ j by linarith)
  linarith only [h,p.ts,p.tp,mul_le_mul_of_nonneg_left jl p.toPlan.dp.le]

theorem sample (o : Opt A U W b L D g z s t h P) (room : Room P U Q W t)
    (zero : (0:G) ∈ Q) (cost : Paid (size U) (size P) (3*D)) : Found A Q b L := by
  have c := fun i => exists_choice o (idx_one i)
  choose f a jl using c
  obtain ⟨n,power,rate⟩ :=
    stopping f (fun i => (a i).jl) jl (choice_cap o (idx_one 0) (a 0) (jl 0))
  have u := (a n).jl
  obtain ⟨T,p⟩ := plane o.pars (idx_one (n+1))
    (by linarith only [u] : 0 < 10^64*f n) (by linarith only [jl n]) power
  obtain ⟨X,sub,pay,Y,F,pack⟩ := run_levels o p room rfl f a jl rate zero cost
  obtain ⟨x,_,Z,zx,zn,e,per⟩ := meet o p pack
  have sig := signal h o.best.bound.bp.le zn o.val per
  exact ⟨f n,_,u,jl n,p.ep,p.minErr,Z,zx.trans sub,zn,
    (pay.trans e).relax (size_nonneg _) (total p u),fun _ vn acc =>
      earn o p rfl (a n) vn (retain zn o.best.bound.bp.le p.ep.le acc o.val sig)⟩

#print axioms sample
end ShiftRoth.Pair.Optimize.Levels
