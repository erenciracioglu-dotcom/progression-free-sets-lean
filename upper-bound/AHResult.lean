import AHMeet
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L q D z s t T K v B C c : ℝ} {W : ℝ → Finset G} {U Q X S M : Finset G}


def maxCost (L q g : ℝ) := 10^136*L^2*q^2*g

lemma control_total (p : Level L q D g z s T K v B) (k : K=D/100)
    (lo : D ≤ C) (h1 : C ≤ 10*D*q) (h2 : C ≤ 10*D*g) :
    charge C B + tailCost D g q K + 4*T ≤ maxCost L q g := by
  have d := p.toPlan.dp
  have gp := p.toPoint.gp
  have qp := p.toPlan.qp
  have i := one_le_mul_of_one_le_of_one_le p.gl (one_le_pow₀ (n:=2) p.one)
  have u := p.first_price k h1 h2 (d.le.trans lo)
  have eq : maxCost L q g = 10^56*D*g*q^2 := by unfold maxCost; rw [p.budget]; ring
  rw [eq]
  have q0 := mul_pos (mul_pos d gp) qp
  unfold tailCost
  linarith only [p.toPlane.ts,u,mul_le_mul_of_nonneg_left p.log_bound q0.le,
    mul_le_mul_of_nonneg_left p.one q0.le,mul_le_mul_of_nonneg_left i d.le,d,p.tp]

theorem sample (o : Opt A U W b L q D g z s t h P)
    (p : Plane L q D g z s T)
    (room : ∀ y ∈ P, ∀ x ∈ Q, ∀ a ∈ Q, y+(x-a) ∈ U ∧ y+(x-a) ∈ W (t+1))
    (zero : (0:G) ∈ Q) (lo : D ≤ C) (h1 : C ≤ 10*D*q) (h2 : C ≤ 10*D*g)
    (cost : Paid (size U) (size P) C) :
    ∃ a : G, ∃ Z ⊆ Q, Z.Nonempty ∧ Paid (size Q) (size Z) (maxCost L q g) ∧
      ∀ x ∈ Z, exp z*(1-40*err D s T) ≤
        energy (kernel h b) (translate P x) (translate P a) := by
  have init : Pack P U Q (fun _ => P) C 0 := by
    refine ⟨⟨_,zero⟩,fun _ _ => Subset.rfl,?_,fun _ _ => Paid.refl _,cost⟩
    intro x hx y hy
    simpa using (room y hy x hx 0 zero).1
  obtain ⟨v,B,l⟩ := p.init (K:=D/100) (by linarith only [p.ts,p.tp]) le_rfl
  obtain ⟨n,hn⟩ := exists_nat_gt (D/100)
  obtain ⟨X,sub,pay,Y,F,pack⟩ := run_levels o room n hn l Subset.rfl init
    (by linarith only [lo,p.toPlan.dp]) (by linarith only [l.reserve_bound])
  obtain ⟨a,_,Z,zx,zn,e,per⟩ := meet o p pack
  exact ⟨a,Z,zx.trans sub,zn,(pay.trans e).relax (size_nonneg _)
    (control_total l rfl lo h1 h2),per⟩

#print axioms sample
end ShiftRoth.Pair.Optimize

