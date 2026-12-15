import AICatch
import AIBan
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}


theorem one (o : Opt A U W b L D g z s t h P)
    (p : Level L D g z s R J T K v B r j) (ev : Eligible h P b z r V)
    (bh : Bound (smooth h V) b j)
    (room : ∀ y ∈ P, ∀ x ∈ Q, ∀ a ∈ Q, y+(x-a) ∈ U ∧ y+(x-a) ∈ W (t+1))
    {N : G → Finset G} (xq : X ⊆ Q)
    (u : Pack P Y X N C c)
    (ck : K ≤ C) (cl : c + fee j v + 10*B ≤ T/10^9) :
    ∃ Z ⊆ X, Paid (size X) (size Z) (charge C B) ∧
      ∃ Y' N', Pack P Y' Z N' K (c + fee j v + 10*B) := by
  have pn := o.best.ne
  have pp := size_pos.mpr pn
  have small : c ≤ T/10^9 := by linarith only [cl,p.bp,p.fee_pos]
  have r := fun x hx => get_rows o p ev bh (size_pos.mp ((u.count x hx).pos pp)) (u.inside x hx)
    ((u.count x hx).relax (size_nonneg _) small)
  choose! J subJ M m nj nm price1 price2 tests using r
  have pack : Pack P Y X J C (c+fee j v) :=
    ⟨u.ne,fun x hx => (subJ x hx).trans (u.inside x hx),
      fun x hx y hy => u.cover x hx y (subJ x hx hy),
      fun x hx => (u.count x hx).trans (price1 x hx), u.bound⟩
  have e : c+fee j v ≤ T/10^9 := by linarith only [cl,p.bp]
  have a : c+fee j v ≤ C := by linarith only [e,p.lower,ck,p.kp]
  obtain ⟨R,rx,a,ha,cost,hit⟩ := narrow_shifts (M:=M) p pn pack ck a
    (fun x hx y hy => u.cover x hx y (m x hx hy))
    (fun x hx => (u.count x hx).trans (price2 x hx)) tests
  have rn : R.Nonempty := ⟨a,ha⟩
  have jn := fun x hx => nj x (rx hx)
  have ma : M a ⊆ P := (m a (rx ha)).trans (u.inside a (rx ha))
  let V := Moving.heavy R J a (exp K * size P)
  have lo := cannot_spread o p ev bh room rn (rx.trans xq) ha jn
    (fun x hx => pack.inside x (rx hx)) ma
    (((u.count a (rx ha)).trans (price2 a (rx ha))).relax (size_nonneg _) e)
  obtain ⟨Z,zr,zn,pay,small⟩ := catch_rows rn jn (nm a (rx ha))
    (by linarith only [p.bign] : 10 ≤ B) hit lo
  let F := fun x => (J x).filter (fun y => y+(x-a) ∈ V)
  refine ⟨Z,zr.trans rx,(cost.trans pay).relax (size_nonneg _) (by linarith),
    translate V a,F,zn,?_,?_,?_,?_⟩
  · intro x hx
    exact (filter_subset _ _).trans (pack.inside x (rx (zr hx)))
  · intro x hx y hy
    rw [translate_mem]
    have r : y+(x-a) ∈ V := (mem_filter.mp hy).2
    convert r using 2
    abel
  · intro x hx
    exact ((pack.count x (rx (zr hx))).trans (small x hx)).relax
      (size_nonneg _) (by linarith only [p.bp])
  · rw [size_translate]
    exact Moving.heavy_bound rn jn a (mul_nonneg (exp_pos _).le pp.le)

#print axioms one
end ShiftRoth.Pair.Optimize.Levels

