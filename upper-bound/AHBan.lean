import AHSources
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L q D z s t T K v B C c : ℝ} {W : ℝ → Finset G} {U Q X S M : Finset G}


theorem cannot_spread (o : Opt A U W b L q D g z s t h P)
    (p : Level L q D g z s T K v B)
    (room : ∀ y ∈ P, ∀ x ∈ Q, ∀ a ∈ Q, y+(x-a) ∈ U ∧ y+(x-a) ∈ W (t+1))
    {N : G → Finset G} {a : G} (hx : X.Nonempty) (sub : X ⊆ Q)
    (ha : a ∈ X) (nh : ∀ x ∈ X, (N x).Nonempty)
    (ns : ∀ x ∈ X, N x ⊆ P) (ms : M ⊆ P)
    (price : Paid (size P) (size M) (T/10^9)) :
    Moving.spreadAvg (level (kernel h b) (exp (z-v))) X N
      (Moving.heavy X N a (exp K*size P)) M a < exp (-(2*B)) := by
  by_contra! high
  have pp := size_pos.mpr o.best.ne
  have pm := size_pos.mp (price.pos pp)
  obtain ⟨n,tiny,pow,cost⟩ := p.growth_n
  have hu := one_le_exp_iff.mpr (show 0 ≤ z-2*v by linarith only [p.vz,p.vp])
  obtain ⟨Y,ys,Z,zs,ly,lz,f⟩ := grow hx nh pm o.best.bound
    (mul_pos (exp_pos K) pp) (exp_pos (-(2*B))) (exp_pos _).le hu (exp_pos _).le
    (by linarith only [p.one] : 1 ≤ 10^20*q) tiny pow high
  rw [←exp_add,show -v+(z-2*v)=z-3*v by ring] at f
  have u : exp (z-4*v) ≤ energy (kernel h b) Y Z :=
    p.fine_mean.trans (energy_fine o.best.bound f (exp_pos _).le)
  have pay : Paid (size P) (size Z) (K/10^6) := by
    have b0 := cost16 (size_nonneg M) lz (le_refl _)
    exact (price.trans b0).relax (size_nonneg _)
      (by linarith only [p.lower,p.kp,cost,p.bp])
  have bound := o.price o.best.ne (zs.trans ms) pay
    (by linarith only [p.kp]) (by linarith only [p.upper,p.toPlan.dp])
  have cap : 2*s*(K/10^6)/D ≤ v := by
    apply (div_le_iff₀ p.toPlan.dp).mpr
    linarith only [p.ve,mul_pos p.sp p.kp]
  rw [sub_eq_add_neg,exp_add] at u
  have selfY := use_cross h o.best.bound.bp.le u
    (bound.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr cap) (exp_pos z).le))
  have large : Paid (size P) (size Y) (-(K/2)) := by
    have a1 : Paid (size P) (exp K*size P*exp (-(2*B))) (-K+2*B) := by
      rw [Paid.neg_bound,neg_add,neg_neg,exp_add]
      exact le_of_eq (by ring)
    exact (a1.trans (cost16 (by positivity) ly (le_refl _))).relax (size_nonneg _)
      (by linarith only [cost,p.kp])
  have r : ∀ y ∈ Y, y ∈ U ∧ y ∈ W (t+1) := by
    intro y hy
    obtain ⟨⟨x,w,i⟩,hi,rfl⟩ := mem_image.mp (ys hy)
    obtain ⟨i1,i2⟩ := mem_sigma.mp hi
    exact room w (ns x i1 (mem_product.mp i2).1) x (sub i1) a (sub ha)
  exact o.no_growth (by linarith only [p.huge]) p.upper p.ve
    (fun y hy => (r y hy).1) (fun y hy => (r y hy).2) large (by rw [sub_eq_add_neg,exp_add]; exact selfY)

#print axioms cannot_spread
end ShiftRoth.Pair.Optimize

