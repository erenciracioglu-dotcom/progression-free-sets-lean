import AIResult
import AGControl
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t T K v B C c : ℝ} {W : ℝ → Finset G} {U Q X S M : Finset G}


theorem achieve (pl : Plan L D)
    (geo : Path U Q W (L^3))
    (ha : A.Nonempty) (hb : 0 < b) (hβ : exp (-L) ≤ size A/b)
    (pn : P.Nonempty) (sub : P ⊆ W 0)
    (price : Paid (size U) (size P) (D/1000))
    (high : 103/100 ≤ energy (corr A b) P P) : Found A Q b L := by
  have ly := pl.large
  have lp := pl.lp
  have room0 : 0 ≤ 10*(L^3)^2 := by positivity
  have cap : Bound (mass A) b L := by
    refine ⟨hb,mass_nn A,mass_one ha,fun x => ?_⟩
    have i := (le_div_iff₀ hb).mp hβ
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at i
    exact (mul_le_mul_of_nonneg_left (mass_le A x) hb.le).trans (by
      rw [←mul_div_assoc,mul_one]; exact (div_le_iff₀ (size_pos.mpr ha)).mpr i)
  have ht : 103/100 ≤ self (mass A) b P := high
  have seed : Fits A U W b L L 0 (mass A) P :=
    ⟨Blend.start ha,cap,by linarith,le_rfl,le_rfl,sub.trans (geo.encl _ room0),sub,pn,
      by linarith only [ht]⟩
  obtain ⟨g,t,h,Y,u⟩ := best_exists pl seed
  obtain ⟨low,th,pay⟩ := start_best pl u seed price ht
  let z := log (self h b Y)
  have zp : 0 < 1+z := by unfold z; linarith only [low]
  let s := 1 / (1/(1+z)^2+1/g)
  have e : 0 < 1/(1+z)^2+1/g := add_pos (one_div_pos.mpr (sq_pos_of_pos zp)) (one_div_pos.mpr (by linarith only [u.gl]))
  have p : Point L D g z s := ⟨pl,u.gl,u.gu,low,u.toFits.level.2,
    one_div_pos.mpr e,one_div_mul_cancel e.ne'⟩
  have o : Opt A U W b L D g z s t h Y :=
    ⟨u,p,(exp_log (by linarith only [u.high] : 0 < self h b Y)).symm⟩
  have tmax : t+1 ≤ 10*(L^3)^2 := by
    rw [pl.budget] at th
    have x := ly.trans (le_self_pow₀ (by linarith only [ly] : 1 ≤ L) (by decide : 4 ≠ 0))
    linarith only [th,mul_le_mul_of_nonneg_right x (sq_nonneg L),one_le_pow₀ (n:=2)
      (show 1 ≤ L by linarith only [ly])]
  have room : ∀ y ∈ Y, ∀ x ∈ Q, ∀ a ∈ Q, y+(x-a) ∈ U ∧ y+(x-a) ∈ W (t+1) := by
    intro y hy x hx a ha'
    have j := geo.step _ 1 le_rfl x hx a ha' y (u.inW hy)
    exact ⟨geo.encl _ tmax j,j⟩
  exact sample o room geo.q0 pay

#print axioms achieve
end ShiftRoth.Pair.Optimize.Levels
