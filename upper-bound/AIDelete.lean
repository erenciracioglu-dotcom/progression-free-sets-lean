import AIOpt
import AHQuad
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
lemma exp_small {x : ℝ} (n : 0 ≤ x) (m : x ≤ 1/2) : exp x ≤ 1+2*x := by
  apply (exp_bound_div_one_sub_of_interval n (by linarith)).trans
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith

variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t : ℝ} {W : ℝ → Finset G} {U : Finset G}

namespace Opt
variable (o : Opt A U W b L D g z s t h P)
include o

lemma pointwise {y : G} (hy : y ∈ P) :
    exp z*(1-2*s/D) ≤ avg P (fun x => kernel h b (y-x)) := by
  have m := o.pars
  have p := m.toPlan
  have d := p.dp
  have sp := m.sp
  have ps := exp_pos z
  have n := o.best.ne
  let V := P.erase y
  let f := fun i => avg P (fun x => kernel h b (i-x))
  have sizev : size V + 1 = size P := by
    unfold V size
    exact_mod_cast card_erase_add_one hy
  have e : (∑ i ∈ V, f i) + f y = size P*exp z := by
    rw [←o.val]
    unfold self energy
    rw [size_avg n]
    exact sum_erase_add _ f hy
  change _ ≤ f y
  by_cases hv : V.Nonempty
  · have pv := size_pos.mpr hv
    have hi : 1 ≤ size V := by unfold size; exact_mod_cast card_pos.mpr hv
    have c : Paid (size P) (size V) (1/size V) := by
      apply Paid.by_factor pv.le (b:=1/size V+1) _ le_rfl
      rw [add_mul,div_mul_cancel₀ _ pv.ne']
      linarith
    have r : 1/size V ≤ 1 := div_le_one_of_le₀ hi pv.le
    have pay := o.price n (erase_subset y P) c (by positivity)
      (by linarith only [mul_le_mul_of_nonneg_left r sp.le,p.room,m.sl,p.lp,mul_pos d m.zp])
    change self h b V ≤ _ at pay
    have small : 2*s*(1/size V)/D ≤ 1/2 := by
      apply (div_le_iff₀ d).mpr
      linarith only [mul_le_mul_of_nonneg_left r sp.le,p.room,m.sl,p.lp]
    have eq := mul_le_mul_of_nonneg_left (pay.trans
      (mul_le_mul_of_nonneg_left (exp_small (by positivity) small) ps.le)) pv.le
    have aux : size V * (exp z * (1 + 2 * (2*s*(1/size V)/D))) =
        size V * exp z + 4*exp z*(s/D) := by field_simp; ring
    rw [aux] at eq
    have dot := tangent h o.best.bound.bp.le V P 1
    rw [o.val] at dot
    have w := mul_le_mul_of_nonneg_left dot pv.le
    have a : size V * energy (kernel h b) V P = ∑ i ∈ V, f i := size_avg hv f
    rw [show 2*s/D=2*(s/D) by ring]
    linarith only [w,eq,e,a,congrArg (· * exp z) sizev]
  · rw [not_nonempty_iff_eq_empty.mp hv] at e sizev
    simp [size] at sizev
    rw [sum_empty,zero_add] at e
    rw [e]
    apply mul_le_mul_of_nonneg_left _ ps.le |>.trans_eq
    · rw [mul_comm]
    · unfold size
      rw [sizev]
      norm_num
      positivity

lemma every (hy : Y.Nonempty) (sub : Y ⊆ P) :
    exp z*(1-2*s/D) ≤ energy (kernel h b) Y P :=
  avg_lower hy fun _ hi => o.pointwise (sub hi)

lemma every_self (hy : Y.Nonempty) (sub : Y ⊆ P) :
    exp z*(1-4*s/D) ≤ self h b Y := by
  have e := tangent h o.best.bound.bp.le Y P 1
  rw [o.val] at e
  have a := o.every hy sub
  rw [show 4*s/D=2*(2*s/D) by ring]
  linarith only [e,a]

end Opt
#print axioms Opt.every_self
end ShiftRoth.Pair.Optimize.Levels

