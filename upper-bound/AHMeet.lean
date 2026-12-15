import AHOverlap
import AHRun
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L q D z s t T K v B C c : ℝ} {W : ℝ → Finset G} {U Q X S M : Finset G}


def err (D s T : ℝ) := s*T/D
namespace Plane
variable (p : Plane L q D g z s T)
include p
lemma ep : 0 < err D s T := div_pos (mul_pos p.sp p.tp) p.toPlan.dp

lemma err_frac : 10^13*err D s T*(s+q) = s := by
  unfold err
  rw [show 10^13*(s*T/D)*(s+q)=s*(10^13*T*(s+q))/D by ring,p.stop,mul_div_cancel_right₀ _ p.toPlan.dp.ne']

lemma maxErr : err D s T ≤ 1/10^13 := by
  apply le_of_mul_le_mul_right _ p.sp
  linarith only [p.err_frac,mul_pos p.ep p.toPlan.qp]

lemma minErr : 1 ≤ 10^15*q*err D s T := by
  apply le_of_mul_le_mul_right _ p.sp
  linarith only [p.err_frac,mul_le_mul_of_nonneg_right p.toPoint.lo
    (mul_pos p.toPlan.qp p.ep).le,
    mul_le_mul_of_nonneg_right p.one (mul_pos p.sp p.ep).le,p.sp]

lemma te : s/D ≤ err D s T := by
  unfold err
  apply div_le_div_of_nonneg_right _ p.toPlan.dp.le
  exact le_mul_of_one_le_right p.sp.le (by linarith only [p.tall,p.toPlan.large])

end Plane

theorem close (o : Opt A U W b L q D g z s t h P)
    (p : Plane L q D g z s T)
    {x : G} (sub : Y ⊆ translate P x) (n : Y.Nonempty)
    (price : Paid (size P) (size Y) (4*T)) :
    exp z*(1-2*err D s T) ≤ energy (kernel h b) Y (translate P x) ∧
      self h b Y ≤ exp z*(1+16*err D s T) := by
  have a : (translate Y (-x)).Nonempty := size_pos.mp (by rw [size_translate]; exact size_pos.mpr n)
  have b1 := o.every a (move_back sub)
  have e : energy (kernel h b) (translate Y (-x)) P = energy (kernel h b) Y (translate P x) := by
    unfold energy
    rw [avg_move]
    apply avg_congr
    intro u _
    rw [avg_move]
    apply avg_congr
    intro i _
    rw [show -x+u-i=u-(x+i) by abel]
  rw [e] at b1
  constructor
  · rw [show 2*s/D=2*(s/D) by ring] at b1
    exact (mul_le_mul_of_nonneg_left (by linarith only [p.te]) (exp_pos z).le).trans b1
  have c := o.price o.best.ne (move_back sub) (a:=4*T) (by rw [size_translate]; exact price)
    (by linarith only [p.tp]) (by linarith only [p.ts,p.tp])
  unfold self at c ⊢
  rw [energy_move,show 2*s*(4*T)/D=8*err D s T by unfold err; ring] at c
  exact c.trans (mul_le_mul_of_nonneg_left
    ((exp_small (by linarith only [p.ep]) (by linarith only [p.maxErr])).trans_eq (by ring)) (exp_pos z).le)

theorem meet (o : Opt A U W b L q D g z s t h P)
    (p : Plane L q D g z s T) {F : G → Finset G}
    (pack : Pack P Y X F T (T/10^9)) :
    ∃ a ∈ X, ∃ Z ⊆ X, Z.Nonempty ∧ Paid (size X) (size Z) (4*T) ∧
      ∀ x ∈ Z, exp z*(1-40*err D s T) ≤
        energy (kernel h b) (translate P x) (translate P a) := by
  let S := fun x => translate (F x) x
  have cov : ∀ x ∈ X, S x ⊆ Y := by
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [add_comm]
    exact pack.cover x hx z hz
  have sub : ∀ x ∈ X, S x ⊆ translate P x :=
    fun x hx => image_mono _ (pack.inside x hx)
  have pn := size_pos.mpr o.best.ne
  obtain ⟨a,ha,Z,zx,zn,cost,row⟩ := overlaps pack.ne S cov (p:=size P) (K:=T)
    (fun x hx => by unfold S; rw [size_translate]; exact
      (pack.count x hx).relax (size_nonneg _) (by linarith only [p.tp]))
    (fun x hx => by unfold S; rw [size_translate]; exact size_mono (pack.inside x hx))
    (by linarith only [p.tall,p.toPlan.large]) pn pack.bound
  refine ⟨a,ha,Z,zx,zn,cost,?_⟩
  intro x hx
  have i := size_pos.mp ((row x hx).pos pn)
  have j := close o p (inter_subset_left.trans (sub x (zx hx))) i (row x hx)
  have l := close o p (inter_subset_right.trans (sub a ha)) i (row x hx)
  have m := cross h o.best.bound.bp.le (translate P x) (translate P a) (S x ∩ S a)
  have e (r : G) : self h b (translate P r) = exp z :=
    (energy_move _ _ _).trans o.val
  rw [e,e] at m
  linarith only [m,j.1,j.2,l.1]

#print axioms meet
end ShiftRoth.Pair.Optimize

