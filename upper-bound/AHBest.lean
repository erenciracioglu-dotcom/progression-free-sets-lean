import AHMeet
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L q D z s t T K v B C c : ℝ} {W : ℝ → Finset G} {U Q X S M : Finset G}


lemma shrink (p : Plane L q D g z s T) :
    12/1000 ≤ z - 500*err D s T ∧
    exp (z-500*err D s T) ≤ exp z*(1-162*err D s T) := by
  have ei := p.maxErr
  have ep := p.ep
  refine ⟨by linarith only [p.zl,ei],?_⟩
  rw [exp_sub,div_le_iff₀ (exp_pos _),mul_assoc]
  apply le_mul_of_one_le_right (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _)
    (by linarith only [ei] : 0 ≤ 1-162*err D s T))
  linarith only [mul_le_mul_of_nonneg_left ei ep.le,ep]

lemma phi_loss (p : Plane L q D g z s T) {w : ℝ}
    (h : z-500*err D s T ≤ w) :
    phi L q z - phi L q w ≤ 1/(10^9*q) := by
  have i := (shrink p).1
  have l0 : phi L q (z-500*err D s T) ≤ phi L q w := by
    unfold phi
    apply add_le_add (log_le_log (by linarith) (by linarith))
    exact mul_le_mul_of_nonneg_left h (div_nonneg p.toPlan.qp.le p.toPlan.lp.le)
  refine (sub_le_sub_left l0 _).trans ((p.toPoint.below
    (by linarith only [p.ep]) (by linarith only [p.maxErr,p.zl]) (by linarith only [i])).trans ?_)
  rw [div_le_div_iff₀ p.sp (by linarith only [p.one])]
  linarith only [p.err_frac,mul_pos p.ep p.sp,mul_pos p.ep p.toPlan.qp]

lemma too_cheap (o : Opt A U W b L q D g z s t h P) (p : Plane L q D g z s T)
    {h' : G → ℝ} (ok : Fits A U W b L (g/2) t h' P)
    (en : exp z*(1-162*err D s T) ≤ self h' b P) : False := by
  have g0 := p.toPoint.gp
  have pos := (exp_pos _).trans_le ((shrink p).2.trans en)
  have low := (le_log_iff_exp_le pos).mpr ((shrink p).2.trans en)
  have f := phi_loss p low
  have best := o.best.wide _ _ _ _ ok
  unfold score at best
  rw [o.val,log_exp,log_div g0.ne' (by norm_num)] at best
  have e : 1/2 ≤ log 2 := by
    rw [le_log_iff_exp_le (by norm_num)]
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have d := p.toPlan.dp
  have w := p.toPlan.qp
  have a := mul_le_mul_of_nonneg_left f d.le
  field_simp at a best
  linarith only [best,mul_le_mul_of_nonneg_left a d.le,mul_le_mul_of_nonneg_left e d.le,p.toPlan.room,p.toPlan.qL,w]

lemma earn (o : Opt A U W b L q D g z s t h P) (p : Plane L q D g z s T)
    {V : Finset G} (vn : V.Nonempty)
    (en : exp z*(1-162*err D s T) ≤ self (smooth h V) b P) :
    ∃ x, 1001/1000*exp (max 1 (g/2)/100) ≤ b*smooth (mass A) V x := by
  have bp := o.best.bound.bp
  have gl := p.gl
  have bn := o.best.blend.smooth vn
  have k : 1001/1000 ≤ exp (1/1000) := by linarith only [add_one_le_exp (1/1000)]
  by_contra! no
  have up : ∀ x, b*smooth h V x ≤ 1001/1000*exp (max 1 (g/2)/100) := by
    intro x
    obtain ⟨y,hy⟩ := o.best.blend.max V x
    exact (mul_le_mul_of_nonneg_left hy bp.le).trans (no y).le
  have u : ∀ x, b*smooth h V x ≤ exp (1/1000+max 1 (g/2)/100) := by
    intro x
    rw [exp_add]
    exact (up x).trans (mul_le_mul_of_nonneg_right k (exp_pos _).le)
  have low := (shrink p).2.trans en
  by_cases e : 1 ≤ g/2
  · rw [max_eq_right e] at u
    have bd : Bound (smooth h V) b (g/2) :=
      ⟨bp,bn.nn,bn.one,fun x => (u x).trans (exp_le_exp.mpr (by linarith only [e]))⟩
    have a : 1 ≤ self (smooth h V) b P :=
      (one_le_exp_iff.mpr (by linarith only [(shrink p).1])).trans low
    exact too_cheap o p ⟨bn,bd,e,by linarith only [p.gu,gl],o.best.tn,o.best.inU,
      o.best.inW,o.best.ne,a⟩ en
  rw [max_eq_left (le_of_not_ge e)] at u
  have bd : Bound (smooth h V) b (1/1000+1/100) := ⟨bp,bn.nn,bn.one,u⟩
  have m := exp_le_exp.mp (low.trans (bd.cap o.best.ne))
  linarith only [m,(shrink p).1]

#print axioms earn
end ShiftRoth.Pair.Optimize

