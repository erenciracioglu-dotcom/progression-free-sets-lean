import SAux
noncomputable section
namespace DropThree
open Real
variable {X : Type} {A : Scope X} {B : Family X} {F : X → Prop} {η M C : ℝ}
variable {x y z : Pair X}

def Q (η w : ℝ) := Real.exp (-w/η)
def sep (η : ℝ) := Q η 60000
def pay (η M : ℝ) (x : Pair X) :=
  4*P M (fold x.1) (fold x.2.1) + Q η (fold x.1)
def payBound (M : ℝ) := 4*pBound M + 1

lemma Qlim {w : ℝ} (he : 0 < η) (hw : 0 ≤ w) : Q η w ≤ 1 := by
  unfold Q
  rw [← Real.exp_zero]
  exact exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)

lemma Qpos (η w : ℝ) : 0 < Q η w := Real.exp_pos _
lemma sep_max (he : 0 < η) : sep η ≤ 1 := Qlim he (by norm_num)
lemma sep_min {w : ℝ} (he : 0 < η) (hw : w ≤ 60000) : sep η ≤ Q η w :=
  exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) he.le)

lemma Qstrong {w u : ℝ} (he : 0 < η) (hw : w+2*η ≤ u) :
    3*Q η u ≤ Q η w := by
  have h : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  apply le_trans (mul_le_mul_of_nonneg_right h (Qpos η u).le)
  unfold Q
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  field_simp
  linarith

lemma Qconvex {x y z : ℝ} (η : ℝ) (h : x+z=2*y) : 2*Q η y ≤ Q η x+Q η z := by
  have t (w : ℝ) : ((y-w)/η+1)*Q η y ≤ Q η w := by
    apply le_trans (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Qpos η y).le)
    unfold Q
    rw [← exp_add]
    apply le_of_eq
    congr 1
    ring
  have eq : 2*Q η y = ((y-x)/η+1)*Q η y+((y-z)/η+1)*Q η y := by
    rw [show x=2*y-z by linarith]
    ring
  rw [eq]
  exact add_le_add (t x) (t z)

lemma pay_pos (he : 0 < η) (hx : Sp η B F x) : sep η ≤ pay η M x := by
  unfold pay
  linarith [Pnonneg M (fold x.1) (fold x.2.1),sep_min he hx.area.2.le]

lemma pay_le (he : 0 < η) (hm : Ramp M η) (hx : Sp η B F x) :
    |pay η M x| ≤ payBound M := by
  have q := hx.chart
  have hs := Psmall hm.1 q
  have h : 0 ≤ pay η M x := le_trans (Qpos _ _).le (pay_pos he hx)
  rw [abs_of_nonneg h]
  unfold pay payBound
  linarith [Qlim he q.nonneg]

lemma pay_convex (hm : Ramp M η) (hx : Sp η B F x) (hy : Sp η B F y)
    (hz : Sp η B F z) (hw : Tri x.1 y.1 z.1) (ht : Tri x.2.1 y.2.1 z.2.1) :
    2*pay η M y ≤ pay η M x + pay η M z := by
  have eq := mid_of_short hw hx.area hy.area hz.area (by norm_num)
  unfold pay
  linarith [convex hm.1 hx.chart hy.chart hz.chart hw ht,Qconvex η eq]

lemma mixed (he : 0 < η) (hm : Ramp M η) (v : Valid A B)
    (hx : Sp η B F x) (hy : Sp η B F y) (hz : Hi η B z)
    (hw : Tri x.1 y.1 z.1) (ht : Tri x.2.1 y.2.1 z.2.1) :
    2*pay η M y + sep η ≤ pay η M x := by
  have h1 := hy.area
  have h2 := hz.area
  have hg := sep_max he
  rcases hx.side with lo|⟨a,b,c,d,e⟩
  · have eq := eq_cong (tri_fold hw) (by linarith) (by linarith)
    have h3 : 30000 ≤ fold y.1 := by linarith
    have h4 := split_gap (fold_trim hy.trim) hz.trim h1.2 h2.1
    have h5 : fold x.1 = x.1 := by unfold fold; split <;> linarith
    have h6 := Qstrong he (show fold x.1+2*η ≤ fold y.1 by linarith)
    have h7 : P M (fold y.1) (fold y.2.1) = 0 := by
      exact Pzero hy.chart h3
    unfold pay
    linarith [Pnonneg M (fold x.1) (fold x.2.1),sep_min he h1.2.le]
  · have hx0 := hx.row.2.1
    have hh := high_notch h2 ⟨a,b⟩ hy.chart ⟨hx0,d⟩ (v.level _ hz.state _ hz.row.1) hz.cut hw ht
    have hh' : fold x.2.1 = x.2.1 := by unfold fold; split <;> linarith
    have hn : Notch η (fold x.1) (fold x.2.1) := by
      apply notch he hx.chart (fold_trim hx.trim) c (fold_trim hx.row.1)
      · rwa [hh']
      · rwa [hh']
    have hd := notch_gap he hn hy.chart hm hh
    unfold pay
    linarith [Qpos η (fold x.1),Qlim he h1.1]

#print axioms mixed
#print axioms pay_convex
end DropThree
