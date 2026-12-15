import SState
noncomputable section
namespace DropThree
open Real Finset

set_option maxHeartbeats 1500000

def skyline (w : ℝ) := (min 60000 (min ((192000+19*w)/15) (min ((291000+16*w)/15) ((297600+11*w)/12))))

structure Chart (w t : ℝ) : Prop where
  nonneg : 0 ≤ w
  small : w < 60000
  base : 0 ≤ t
  upper : t < U w
  cap : U w-t ≤ 80000
  early : w < 30000 → U w-60000 ≤ t
  late : 30000 ≤ w → U w-t ≤ skyline w

def slope (h : ℝ) := (max ((50800-h)/30000) (max ((54600-h)/33000) (max ((57800-h)/36000) ((60000-h)/38400))))
def line (h w : ℝ) := h+slope h*w
def hinge (h w t : ℝ) := max (U w-t-line h w) 0
@[irreducible] def tiers := range 30001
lemma tier_iff {j : ℕ} : j ∈ tiers ↔ j < 30001 := by rw [tiers,mem_range]
lemma tier_card : tiers.card = 30001 := by rw [tiers,card_range]
def P (M w t : ℝ) : ℝ :=
  ∑ j ∈ tiers, Real.exp (M*(j:ℝ)) * hinge j w t
def pBound (M : ℝ) := 30001*(Real.exp (M*30000)*80000)

lemma bounds (h : ℝ) : 50800 ≤ h+slope h*30000 ∧
    54600 ≤ h+slope h*33000 ∧
    57800 ≤ h+slope h*36000 ∧
    60000 ≤ h+slope h*38400 := by
  have y : (max ((50800-h)/30000) (max ((54600-h)/33000) (max ((57800-h)/36000) ((60000-h)/38400)))) ≤ slope h := le_rfl
  obtain ⟨a,r⟩ := max_le_iff.mp y
  obtain ⟨b,r⟩ := max_le_iff.mp r
  obtain ⟨c,d⟩ := max_le_iff.mp r
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma up {h : ℝ} (b : h ≤ 30000) : 0 ≤ slope h := by linarith [(bounds h).1]

lemma line_start {h w : ℝ} (b : h ≤ 30000) (hw : 0 ≤ w) : h ≤ line h w := by
  unfold line
  exact le_add_of_nonneg_right (mul_nonneg (up b) hw)

lemma line_early {h w : ℝ} (a : 0 ≤ h) (hw : 0 ≤ w) (hh : w ≤ 30000) :
    (3/2)*w ≤ line h w := by
  unfold line
  nlinarith [mul_le_mul_of_nonneg_right (bounds h).1 hw,mul_nonneg a (sub_nonneg.mpr hh)]

lemma line_late {w t h : ℝ} (b : h ≤ 30000) (z : Chart w t) (hw : 30000 ≤ w) :
    U w-t ≤ line h w := by
  unfold line
  obtain ⟨a1,a2,a3,a4⟩ := bounds h
  have hr := z.late hw
  unfold skyline at hr
  obtain ⟨h4,r⟩ := le_min_iff.mp hr
  obtain ⟨h1,r⟩ := le_min_iff.mp r
  obtain ⟨h2,h3⟩ := le_min_iff.mp r
  by_cases b2 : w ≤ 33000
  · have u := mul_le_mul_of_nonneg_right a1 (sub_nonneg.mpr b2)
    have v := mul_le_mul_of_nonneg_right a2 (sub_nonneg.mpr hw)
    nlinarith only [u,v,h1]
  have l2 := le_of_not_ge b2
  by_cases b3 : w ≤ 36000
  · have u := mul_le_mul_of_nonneg_right a2 (sub_nonneg.mpr b3)
    have v := mul_le_mul_of_nonneg_right a3 (sub_nonneg.mpr l2)
    nlinarith only [u,v,h2]
  have l3 := le_of_not_ge b3
  by_cases b4 : w ≤ 38400
  · have u := mul_le_mul_of_nonneg_right a3 (sub_nonneg.mpr b4)
    have v := mul_le_mul_of_nonneg_right a4 (sub_nonneg.mpr l3)
    nlinarith only [u,v,h3]
  have l4 := le_of_not_ge b4
  nlinarith only [a4,h4,mul_le_mul_of_nonneg_left l4 (up b)]

lemma range_real {j : ℕ} (hj : j ∈ tiers) : (j:ℝ) ≤ 30000 := by
  have a := tier_iff.mp hj
  exact_mod_cast (show j ≤ 30000 by omega)

lemma Pnonneg (M w t : ℝ) : 0 ≤ P M w t := by
  apply sum_nonneg
  intro j _
  exact mul_nonneg (exp_pos _).le (le_max_right _ _)

lemma Psmall {M w t : ℝ} (m : 0 < M) (x : Chart w t) : P M w t ≤ pBound M := by
  have h : P M w t ≤ ∑ _j ∈ tiers, Real.exp (M*30000)*80000 := by
    apply sum_le_sum
    intro j hj
    have h0 := range_real hj
    have hp := line_start h0 x.nonneg
    have a : hinge j w t ≤ 80000 := by
      unfold hinge
      exact max_le (by linarith [x.cap, Nat.cast_nonneg (α:=ℝ) j]) (by norm_num)
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h0 m.le)) a
      (le_max_right _ _) (exp_pos _).le
  simpa [pBound,tier_card] using h

lemma Pzero {M w t : ℝ} (z : Chart w t) (hw : 30000 ≤ w) : P M w t = 0 := by
  apply sum_eq_zero
  intro j hj
  have h := line_late (range_real hj) z hw
  rw [hinge,max_eq_right (sub_nonpos.mpr h),mul_zero]

lemma active {M w t : ℝ} (z : Chart w t) (hp : 0 < P M w t) :
    w < 30000 ∧ t < 60000 := by
  have hw : w < 30000 := by
    by_contra! he
    rw [Pzero (M:=M) z he] at hp
    exact lt_irrefl _ hp
  refine ⟨hw,?_⟩
  by_contra! ht
  have q : P M w t = 0 := by
    apply sum_eq_zero
    intro j _
    have a := line_early (Nat.cast_nonneg (α:=ℝ) j) z.nonneg hw.le
    have b : U w-t ≤ line j w := by unfold U; linarith [z.nonneg]
    rw [hinge,max_eq_right (sub_nonpos.mpr b),mul_zero]
  linarith

lemma hinge_mid (h : ℝ) {u v w a b c : ℝ} (e : u+w=2*v) (f : a+c=2*b) :
    2*hinge h v b ≤ hinge h u a + hinge h w c := by
  have r : (U u-a-line h u)+(U w-c-line h w) = 2*(U v-b-line h v) := by
    rw [show w=2*v-u by linarith,show c=2*b-a by linarith]
    unfold U line
    ring
  unfold hinge
  rcases le_total (U v-b-line h v) 0 with g|g
  · rw [max_eq_right g]
    linarith [le_max_right (U u-a-line h u) 0,le_max_right (U w-c-line h w) 0]
  · rw [max_eq_left g]
    linarith [le_max_left (U u-a-line h u) 0,le_max_left (U w-c-line h w) 0]

theorem convex {M u v w a b c : ℝ} (_m : 0 < M)
    (x : Chart (fold u) (fold a)) (y : Chart (fold v) (fold b))
    (z : Chart (fold w) (fold c)) (hw : Tri u v w) (ht : Tri a b c) :
    2*P M (fold v) (fold b) ≤ P M (fold u) (fold a)+P M (fold w) (fold c) := by
  have he := mid_of_short hw ⟨x.nonneg,x.small⟩ ⟨y.nonneg,y.small⟩
    ⟨z.nonneg,z.small⟩ (by norm_num)
  by_cases h : 0 < P M (fold v) (fold b)
  · obtain ⟨hwv,hbb⟩ := active (M:=M) y h
    have hf : fold a+fold c = 2*fold b := by
      have ha := x.upper
      have hc := z.upper
      have hq := y.early hwv
      unfold U at ha hc hq
      exact half_real ht (by linarith [x.base,z.base]) (by linarith)
    unfold P
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (hinge_mid j he hf) (exp_pos _).le
  · linarith [Pnonneg M (fold u) (fold a),Pnonneg M (fold w) (fold c)]

#print axioms convex
end DropThree
