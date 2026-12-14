import AEStage
noncomputable section
namespace ShiftRoth
open Real

/-- Parameters kept for a single density increment. -/
def budget (L s : ℝ) := 10^14 * L^2 + 10^8*L*s + 10^8*L^2*(1-1/s)
def largeJ (L : ℝ) := 10^20*L^2
def stepR (a s : ℝ) := 1 + a/s
def stepH (L a s : ℝ) := 20*largeJ L / stepR a s

structure Scale (L a : ℝ) : Prop where
  big : 10 ≤ a
  sq : a^2 = L

def High (s σ : ℝ) := 103/100 * exp ((s-1)/2) ≤ σ

variable {a L s σ : ℝ}
lemma Scale.large (p : Scale L a) : 100 ≤ L := by nlinarith [p.sq,p.big]
lemma Scale.pos (p : Scale L a) : 0 < a := by linarith [p.big]
lemma Scale.lp (p : Scale L a) : 0 < L := by linarith [p.large]

lemma High.start (h : 103/100 ≤ σ) : High 1 σ := by simpa [High] using h
lemma High.min (h : High s σ) (hs : 1 ≤ s) : 103/100 ≤ σ := by
  apply le_trans _ h
  exact le_mul_of_one_le_right (by norm_num) (one_le_exp_iff.mpr (by linarith))
lemma High.next (h : High s σ) {z : ℝ} (hz : 2*σ ≤ z) : High (s+1) z := by
  have p : exp (1/2) ≤ 2 := by
    apply le_trans (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    norm_num
  have v := mul_le_mul_of_nonneg_left p (exp_pos ((s-1)/2)).le
  unfold High at *
  rw [show (s+1-1)/2 = (s-1)/2+1/2 by ring,exp_add]
  linarith

lemma High.gain (h : High s σ) (hs : 1 ≤ s) : exp (s/100) ≤ 99/100*σ := by
  have p : exp (1/100) ≤ 99/100 * (103/100) := by
    apply le_trans (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num))
    norm_num
  rw [show s/100 = 1/100+(s-1)/100 by ring,exp_add]
  have b : exp ((s-1)/100) ≤ exp ((s-1)/2) := exp_le_exp.mpr (by linarith)
  have v := mul_le_mul p b (exp_pos _).le (by norm_num)
  unfold High at h
  linarith

lemma High.cap (h : High s σ) (hl : 1 ≤ L) (bound : σ ≤ exp L) : s ≤ 3*L := by
  have p : exp ((s-1)/2) ≤ exp L :=
    (le_mul_of_one_le_left (exp_pos _).le (show (1:ℝ) ≤ 103/100 by norm_num)).trans
      (le_trans h bound)
  linarith [exp_le_exp.mp p]

lemma step_range (p : Scale L a) (hs : 1 ≤ s) :
    1 ≤ stepR a s ∧ stepR a s ≤ L ∧ (stepR a s)^2 ≤ 4*L := by
  have lo : 0 ≤ a/s := div_nonneg p.pos.le (by linarith)
  have hi := div_le_self p.pos.le hs
  unfold stepR
  have z := p.big
  have e := p.sq
  refine ⟨by linarith, by nlinarith,?_⟩
  nlinarith [pow_le_pow_left₀ (show 0 ≤ 1+a/s by linarith)
    (show 1+a/s ≤ 2*a by linarith) 2]

lemma budget_up (p : Scale L a) (hs : 1 ≤ s) :
    budget L s + 300000*L + 1000000*L*(stepR a s)^2 ≤ budget L (s+1) := by
  have sp : 0 < s := by linarith
  have lp := p.lp
  have r : (stepR a s)^2 ≤ 2+2*L/s^2 := by
    unfold stepR
    rw [←p.sq,mul_div_assoc,←div_pow]
    nlinarith [sq_nonneg (1-a/s)]
  have z : 1/(2*s^2) ≤ 1/s - 1/(s+1) := by
    field_simp
    nlinarith
  have v := mul_le_mul_of_nonneg_left z (sq_nonneg L)
  have u := mul_le_mul_of_nonneg_left r lp.le
  unfold budget
  have pos : 0 ≤ L^2/s^2 := by positivity
  have v' : L^2/s^2/2 ≤ L^2*(1/s-1/(s+1)) := by convert v using 1; ring
  have u' : L*(stepR a s)^2 ≤ 2*L+2*(L^2/s^2) := by convert u using 1; ring
  linarith only [v',u',pos,lp]

lemma budget_bound (p : Scale L a) (hs : 1 ≤ s) (hs' : s ≤ 4*L) :
    budget L s ≤ largeJ L := by
  have sp : 0 < s := by linarith
  unfold budget largeJ
  have l := mul_le_mul_of_nonneg_left hs' p.lp.le
  have v : 0 ≤ L^2*(1/s) := by positivity
  linarith only [l,v,sq_nonneg L]

theorem make_stage (p : Scale L a) (hs : 1 ≤ s) (hs' : s ≤ 3*L) (h : High s σ) :
    StageSize L (largeJ L) (stepH L a s) (stepR a s) σ (budget L s + 300000*L) := by
  obtain ⟨hr,rl,r2⟩ := step_range p hs
  have l := p.large
  have sq : 100*L ≤ L^2 := by nlinarith
  have eq : stepH L a s * stepR a s = 20*largeJ L := by
    rw [stepH,div_mul_cancel₀ _ (by linarith)]
  have pos : 0 < stepR a s := by linarith
  refine ⟨⟨?_,hr,?_,?_,eq⟩,h.min hs,rl,?_,?_⟩
  · unfold largeJ
    linarith
  · unfold largeJ
    linarith
  · apply le_of_mul_le_mul_right _ pos
    rw [eq]
    unfold largeJ
    linarith
  · apply le_of_mul_le_mul_right _ pos
    rw [eq]
    unfold largeJ
    linarith [mul_le_mul_of_nonneg_left r2 p.lp.le]
  · exact (budget_up p hs).trans (budget_bound p (by linarith) (by linarith))

lemma terminal_cost (p : Scale L a) (hs : 1 ≤ s) :
    10^20 * largeJ L * stepH L a s ≤ 10^63 * a^7 * s := by
  unfold stepH largeJ
  have u : 0 < stepR a s := by linarith [(step_range p hs).1]
  rw [←mul_div_assoc]
  apply (div_le_iff₀ u).mpr
  have v : s*stepR a s = s+a := by
    unfold stepR
    rw [mul_add,mul_one,mul_div_cancel₀ _ (by linarith)]
  rw [mul_assoc (10^63*a^7),v,←p.sq]
  have ap := p.pos
  have sp : 0 < s := by linarith
  linarith only [show 0 < a^7*s by positivity,show 0 < a^8 by positivity]

end ShiftRoth
