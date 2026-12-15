import AFStage
import AEBudget
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical


variable {L a s t J H σ c : ℝ}

structure Sixth (L a : ℝ) : Prop where
  big : 10 ≤ a
  pow : a^6 = L

lemma Sixth.ap (p : Sixth L a) : 0 < a := by linarith [p.big]
lemma Sixth.scale (p : Sixth L a) : Scale L (a^3) := by
  have e : a ≤ a^3 := by simpa using pow_le_pow_right₀ (by linarith [p.big] : 1 ≤ a)
                          (by decide : 1 ≤ 3)
  exact ⟨p.big.trans e,by rw [←p.pow]; ring⟩

def fund (L s : ℝ) := 10^18*L^2+10^14*L*s+10^14*L^2*(1-1/√s)
def width (a s : ℝ) := max 1 (a/√(√s))
def base (L : ℝ) := 10^30*L^2
def strength (L t : ℝ) := 20*base L/t^2

lemma radical {u v : ℝ} (h : 1 ≤ u) (l : 0 ≤ v) (e : v^2 = u^2+1) :
    1/u^3 ≤ 8*(1/u-1/v) := by
  have p : 0 < u := by linarith
  have q : 0 < v := by nlinarith
  have r : v ≤ 2*u := by nlinarith
  have m : v*(u+v) ≤ 8*u^2 := by
    nlinarith [mul_le_mul_of_nonneg_left r p.le,sq_nonneg u]
  have w : (v-u)*(v+u) = 1 := by nlinarith
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < v+u by positivity)
  linarith only [m,congrArg (u^2*·) w]

lemma fund_up (p : Sixth L a) (hs : 1 ≤ s) (ht : t^6 ≤ 1+L/(√s)^3) :
    fund L s + toll L t ≤ fund L (s+1) := by
  have sp : 0 ≤ s := by linarith
  have u : 1 ≤ √s := Real.one_le_sqrt.mpr hs
  have v := radical u (sqrt_nonneg (s+1)) (by rw [sq_sqrt (by positivity),sq_sqrt sp])
  have a1 : t^6 ≤ 1+L*(8*(1/√s-1/√(s+1))) := calc
    _ ≤ _ := ht
    _ = 1+L*(1/(√s)^3) := by ring
    _ ≤ _ := by gcongr; exact p.scale.lp.le
  have lp := p.scale.lp
  unfold fund toll
  linarith only [mul_le_mul_of_nonneg_left a1 lp.le, lp,
    mul_le_mul_of_nonneg_left (show 0 ≤ 1/√s-1/√(s+1) by
      linarith only [v,show 0 ≤ 1/(√s)^3 by positivity]) (sq_nonneg L)]

lemma fund_le (p : Sixth L a) (hs : s ≤ 4*L) : fund L s ≤ base L := by
  unfold fund base
  linarith only [mul_le_mul_of_nonneg_left hs p.scale.lp.le,sq_nonneg L,
    mul_nonneg (sq_nonneg L) (show 0 ≤ 1/√s by positivity)]

lemma width_range (p : Sixth L a) (hs : 1 ≤ s) :
    1 ≤ width a s ∧ (width a s)^6 ≤ L ∧ (width a s)^6 ≤ 1+L/(√s)^3 ∧
      a^4 ≤ (width a s)^4*s := by
  have ap := p.ap
  have sp : 0 < s := by linarith
  have u : 1 ≤ √s := Real.one_le_sqrt.mpr hs
  have v : 1 ≤ √(√s) := Real.one_le_sqrt.mpr u
  have d : (√(√s))^4 = s := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt sp.le]
  have i : (√(√s))^6 = (√s)^3 := by
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,sq_sqrt (sqrt_nonneg _)]
  have m : 1 ≤ width a s := le_max_left _ _
  have b : width a s ≤ a := max_le (by linarith [p.big]) (div_le_self ap.le v)
  have h : a^4 ≤ (width a s)^4*s := by
    have z := pow_le_pow_left₀ (by positivity : 0 ≤ a/√(√s))
      (show a/√(√s) ≤ width a s from le_max_right _ _) 4
    rw [div_pow,d] at z
    exact (div_le_iff₀ sp).mp z
  refine ⟨m,(pow_le_pow_left₀ (by linarith) b _).trans_eq p.pow,?_,h⟩
  unfold width
  rcases le_total (a/√(√s)) 1 with y|y
  · rw [max_eq_left y,one_pow]
    exact le_add_of_nonneg_right (div_nonneg p.scale.lp.le (by positivity))
  · rw [max_eq_right y,div_pow,p.pow,i]
    linarith

lemma block (p : Sixth L a) (hs : 1 ≤ s) :
    Block L (base L) (strength L (width a s)) (width a s) := by
  obtain ⟨x,y,_⟩ := width_range p hs
  have tp : 0 < width a s := by linarith
  exact ⟨x,y,rfl,div_mul_cancel₀ _ (by positivity)⟩

lemma Block.open_cap (p : Block L J H t) (h : c+toll L t ≤ J) :
    cost L t (opening L t c) (t^2)+40000*t^4 ≤ J := by
  have a : t^4 ≤ L*t^6 := (pow_le_pow_right₀ p.ot (by decide : 4 ≤ 6)).trans
    (le_mul_of_one_le_left (by positivity) p.lt1)
  have d : t ≤ t^6 := by simpa using pow_le_pow_right₀ p.ot (by decide : 1 ≤ 6)
  unfold cost opening
  unfold toll at h
  linarith only [a,h,mul_le_mul_of_nonneg_left d p.lp.le,show 0 ≤ t^4 by positivity]

lemma rules (p : Sixth L a) (hs : 1 ≤ s) (up : s ≤ 3*L) (hi : High s σ) :
    Rules L (base L) (strength L (width a s)) s (width a s) σ
      (opening L (width a s) (fund L s)) := by
  have b := block p hs
  exact ⟨b,hi.min hs,up,b.open_cap ((fund_up p hs (width_range p hs).2.2.1).trans
    (fund_le p (by linarith [p.scale.large])))⟩

lemma Block.full_le (b : Block L J H t) (p : Sixth L a) (h : a^4 ≤ t^4*s) :
    full H ≤ 10^95*a^20*s := by
  have tp := b.pt
  apply le_of_mul_le_mul_right _ (show 0 < t^4 by positivity)
  have z := congrArg (· ^ (2:ℕ)) b.hh
  rw [b.eq,←p.pow] at z
  unfold full
  linarith only [z,mul_le_mul_of_nonneg_left h (show 0 ≤ a^20 by positivity),
    show 0 ≤ a^24 by positivity]

#print axioms rules
end ShiftRoth.Pair
