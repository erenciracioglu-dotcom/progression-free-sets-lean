import AGStage
import AEVolume
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {L a q s t J H : ℝ}

def rateScale (a : ℝ) := 1000*(1+log a)
def fund (L q s : ℝ) := 10^18*L^2+10^14*L*s+10^14*L^2*log s/q
def base (L : ℝ) := 10^30*L^2
def costBound (L q s : ℝ) := 10^90*L^3*q^3*s
def width (L q s : ℝ) := √(L/(q^2*s))
def strength (L t : ℝ) := 20*base L/t

lemma rate_low (p : Scale L a) : 1000 ≤ rateScale a := by
  unfold rateScale
  linarith only [p.log_nn]

lemma rate_pos (p : Scale L a) : 0 < rateScale a := by linarith [rate_low p]

lemma rate_high (p : Scale L a) : rateScale a ≤ 3000*log a := by
  unfold rateScale
  linarith only [p.log_min]

lemma rate_linear (p : Scale L a) : rateScale a ≤ 1000*a := by
  unfold rateScale
  linarith only [log_le_sub_one_of_pos p.pos]

lemma base_large (p : Scale L a) : 100 ≤ base L := by
  unfold base
  nlinarith [p.large]

lemma log_step (hs : 1 ≤ s) : 1 ≤ 2*s*(log (s+1)-log s) := by
  have ps : 0 < s := by linarith
  have a := log_le_sub_one_of_pos (show 0 < s/(s+1) by positivity)
  rw [log_div ps.ne' (by positivity),le_sub_iff_add_le] at a
  have h := (le_div_iff₀ (by positivity : 0 < s+1)).mp a
  have b := log_le_log ps (show s ≤ s+1 by linarith)
  linarith only [h,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr b)]

lemma fund_le (p : Scale L a) (hs : 1 ≤ s) (su : s ≤ 4*L) :
    fund L (rateScale a) s ≤ base L := by
  have z : 4*L ≤ a^4 := by
    rw [show a^4=(a^2)^2 by ring,p.sq]
    nlinarith [p.large]
  have x := log_le_log (by linarith : 0 < s) (su.trans z)
  rw [log_pow] at x
  have k : log s ≤ rateScale a := by
    norm_num at x
    unfold rateScale
    linarith only [x,p.log_nn]
  have v : 10^14*L^2*log s/rateScale a ≤ 10^14*L^2 :=
    (div_le_iff₀ (rate_pos p)).mpr (mul_le_mul_of_nonneg_left k (by positivity))
  unfold fund base
  linarith only [v,mul_le_mul_of_nonneg_left su p.lp.le,sq_nonneg L]

lemma fund_direct (p : Scale L a) (hs : 1 ≤ s) :
    opening L 1 (fund L (rateScale a) s) ≤ fund L (rateScale a) (s+1) := by
  have ps : 0 < s := by linarith
  have x := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (log_le_log ps (show s ≤ s+1 by linarith)) (show 0 ≤ 10^14*L^2 by positivity)) (rate_pos p).le
  unfold opening fund
  linarith only [x,p.lp]

lemma fund_long (p : Scale L a) (hs : 1 ≤ s) (eq : t^2*q^2*s = L) (pq : 0 < q) :
    fund L q s + toll L t q ≤ fund L q (s+1) := by
  have ps : 0 < s := by linarith
  have lp := p.lp
  unfold fund toll
  apply le_of_mul_le_mul_right _ (mul_pos pq ps)
  simp only [add_mul,←mul_assoc,div_mul_cancel₀ _ pq.ne']
  linarith only [mul_le_mul_of_nonneg_left (log_step hs) (sq_nonneg L),
    congrArg (L*·) eq,sq_nonneg L,show 0 ≤ L*q*s by positivity]

end ShiftRoth.Pair.Moving
