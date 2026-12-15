import AGRound
import AFLane
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {G : Type*} [AddCommGroup G] [Fintype G] {D Q U T M : Finset G}
    {B : ℝ → Finset G} {L J H s t q σ w r c k : ℝ} {F : G → ℝ}

def cost (L t q c r : ℝ) := c+10^10*L*q*t*r

structure Rules (L J H s t q σ c : ℝ) : Prop extends Block L J H t q where
  sb : 103/100 ≤ σ
  sup : s ≤ 3*L
  cap : cost L t q c t + 400*q*t^2 ≤ J

lemma Rules.inside (p : Rules L J H s t q σ c) (hr : r ≤ t) (hk : k ≤ t) :
    lane L s r+k ≤ 10*L^2 := by
  unfold lane
  have h := p.toBlock
  nlinarith only [hr,h.tl1,hk,h.lt1,mul_le_mul_of_nonneg_right p.sup h.lp.le]

lemma Rules.room (p : Rules L J H s t q σ c) (hr : r ≤ t) :
    cost L t q c r + 400*q*t^2 ≤ cost L t q c t + 400*q*t^2 := by
  have lp := p.toBlock.lp
  have pq := p.toBlock.pq
  have pt := p.toBlock.pt
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 10^10*L*q*t by positivity)]

lemma Rules.left (p : Rules L J H s t q σ c) (hr : r ≤ t) : cost L t q c r ≤ J := by
  linarith only [p.cap,p.room hr,mul_nonneg p.toBlock.pq.le (sq_nonneg t)]

structure Row (F : G → ℝ) (D T M : Finset G) (B : ℝ → Finset G)
    (L J H s t q σ c r w : ℝ) : Prop where
  pr : 0 ≤ r
  up : r ≤ t
  ta : T ⊆ B (lane L s r)
  ma : M ⊆ B (lane L s r)
  left : Paid (size D) (size T) (cost L t q c r)
  right : Paid (size D) (size M) (cost L t q c r)
  tot : Paid (size D*size D) (size T*size M) (2*J-H*r/2)
  wt : (998/1000*t-r/500)*σ ≤ t*w
  top : w ≤ σ
  fin : Fine (level F w) T M (q^2)

lemma Row.zone (old : Row F D T M B L J H s t q σ c r w)
    (geo : Path D Q B L) (p : Rules L J H s t q σ c) : Zone D Q T M := by
  intro z hz x hx y hy
  have sub : T ∪ M ⊆ B (lane L s r) := union_subset old.ta old.ma
  exact geo.encl _ (p.inside old.up p.ot) (geo.step _ 1 le_rfl _ hx _ hy _ (sub hz))

lemma advance_row (p : Rules L J H s t q σ c) (geo : Path D Q B L)
    (old : Row F D T M B L J H s t q σ c r w)
    (h : Move F Q T M L H t q w) :
    ∃ k ≥ (1:ℝ), ∃ U N w', Row F D U N B L J H s t q σ c (r+k) w' := by
  obtain ⟨k,hk,kt,U,N,u,n,x,y,z,fin⟩ := h
  have h1 := p.toBlock
  have us := geo.near old.ta u hk
  have ns := geo.near old.ma n hk
  have bound : B (lane L s (r+k)) ⊆ D := geo.encl _ (by
    rw [show lane L s (r+k) = lane L s r+k by unfold lane; ring]
    exact p.inside old.up kt)
  have total := old.tot.trans z
  have high := total.right (mul_le_mul (size_mono (us.trans bound)) (size_mono (ns.trans bound))
    (size_nonneg _) (size_nonneg _))
  have dn := size_pos.mpr geo.dn
  have up : r+k ≤ t := by
    apply le_of_mul_le_mul_left _ h1.hp
    linarith only [high.self_nonneg (mul_pos dn dn),h1.hh,h1.lb]
  have wp := (keep_threshold p.ot p.sb old.up old.wt).2
  obtain ⟨wl,wu⟩ := lose_threshold old.wt old.top (by linarith) hk kt
  refine ⟨k,hk,U,N,_,by linarith [old.pr],up,us,ns,?_,?_,?_,wl,wu,fin⟩
  · rw [show cost L t q c (r+k) = cost L t q c r+tax L q t k by unfold cost tax; ring]
    exact old.left.trans x
  · rw [show cost L t q c (r+k) = cost L t q c r+tax L q t k by unfold cost tax; ring]
    exact old.right.trans y
  · exact total.relax (mul_nonneg (size_nonneg _) (size_nonneg _)) (by linarith)

#print axioms advance_row
end ShiftRoth.Pair.Moving
