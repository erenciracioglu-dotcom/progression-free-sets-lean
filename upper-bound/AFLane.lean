import AFRound
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical


variable {G : Type*} [AddCommGroup G] [Fintype G] {D Q U T M : Finset G}
    {B : ℝ → Finset G} {L J H s t σ w r c k : ℝ} {F : G → ℝ}

structure Path (D Q : Finset G) (B : ℝ → Finset G) (L : ℝ) : Prop where
  dn : D.Nonempty
  q0 : (0:G) ∈ Q
  sym : Sym Q
  mono : Monotone B
  encl : ∀ r : ℝ, r ≤ 10*L^2 → B r ⊆ D
  step : ∀ r k : ℝ, 1 ≤ k → ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ B r, z+(x-y) ∈ B (r+k)

def lane (L s r : ℝ) := (s-1)*L+r
def cost (L t c r : ℝ) := c+10^9*L*t^4*r

structure Rules (L J H s t σ c : ℝ) : Prop extends Block L J H t where
  sb : 103/100 ≤ σ
  sup : s ≤ 3*L
  cap : cost L t c (t^2) + 40000*t^4 ≤ J

lemma Block.tl2 (p : Block L J H t) : t^2 ≤ L :=
  (pow_le_pow_right₀ p.ot (by decide : 2 ≤ 6)).trans p.tl

lemma Block.tl1 (p : Block L J H t) : t ≤ L := by
  nlinarith [p.ot,p.tl2]

lemma Rules.inside (p : Rules L J H s t σ c) (hr : r ≤ t^2) (hk : k ≤ t) :
    lane L s r+k ≤ 10*L^2 := by
  unfold lane
  have h := p.toBlock
  nlinarith only [hr,h.tl2,h.tl1,hk,h.lt1,mul_le_mul_of_nonneg_right p.sup h.lp.le]

lemma Rules.room (p : Rules L J H s t σ c) (hr : r ≤ t^2) :
    cost L t c r + 40000*t^4 ≤ cost L t c (t^2) + 40000*t^4 := by
  have lp := p.toBlock.lp
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 10^9*L*t^4 by positivity)]

lemma Rules.left (p : Rules L J H s t σ c) (hr : r ≤ t^2) : cost L t c r ≤ J := by
  linarith only [p.cap,p.room hr,show 0 ≤ t^4 by positivity]

structure Row (F : G → ℝ) (D T M : Finset G) (B : ℝ → Finset G)
    (L J H s t σ c r w : ℝ) : Prop where
  pr : 0 ≤ r
  up : r ≤ t^2
  ta : T ⊆ B (lane L s r)
  ma : M ⊆ B (lane L s r)
  left : Paid (size D) (size T) (cost L t c r)
  right : Paid (size D) (size M) (cost L t c r)
  tot : Paid (size D*size D) (size T*size M) (2*J-H*r/2)
  wt : (998/1000*t^2-r/500)*σ ≤ t^2*w
  top : w ≤ σ
  fin : Fine (level F w) T M t

omit [Fintype G] in
lemma Path.near (geo : Path D Q B L) (a : T ⊆ B (lane L s r)) (h : Nearby Q T U)
    (hk : 1 ≤ k) : U ⊆ B (lane L s (r+k)) := by
  intro z hz
  obtain ⟨i,hi,x,hx,y,hy,rfl⟩ := h _ hz
  rw [show lane L s (r+k) = lane L s r+k by unfold lane; ring]
  exact geo.step _ _ hk _ hx _ hy _ (a hi)

lemma Row.zone (old : Row F D T M B L J H s t σ c r w)
    (geo : Path D Q B L) (p : Rules L J H s t σ c) : Zone D Q T M := by
  intro z hz x hx y hy
  have sub : T ∪ M ⊆ B (lane L s r) := union_subset old.ta old.ma
  exact geo.encl _ (p.inside old.up p.ot) (geo.step _ 1 le_rfl _ hx _ hy _ (sub hz))

lemma advance_row (p : Rules L J H s t σ c) (geo : Path D Q B L)
    (old : Row F D T M B L J H s t σ c r w)
    (h : Move F Q T M L H t w) :
    ∃ k ≥ (1:ℝ), ∃ U N w', Row F D U N B L J H s t σ c (r+k) w' := by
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
  have up : r+k ≤ t^2 := by
    apply le_of_mul_le_mul_left _ h1.hp
    linarith only [high.self_nonneg (mul_pos dn dn),h1.hh,h1.lb]
  have wp := (keep_threshold (one_le_pow₀ p.ot) p.sb old.up old.wt).2
  obtain ⟨wl,wu⟩ := lose_threshold old.wt old.top (by linarith) hk (by nlinarith [p.ot])
  refine ⟨k,hk,U,N,_,by linarith [old.pr],up,us,ns,?_,?_,?_,wl,wu,fin⟩
  · rw [show cost L t c (r+k) = cost L t c r+tax L t k by unfold cost tax; ring]
    exact old.left.trans x
  · rw [show cost L t c (r+k) = cost L t c r+tax L t k by unfold cost tax; ring]
    exact old.right.trans y
  · exact total.relax (mul_nonneg (size_nonneg _) (size_nonneg _)) (by linarith)

#print axioms advance_row
end ShiftRoth.Pair
