import AGLane
import AFStage
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {G : Type*} [AddCommGroup G] [Fintype G] {D Q T M A P : Finset G}
    {B : ℝ → Finset G} {L J H s t q σ w r c b : ℝ} {F : G → ℝ}

lemma Row.done (old : Row F D T M B L J H s t q σ c r w)
    (p : Rules L J H s t q σ c) (geo : Path D Q B L)
    (h : Match (level F w) Q T M (400*q*t^2) (full H t)) :
    Done F D Q (B (s*L)) σ (cost L t q c t+400*q*t^2) (full H t) := by
  obtain ⟨Y,y,R,z,n,m,i,j,Z,v,a,e,f,g⟩ := h
  have sub := geo.mono (show lane L s r ≤ s*L by unfold lane; linarith [old.up,p.toBlock.tl1])
  exact ⟨Y,y.trans (old.ta.trans sub),R,z.trans (old.ma.trans sub),n,m,
    (old.left.trans i).relax (size_nonneg _) (p.room old.up),
    (old.right.trans j).relax (size_nonneg _) (p.room old.up),
    Z,v,a,e,f,w,(keep_threshold p.ot p.sb old.up old.wt).1,g⟩

theorem run_rows (p : Rules L J H s t q σ c) (geo : Path D Q B L)
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (n : ℕ) : ∀ {r w T M}, t < r+n →
      Row (corr A b) D T M B L J H s t q σ c r w →
      Done (corr A b) D Q (B (s*L)) σ (cost L t q c t+400*q*t^2) (full H t) := by
  induction n with
  | zero =>
    intro r w T M e old
    simp only [Nat.cast_zero,add_zero] at e
    exact False.elim (e.not_ge old.up)
  | succ n ih =>
    intro r w T M e old
    have h := p.left old.up
    have hi := (keep_threshold p.ot p.sb old.up old.wt).2
    rcases round_step p.toBlock old.fin ha hb beta hi geo.q0 (old.zone geo p) geo.sym
        (old.left.relax (size_nonneg _) h) (old.right.relax (size_nonneg _) h) with next|z
    · obtain ⟨k,hk,U,N,u,st⟩ := advance_row p geo old next
      rw [Nat.cast_succ] at e
      exact ih (by linarith) st
    · exact old.done p geo z

def opening (L q c : ℝ) := c+10^10*L*q

lemma initialize_pair (hl : 1 ≤ L) (qh : 1 ≤ q) (hs : 103/100 ≤ σ)
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (hp : P.Nonempty) (price : Paid (size D) (size P) c) (en : σ ≤ energy (corr A b) P P) :
    ∃ T ⊆ P, ∃ M ⊆ P, Paid (size D) (size T) (opening L q c) ∧
      Paid (size D) (size M) (opening L q c) ∧
      Fine (level (corr A b) (998/1000*σ)) T M (q^2) := by
  obtain ⟨n,_,nl,nu⟩ := ceil_cost (b:=1) (a:=10^9*q) (by norm_num) (by linarith)
  rw [mul_one] at nl nu
  have tiny := decay_sq qh (v:=998/1000) (n:=n) (by norm_num) (by linarith)
  have u := mean_lower hp hp (corr_nn A hb.le) (by linarith : 0 ≤ σ) en n
  obtain ⟨U,us,N,ns,i,j,f⟩ := sift_fine hp hp id ha hb (by linarith : 0 < σ) (by norm_num)
    (one_le_pow₀ qh) tiny u
  rw [image_id] at f
  have v := ret_cost beta (show 1 ≤ σ by linarith) (by linarith : 0 ≤ L)
    (show (n:ℝ) ≤ 400000*(5000*q)*1 by linarith)
  have ok : 1 ≤ L*(5000*q)*1 := by linarith only [one_le_mul_of_one_le_of_one_le hl qh]
  have g := price.trans (cost_back (size_nonneg _) i v ok)
  have z := price.trans (cost_back (size_nonneg _) j v ok)
  have eq : c+1000000*L*(5000*q)*1 ≤ opening L q c := by
    unfold opening
    linarith only [ok]
  exact ⟨U,us,N,ns,g.relax (size_nonneg _) eq,z.relax (size_nonneg _) eq,f⟩

lemma begin_stage (p : Rules L J H s t q σ (opening L q c))
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (hp : P.Nonempty) (sub : P ⊆ B ((s-1)*L))
    (price : Paid (size D) (size P) c) (en : σ ≤ energy (corr A b) P P) :
    ∃ T M, Row (corr A b) D T M B L J H s t q σ (opening L q c) 0 (998/1000*σ) := by
  obtain ⟨U,us,N,ns,i,j,f⟩ := initialize_pair p.toBlock.lt1 (show 1 ≤ q by linarith [p.oq])
    p.sb ha hb beta hp price en
  have left : Paid (size D) (size U) (cost L t q (opening L q c) 0) := by simpa [cost] using i
  have right : Paid (size D) (size N) (cost L t q (opening L q c) 0) := by simpa [cost] using j
  refine ⟨U,N,le_refl _,p.toBlock.pt.le,?_,?_,left,right,?_,?_,?_,f⟩
  · simpa [lane] using us.trans sub
  · simpa [lane] using ns.trans sub
  · exact (left.prod right (size_nonneg _) (size_nonneg _)).relax
      (mul_nonneg (size_nonneg _) (size_nonneg _)) (by linarith only [p.left p.toBlock.pt.le])
  · exact le_of_eq (by ring)
  · linarith [p.sb]

def toll (L t q : ℝ) := 10^12*L*q*t^2

lemma Block.budget (p : Block L J H t q) (c : ℝ) :
    cost L t q (opening L q c) t+400*q*t^2 ≤ c+toll L t q := by
  have lp := p.lp
  have pq := p.pq
  have x : L*q ≤ L*q*t^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ p.ot)
  have y := mul_le_mul_of_nonneg_right p.lt1 (show 0 ≤ q*t^2 by positivity)
  unfold cost opening toll
  linarith only [x,y,mul_pos lp pq]

theorem one_stage (p : Rules L J H s t q σ (opening L q c)) (geo : Path D Q B L)
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (hp : P.Nonempty) (sub : P ⊆ B ((s-1)*L))
    (price : Paid (size D) (size P) c) (en : σ ≤ energy (corr A b) P P) :
    Done (corr A b) D Q (B (s*L)) σ (c+toll L t q) (full H t) := by
  obtain ⟨T,M,st⟩ := begin_stage p ha hb beta hp sub price en
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact (run_rows p geo ha hb beta n (by simpa using hn) st).relax (p.toBlock.budget c) le_rfl

#print axioms one_stage
end ShiftRoth.Pair.Moving
