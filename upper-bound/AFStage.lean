import AFLane
import AEWindows
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical


variable {G : Type*} [AddCommGroup G] [Fintype G] {D Q T M A P : Finset G}
    {B : ℝ → Finset G} {L J H s t σ w r c b : ℝ} {F : G → ℝ}

def Done (F : G → ℝ) (D Q V : Finset G) (σ u v : ℝ) :=
  ∃ Y ⊆ V, ∃ R ⊆ V, Y.Nonempty ∧ R.Nonempty ∧
    Paid (size D) (size Y) u ∧ Paid (size D) (size R) u ∧
    ∃ Z ⊆ Q, ∃ a ∈ Z, Paid (size Q) (size Z) v ∧
    ∃ w, 995/1000*σ ≤ w ∧ ∀ x ∈ Z, 9999/10000 ≤ rate (level F w) Y R (x-a)

lemma Done.relax {u v i j : ℝ} (h : Done F D Q P σ u v) (l : u ≤ i) (e : v ≤ j) :
    Done F D Q P σ i j := by
  obtain ⟨Y,y,R,r,a,z,k,g,Z,vv,o,oo,h,u⟩ := h
  exact ⟨Y,y,R,r,a,z,k.relax (size_nonneg _) l,g.relax (size_nonneg _) l,
    Z,vv,o,oo,h.relax (size_nonneg _) e,u⟩

lemma Row.done (old : Row F D T M B L J H s t σ c r w)
    (p : Rules L J H s t σ c) (geo : Path D Q B L)
    (h : Match (level F w) Q T M (40000*t^4) (full H)) :
    Done F D Q (B (s*L)) σ (cost L t c (t^2)+40000*t^4) (full H) := by
  obtain ⟨Y,y,R,z,n,m,i,j,Z,v,a,e,f,g⟩ := h
  have sub := geo.mono (show lane L s r ≤ s*L by unfold lane; linarith [old.up,p.toBlock.tl2])
  exact ⟨Y,y.trans (old.ta.trans sub),R,z.trans (old.ma.trans sub),n,m,
    (old.left.trans i).relax (size_nonneg _) (p.room old.up),
    (old.right.trans j).relax (size_nonneg _) (p.room old.up),
    Z,v,a,e,f,w,(keep_threshold (one_le_pow₀ p.ot) p.sb old.up old.wt).1,g⟩

theorem run_rows (p : Rules L J H s t σ c) (geo : Path D Q B L)
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (n : ℕ) : ∀ {r w T M}, t^2 < r+n →
      Row (corr A b) D T M B L J H s t σ c r w →
      Done (corr A b) D Q (B (s*L)) σ (cost L t c (t^2)+40000*t^4) (full H) := by
  induction n with
  | zero =>
    intro r w T M e old
    simp only [Nat.cast_zero,add_zero] at e
    exact False.elim (e.not_ge old.up)
  | succ n ih =>
    intro r w T M e old
    have h := p.left old.up
    have hi := (keep_threshold (one_le_pow₀ p.ot) p.sb old.up old.wt).2
    rcases round_step p.toBlock old.fin ha hb beta hi geo.q0 (old.zone geo p) geo.sym
        (old.left.relax (size_nonneg _) h) (old.right.relax (size_nonneg _) h) with next|z
    · obtain ⟨k,hk,U,N,u,st⟩ := advance_row p geo old next
      rw [Nat.cast_succ] at e
      exact ih (by linarith) st
    · exact old.done p geo z

def opening (L t c : ℝ) := c + 10^9*L*t

theorem begin_stage (p : Rules L J H s t σ (opening L t c))
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (hp : P.Nonempty) (sub : P ⊆ B ((s-1)*L))
    (price : Paid (size D) (size P) c) (en : σ ≤ energy (corr A b) P P) :
    ∃ T M, Row (corr A b) D T M B L J H s t σ (opening L t c) 0 (998/1000*σ) := by
  have h := p.toBlock
  obtain ⟨n,_,nl,nu⟩ := ceil_cost (b:=1) (a:=10^8*t) (by norm_num) (by linarith [p.ot])
  rw [mul_one] at nl nu
  have tiny := decay p.ot (v:=998/1000) (n:=n) (by norm_num) (by linarith [p.ot])
  have u := mean_lower hp hp (corr_nn A hb.le) (by linarith [p.sb] : 0 ≤ σ) en n
  obtain ⟨U,us,N,ns,i,j,f⟩ := sift_fine hp hp id ha hb (by linarith [p.sb] : 0 < σ) (by norm_num)
    p.ot tiny u
  rw [image_id] at f
  have v := ret_cost beta (show 1 ≤ σ by linarith [p.sb]) h.lp.le
    (show (n:ℝ) ≤ 400000*(500*t)*1 by linarith)
  have ok : 1 ≤ L*(500*t)*1 := by linarith only [one_le_mul_of_one_le_of_one_le h.lt1 p.ot]
  have g := price.trans (cost_back (size_nonneg _) i v ok)
  have z := price.trans (cost_back (size_nonneg _) j v ok)
  have eq : c+1000000*L*(500*t)*1 ≤ cost L t (opening L t c) 0 := by
    unfold cost opening
    linarith only [ok]
  have left := g.relax (size_nonneg _) eq
  have right := z.relax (size_nonneg _) eq
  refine ⟨U,N,le_refl _,sq_nonneg _,?_,?_,left,right,?_,?_,?_,f⟩
  · simpa [lane] using us.trans sub
  · simpa [lane] using ns.trans sub
  · exact (left.prod right (size_nonneg _) (size_nonneg _)).relax
      (mul_nonneg (size_nonneg _) (size_nonneg _)) (by linarith only [p.left (sq_nonneg _)])
  · exact le_of_eq (by ring)
  · linarith [p.sb]

def toll (L t : ℝ) := 10^12*L*t^6

theorem one_stage (p : Rules L J H s t σ (opening L t c)) (geo : Path D Q B L)
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (hp : P.Nonempty) (sub : P ⊆ B ((s-1)*L))
    (price : Paid (size D) (size P) c) (en : σ ≤ energy (corr A b) P P) :
    Done (corr A b) D Q (B (s*L)) σ (c+toll L t) (full H) := by
  obtain ⟨T,M,st⟩ := begin_stage p ha hb beta hp sub price en
  obtain ⟨n,hn⟩ := exists_nat_gt (t^2)
  apply (run_rows p geo ha hb beta n (by simpa using hn) st).relax _ le_rfl
  have a : t^4 ≤ L*t^6 := (pow_le_pow_right₀ p.ot (by decide : 4 ≤ 6)).trans
    (le_mul_of_one_le_left (by positivity) p.toBlock.lt1)
  have d : t ≤ t^6 := by simpa using pow_le_pow_right₀ p.ot (by decide : 1 ≤ 6)
  unfold cost opening toll
  linarith only [a,mul_le_mul_of_nonneg_left d p.toBlock.lp.le,show 0 ≤ t^4 by positivity]

#print axioms one_stage
end ShiftRoth.Pair
