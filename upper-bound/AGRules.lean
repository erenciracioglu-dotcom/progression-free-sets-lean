import AGBook
import AGDirect
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {L a q s t J H : ℝ}

lemma width_eq (p : Scale L a) (hs : 1 ≤ s) (pq : 0 < q) : (width L q s)^2*q^2*s = L := by
  have ps : 0 < s := by linarith
  have lp := p.lp
  unfold width
  rw [sq_sqrt (by positivity),mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma block (p : Scale L a) (hs : 1 ≤ s) (small : (rateScale a)^2*s ≤ L) :
    let q := rateScale a
    let t := width L q s
    Block L (base L) (strength L t) t q := by
  let q := rateScale a
  let t := width L q s
  have pq := rate_pos p
  have ps : 0 < s := by linarith
  have eq : t^2*q^2*s = L := width_eq p hs pq
  have ot : 1 ≤ t := one_le_sqrt.mpr ((le_div_iff₀ (by positivity : 0 < (rateScale a)^2*s)).mpr
    (by simpa using small))
  have tl : t^2*q^2 ≤ L := (le_mul_of_one_le_right (by positivity) hs).trans_eq eq
  have qo : 1 ≤ q := by dsimp [q]; linarith [rate_low p]
  have tu : t ≤ a := by
    have x := (le_mul_of_one_le_right (sq_nonneg t) (one_le_pow₀ (n:=2) qo)).trans tl
    nlinarith [p.sq,p.big]
  have gap : 100*log t ≤ q := by
    dsimp only [q,rateScale]
    linarith only [log_le_log (by linarith : 0 < t) tu,p.log_nn]
  exact ⟨rate_low p,ot,gap,tl,rfl,div_mul_cancel₀ _ (by change t ≠ 0; linarith)⟩

lemma Block.full_le (b : Block L J H t q) (eq : t^2*q^2*s = L) :
    full H t ≤ costBound L q s := by
  have pq := b.pq
  have lp := b.lp
  have z : 1+log t ≤ q := by linarith only [b.gap,b.oq]
  apply le_trans (b:=10^20*H^2*q) (mul_le_mul_of_nonneg_left z (by positivity))
  apply le_of_mul_le_mul_right _ (pow_pos b.pt 2)
  have v := congrArg (· ^ (2:ℕ)) b.hh
  rw [b.eq] at v
  unfold costBound
  linarith only [congrArg (·*q) v, congrArg (L^3*q*·) eq,show 0 ≤ L^4*q by positivity]

lemma direct_le (p : Scale L a) (gt : L ≤ (rateScale a)^2*s) :
    10^16*(base L)^2 ≤ costBound L (rateScale a) s := by
  let q := rateScale a
  have pq : 1 ≤ q := by dsimp [q]; linarith [rate_low p]
  have k := mul_le_mul_of_nonneg_left gt (show 0 ≤ L^3 from pow_nonneg p.lp.le _)
  have l : L^4 ≤ L^4 * rateScale a := le_mul_of_one_le_right (by positivity) pq
  unfold base costBound
  linarith only [mul_le_mul_of_nonneg_right k (rate_pos p).le,l,show 0 ≤ L^4 by positivity]

variable {G : Type*} [AddCommGroup G] [Fintype G] {D Q P A : Finset G}
    {B : ℝ → Finset G} {b σ : ℝ}

theorem stage (sc : Scale L a) (hs : 1 ≤ s) (su : s ≤ 3*L)
    (hi : High s σ) (geo : Path D Q B L)
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (hp : P.Nonempty) (sub : P ⊆ B ((s-1)*L))
    (price : Paid (size D) (size P) (fund L (rateScale a) s)) (en : σ ≤ energy (corr A b) P P) :
    Done (corr A b) D Q (B (s*L)) σ (fund L (rateScale a) (s+1))
      (costBound L (rateScale a) s) := by
  have top := fund_le sc (by linarith : 1 ≤ s+1) (by linarith [sc.large])
  by_cases u : (rateScale a)^2*s ≤ L
  · have p := block sc hs u
    have eq := width_eq sc hs (rate_pos sc)
    have next := fund_long sc hs eq (rate_pos sc)
    have h := ((p.budget _).trans next).trans top
    have rule : Rules L (base L) (strength L (width L (rateScale a) s)) s
        (width L (rateScale a) s) (rateScale a) σ (opening L (rateScale a) (fund L (rateScale a) s)) :=
      ⟨p,hi.min hs,su,h⟩
    exact (one_stage rule geo ha hb beta hp sub price en).relax next (p.full_le eq)
  have next := fund_direct sc hs
  exact (direct (by linarith [sc.large]) (hi.min hs) su geo (base_large sc)
    (next.trans top) ha hb beta hp sub price en).relax next (direct_le sc (le_of_not_ge u))

#print axioms stage
end ShiftRoth.Pair.Moving
