import AGStage
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] {D Q T M A P : Finset G}
    {B : ℝ → Finset G} {L J s σ c b : ℝ}

omit [Fintype G] in
lemma direct_zone (geo : Path D Q B L) (hl : 1 ≤ L) (su : s ≤ 3*L)
    (sub : P ⊆ B ((s-1)*L)) (u : T ⊆ P) (v : M ⊆ P) : Zone D Q T M := by
  intro z hz x hx y hy
  have i := sub (union_subset u v hz)
  have h : (s-1)*L+1 ≤ 10*L^2 := by
    nlinarith [mul_le_mul_of_nonneg_right su (by linarith : 0 ≤ L)]
  exact geo.encl _ h (geo.step _ 1 le_rfl _ hx _ hy _ i)

theorem direct (hl : 1 ≤ L) (hs : 103/100 ≤ σ) (su : s ≤ 3*L)
    (geo : Path D Q B L) (hj : 100 ≤ J) (u : opening L 1 c ≤ J)
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (hp : P.Nonempty) (sub : P ⊆ B ((s-1)*L))
    (price : Paid (size D) (size P) c) (en : σ ≤ energy (corr A b) P P) :
    Done (corr A b) D Q (B (s*L)) σ (opening L 1 c) (10^16*J^2) := by
  obtain ⟨T,ts,M,ms,lt,rm,fin⟩ := initialize_pair hl (le_refl 1) hs ha hb beta hp price en
  have g := direct_zone geo hl su sub ts ms
  have p := initial fin g geo.sym geo.q0 (lt.relax (size_nonneg _) u) (rm.relax (size_nonneg _) u)
  obtain ⟨Y,y,H,h,yn,hn,i,j,Z,z,a,o,k,f⟩ := close p fin.ft fin.fm g geo.sym hj hj
    (le_refl _) (by linarith) (by linarith) (eps_lim (by norm_num)) (rm.relax (size_nonneg _) u)
  have r : P ⊆ B (s*L) := sub.trans (geo.mono (by linarith))
  refine ⟨Y,y.trans (ts.trans r),H,h.trans (ms.trans r),yn,hn,
    (lt.trans i).relax (size_nonneg _) (by linarith),(rm.trans j).relax (size_nonneg _) (by linarith),
    Z,z,a,o,k.relax (size_nonneg _) ?_,_,?_,f⟩
  · nlinarith
  · linarith

#print axioms direct
end ShiftRoth.Pair.Moving
