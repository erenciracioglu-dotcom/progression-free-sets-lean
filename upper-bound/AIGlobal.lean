import AIStep
import AIVolume
import AEGlobal
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
open scoped ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]


def Supersat (E : Finset G) (L a : ℝ) :=
  Paid (size (univ : Finset G)^2) (triples E) (10^541*L^4*log a)

structure Progress (X E : Finset G) (Γ : Finset (CharG G)) (L a t r : ℝ) : Prop where
  nonneg : 0 ≤ t
  sub : E ⊆ ball Γ r
  reg : Reg Γ r
  rank : size Γ ≤ increment L*t
  rad : Paid 1 r (30000*t*log a)
  den : required L t ≤ size E / size (ball Γ r)
  tri : triples E ≤ triples X
variable {X E : Finset G} {Γ : Finset (CharG G)} {a L t r : ℝ}

lemma Progress.cap (p : Progress X E Γ L a t r) : t ≤ 100000*L := by
  have h := p.den.trans ((div_le_one (size_pos.mpr p.reg.ne)).mpr (size_mono p.sub))
  unfold required at h
  have q : exp (-L+t/100000) ≤ 1 := by linarith
  linarith only [exp_le_one_iff.mp q]

lemma Progress.done (sc : Scale L a) (p : Progress X E Γ L a t r) (h : Abundant E Γ a L r) :
    Supersat X L a := by
  obtain ⟨u,v,hu,hv,bu,bv,price⟩ := h
  have rk := rank_cap sc p.cap p.rank
  have eu := at_exit sc rk p.cap hu (p.rad.trans bu)
  have ev := at_exit sc rk p.cap hv (p.rad.trans bv)
  have k := ((eu.prod ev (size_nonneg _) (size_nonneg _)).trans price).right p.tri
  rw [←sq] at k
  exact k.relax (triples_nn _) (by linarith only [log_vol sc,sc.large])

lemma Progress.next (sc : Scale L a) (bigA : 10^450 ≤ a) {e : G ≃+ G} (dbl : ∀ x, e x = x+x)
    (p : Progress X E Γ L a t r) (fail : ¬Supersat X L a) :
    ∃ F Λ z v, t+1 ≤ z ∧ Progress X F Λ L a z v := by
  have low : 2*exp (-L) ≤ required L t :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [p.nonneg])) (by norm_num)
  rcases alternatives sc bigA (rank_ok sc bigA p.cap p.rank) dbl p.reg p.sub low p.den with inc|stop
  · obtain ⟨s,hs,Λ,v,hv,card,cost,F,sub,tri,den⟩ := inc
    refine ⟨F,Λ,t+s,v,by linarith,⟨by linarith [p.nonneg],sub,hv,?_,?_,?_,tri.trans p.tri⟩⟩
    · linarith only [p.rank,card]
    · exact (p.rad.trans cost).relax hv.pos.le (by linarith)
    · rw [show required L (t+s) = exp (s/100000)*required L t by
        unfold required
        rw [show -L+(t+s)/100000 = s/100000+(-L+t/100000) by ring,exp_add]
        ring]
      exact den
  exact (fail (p.done sc stop)).elim

theorem supersaturation (sc : Scale L a) (bigA : 10^450 ≤ a) {e : G ≃+ G} (dbl : ∀ x, e x = x+x)
    (dens : 2*exp (-L) ≤ size X / size (univ : Finset G)) : Supersat X L a := by
  by_contra fail
  have iter (n : ℕ) : ∃ E Γ t r, (n:ℝ) ≤ t ∧ Progress X E Γ L a t r := by
    induction n with
    | zero =>
      refine ⟨X,∅,0,1,by norm_num,⟨le_rfl,?_,empty_reg,?_,?_,?_,le_rfl⟩⟩
      · rw [ball_empty]
        exact subset_univ _
      · simp [size]
      · simp [Paid]
      · simpa only [required,zero_div,add_zero,ball_empty] using dens
    | succ n ih =>
      obtain ⟨E,Γ,t,r,h,p⟩ := ih
      obtain ⟨F,Λ,z,v,b,g⟩ := p.next sc bigA dbl fail
      exact ⟨F,Λ,z,v,by push_cast; linarith,g⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (100000*L)
  obtain ⟨E,Γ,t,r,h,p⟩ := iter n
  exact hn.not_ge (h.trans p.cap)

#print axioms supersaturation
end ShiftRoth.Pair.Optimize.Levels
