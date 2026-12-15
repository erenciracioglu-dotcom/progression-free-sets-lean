import AEStep
import AEVolume
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]


def required (L t : ℝ) := 2*exp (-L+t/100000)
def Supersat (E : Finset G) (a : ℝ) :=
  Paid (size (univ : Finset G)^2) (triples E) (10^102*a^11*log a)

structure Progress (X E : Finset G) (Γ : Finset (CharG G)) (L a t r : ℝ) : Prop where
  nonneg : 0 ≤ t
  sub : E ⊆ ball Γ r
  reg : Reg Γ r
  rank : size Γ ≤ 10^66*a^7*t
  rad : Paid 1 r (2400*t*log a)
  den : required L t ≤ size E / size (ball Γ r)
  tri : triples E ≤ triples X
variable {X E : Finset G} {Γ : Finset (CharG G)} {a L t r : ℝ}

lemma Progress.cap (p : Progress X E Γ L a t r) : t ≤ 100000*L := by
  have h := p.den.trans ((div_le_one (size_pos.mpr p.reg.ne)).mpr (size_mono p.sub))
  unfold required at h
  have q : exp (-L+t/100000) ≤ 1 := by linarith
  linarith only [exp_le_one_iff.mp q]

lemma Progress.done (sc : Scale L a) (p : Progress X E Γ L a t r) (h : Abundant E Γ a L r) :
    Supersat X a := by
  obtain ⟨u,v,hu,hv,bu,bv,price⟩ := h
  have rk := sc.rank p.cap p.rank
  have eu := at_exit sc rk p.cap hu (p.rad.trans bu)
  have ev := at_exit sc rk p.cap hv (p.rad.trans bv)
  have k := ((eu.prod ev (size_nonneg _) (size_nonneg _)).trans price).right p.tri
  rw [←sq] at k
  exact k.relax (triples_nn _) (by linarith only [sc.log_vol,sc.large])

lemma Progress.next (sc : Scale L a) {e : G ≃+ G} (dbl : ∀ x, e x = x+x)
    (p : Progress X E Γ L a t r) (fail : ¬Supersat X a) :
    ∃ F Λ z v, t+1 ≤ z ∧ Progress X F Λ L a z v := by
  have low : 2*exp (-L) ≤ required L t :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [p.nonneg])) (by norm_num)
  rcases alternatives sc (sc.rank p.cap p.rank) dbl p.reg p.sub low p.den with inc|stop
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

lemma ball_empty (r : ℝ) : ball (∅ : Finset (CharG G)) r = univ := by
  ext
  simp [smallAt]

lemma empty_reg : Reg (∅ : Finset (CharG G)) 1 := by
  refine ⟨zero_lt_one,le_rfl,?_⟩
  rw [ball_empty,ball_empty]
  linarith only [size_nonneg (univ : Finset G)]

theorem supersaturation (sc : Scale L a) {e : G ≃+ G} (dbl : ∀ x, e x = x+x)
    (dens : 2*exp (-L) ≤ size X / size (univ : Finset G)) : Supersat X a := by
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
      obtain ⟨F,Λ,z,v,b,g⟩ := p.next sc dbl fail
      exact ⟨F,Λ,z,v,by push_cast; linarith,g⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (100000*L)
  obtain ⟨E,Γ,t,r,h,p⟩ := iter n
  exact hn.not_ge (h.trans p.cap)

#print axioms supersaturation
end ShiftRoth
