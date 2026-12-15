import AGRange
import AGMove
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {G : Type*} [AddCommGroup G] [Fintype G] {T M Q A D : Finset G}
  {L J H t q w b : ℝ}

set_option maxHeartbeats 600000 in
theorem levels (p : Block L J H t q) (fin : Fine (level (corr A b) w) T M (q^2))
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (hw : 101/100 ≤ w) (g : Zone D Q T M) (s : Sym Q)
    (r : Paid (size D) (size M) J)
    (n : ℕ) : ∀ {k θ c C h : ℝ}, k < n → 1 ≤ k → k ≤ t → Valid q k θ → 0 ≤ c →
      c ≤ erosion q t k → charge q k ≤ C → C ≤ 2*H*k →
      Packed (level (corr A b) w) Q T M θ c C h →
      Move (corr A b) Q T M L H t q w ∨
      Match (level (corr A b) w) Q T M (400*q*t^2) (h+reserve H k) := by
  induction n with
  | zero =>
    intro k θ c C h kn hk
    simp only [Nat.cast_zero] at kn
    linarith
  | succ n ih =>
    intro k θ c C h kn hk kt v pc ce bc cu pk
    obtain ⟨wb,_,eb,eb'⟩ := p.range hk kt
    have hc : c ≤ 400*q*t^2 := by linarith only [ce,eb,wb]
    obtain ⟨m,par,lm,mh⟩ := p.sample_len hk kt v (p.limit hc).2.2 bc cu
    obtain ⟨X,P,R,a,f⟩ := choose_shifts pk fin.ft fin.fm (level_sym _ _ _) par
      (by linarith only [bc,pc]) lm
    by_cases l : Small (level (corr A b) w) X T P (R a) a (H*k) (charge q k)
    case neg => exact .inl (spread p hk kt pc hc fin.ft fin.fm ha hb beta hw
      f.loc f.ha f.p (f.r _ f.ha) f.left (f.right _ f.ha) l)
    by_cases z : Small (level (corr A b) w) X M R (P a) a (H*k) (charge q k)
    case neg => exact .inl (Move.swap (spread p hk kt pc hc fin.fm fin.ft ha hb beta hw
      f.loc f.ha f.r (f.p _ f.ha) f.right (f.left _ f.ha) z))
    have pp := f.compress fin.ft fin.fm par l z
    have cl : c+200*charge q k ≤ 400*q*t^2 := by linarith only [ce,eb]
    have c1 : 0 ≤ c+200*charge q k := by linarith only [pc,wb]
    have bounds := p.limit cl
    have hh : H ≤ H*k := le_mul_of_one_le_right p.hp.le hk
    by_cases ku : k ≤ 2
    · have up : (1+20*(1/q))*θ ≤ 1/1000000 := by
        have a : 0 < θ := par.th
        linarith only [mul_le_mul_of_nonneg_right par.lim a.le,par.cap,par.pos,
          mul_le_mul_of_nonneg_right par.lim par.pos.le,par.lim]
      have u := close pp fin.ft fin.fm g s p.lb (p.h100.trans hh) c1 bounds.1
        (bounds.2.2.trans hh) up r
      exact .inr (u.relax cl (by linarith only [mh,last_price p hk ku cl]))
    · rw [Nat.cast_succ] at kn
      have hbk : charge q (k/2) ≤ H*k := by
        apply le_trans _ hh
        apply (p.limit _).2.2
        unfold charge
        linarith only [mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith : 0 ≤ k/2) (by linarith : k/2 ≤ t) 2) p.pq.le,
          mul_nonneg p.pq.le (sq_nonneg t)]
      have nu := ih (k:=k/2) (by linarith) (by linarith) (by linarith)
        (v.next p.pq hk) c1 (by linarith only [ce,eb']) hbk (by linarith) pp
      exact nu.imp_right (fun mat => mat.relax le_rfl (by
        linarith only [mh,next_price (H:=H) (lt_of_not_ge ku)]))

theorem round_step (p : Block L J H t q) (fin : Fine (level (corr A b) w) T M (q^2))
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (hw : 101/100 ≤ w) (z : (0:G) ∈ Q)
    (g : Zone D Q T M) (s : Sym Q)
    (l : Paid (size D) (size T) J) (r : Paid (size D) (size M) J) :
    Move (corr A b) Q T M L H t q w ∨
    Match (level (corr A b) w) Q T M (400*q*t^2) (full H t) := by
  obtain ⟨n,kn⟩ := exists_nat_gt t
  have i : charge q t ≤ J := by
    apply (p.limit _).1
    unfold charge
    linarith only [mul_nonneg p.pq.le (sq_nonneg t)]
  have j : J ≤ 2*H*t := by linarith only [p.hh,p.lb]
  have e := levels p fin ha hb beta hw g s r n kn p.ot le_rfl (Valid.start p)
    (le_refl _) (p.range p.ot le_rfl).2.1 i j (initial fin g s z l r)
  rwa [zero_add] at e

#print axioms round_step
end ShiftRoth.Pair.Moving
