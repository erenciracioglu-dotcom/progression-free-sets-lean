import AFMove
import AFReserve
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical


variable {G : Type*} [AddCommGroup G] [Fintype G] {T M Q A D : Finset G}
  {L J H t w b : ℝ}

lemma eps_end {k : ℝ} (hk : 1 ≤ k) : 100000*eps k ≤ 1/1000000 := by
  have p : 0 < k := by linarith
  unfold eps
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

set_option maxHeartbeats 600000 in
theorem levels (p : Block L J H t) (fin : Fine (level (corr A b) w) T M t)
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (hw : 101/100 ≤ w) (q : (0:G) ∈ Q)
    (g : Zone D Q T M) (s : Sym Q)
    (l : Paid (size D) (size T) J) (r : Paid (size D) (size M) J)
    (n : ℕ) : ∀ {k c C h : ℝ}, k < n → 1 ≤ k → k ≤ t → 0 ≤ c →
      c ≤ erosion t k → 0 ≤ C →
      Packed (level (corr A b) w) Q T M (eps k) c C h →
      Move (corr A b) Q T M L H t w ∨
      Match (level (corr A b) w) Q T M (40000*t^4) (h+fee H k C c+reserve H k) := by
  induction n with
  | zero =>
    intro k c C h kn hk
    simp only [Nat.cast_zero] at kn
    linarith
  | succ n ih =>
    intro k c C h kn hk kt pc ce c0 pk
    obtain ⟨m,pm,lm,le,mh⟩ := p.width hk kt
    obtain ⟨X,P,R,f⟩ := select_shifts pk fin g s p.lb (eps_pos hk) l r pm lm
    have eb := erosion_range hk kt
    have wb := (weak_range hk kt).2.1
    have hc : c ≤ 40000*t^4 := by linarith [eb.2.1]
    by_cases a : Small (level (corr A b) w) X P M (H*k) (weakCost t k)
    case neg => exact .inl (spread p hk kt hc fin.ft fin.fm ha hb beta hw q
      f.nx f.sub f.p f.left a)
    by_cases z : Small (level (corr A b) w) X R T (H*k) (weakCost t k)
    case neg => exact .inl (Move.swap (spread p hk kt hc fin.fm fin.ft ha hb beta hw q
      f.nx f.sub f.r f.right z))
    have pp := f.shrink fin.ft fin.fm (eps_pos hk) (eps_lim hk) wb le a z
    have cl : c+3000*weakCost t k ≤ 40000*t^4 := by linarith [eb.2.1]
    have c1 : 0 ≤ c+3000*weakCost t k := by linarith
    have bounds := p.limit cl
    have hh : H ≤ H*k := le_mul_of_one_le_right p.hp.le hk
    have f0 := fee_ok hk mh (add_nonneg c0 pc)
    by_cases ku : k ≤ 100000
    · have u := close pp fin.ft fin.fm g s p.lb (p.h100.trans hh) c1 bounds.1
        (bounds.2.2.trans hh) (eps_end hk) r
      exact .inr (u.relax cl (by linarith only [f0,last_cost p hk ku cl]))
    · have kp : 0 < k := by linarith
      rw [eps_inflate kp] at pp
      rw [Nat.cast_succ] at kn
      have nu := ih (k:=k/100000) (by linarith) (by linarith) (by linarith)
        c1 (by linarith [eb.2.2]) (p.hp.le.trans hh) pp
      exact nu.imp_right (fun mat => mat.relax le_rfl (by
        linarith only [f0,later_cost p (lt_of_not_ge ku) kt bounds.2.2]))

theorem round_step (p : Block L J H t) (fin : Fine (level (corr A b) w) T M t)
    (ha : A.Nonempty) (hb : 0 < b) (beta : exp (-L) ≤ size A/b)
    (hw : 101/100 ≤ w) (q : (0:G) ∈ Q)
    (g : Zone D Q T M) (s : Sym Q)
    (l : Paid (size D) (size T) J) (r : Paid (size D) (size M) J) :
    Move (corr A b) Q T M L H t w ∨
    Match (level (corr A b) w) Q T M (40000*t^4) (full H) := by
  obtain ⟨n,kn⟩ := exists_nat_gt t
  have e := levels p fin ha hb beta hw q g s l r n kn p.ot le_rfl (le_refl _)
    (erosion_range p.ot le_rfl).1 (by linarith [p.lb]) (initial fin g s q l r)
  exact e.imp_right fun mat => mat.relax le_rfl (first_cost p)

#print axioms round_step
end ShiftRoth.Pair
