import AHOne
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L q D z s t T K v B C c : ℝ} {W : ℝ → Finset G} {U Q X S M : Finset G}


lemma tail_drop (p : Level L q D g z s T K v B) :
    charge (2*K) B + tailCost D g q K ≤ tailCost D g q (2*K) := by
  have a : 1/2 ≤ log 2 := by
    rw [le_log_iff_exp_le (by norm_num)]
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  unfold tailCost
  rw [log_mul (by norm_num) p.kp.ne']
  have e := mul_pos (mul_pos p.toPlan.dp p.toPoint.gp) p.toPlan.qp
  linarith only [p.recurrent,mul_le_mul_of_nonneg_left a e.le,e]

theorem run_levels (o : Opt A U W b L q D g z s t h P)
    (room : ∀ y ∈ P, ∀ x ∈ Q, ∀ a ∈ Q, y+(x-a) ∈ U ∧ y+(x-a) ∈ W (t+1))
    (n : ℕ) : ∀ {K v B X Y C c} {N : G → Finset G}, K < (n:ℝ) → Level L q D g z s T K v B →
    X ⊆ Q → Pack P Y X N C c → K ≤ C → c + reserve q D T K ≤ T/10^9 →
    ∃ Z ⊆ X, Paid (size X) (size Z) (charge C B + tailCost D g q K) ∧
      ∃ Y' N', Pack P Y' Z N' T (T/10^9) := by
  induction n with
  | zero =>
    intro K v B X Y C c N e p
    simp only [Nat.cast_zero] at e
    exact (e.not_ge p.kp.le).elim
  | succ n ih =>
    intro K v B X Y C c N e p xq pack ck budget
    have ok : c+fee g v+10*B ≤ T/10^9 := by linarith only [budget,p.reserve_end]
    obtain ⟨R,rx,rp,V,F,nu⟩ := one o p room xq pack ck ok
    by_cases fin : K ≤ T
    · have kt : 0 ≤ tailCost D g q K := by
        have g0 := p.toPoint.gp
        have q0 := p.toPlan.qp
        have d := p.toPlan.dp
        have x := log_nonneg (show 1 ≤ K by linarith only [p.huge])
        unfold tailCost
        positivity
      exact ⟨R,rx,rp.relax (size_nonneg _) (le_add_of_nonneg_right kt),V,F,nu.ne,nu.inside,
        nu.cover,fun x hx => (nu.count x hx).relax (size_nonneg _) ok,
        nu.bound.relax (size_nonneg _) fin⟩
    obtain ⟨v',B',p'⟩ := p.toPlane.init (K:=K/2) (by linarith only [fin])
      (by linarith only [p.upper,p.kp])
    rw [Nat.cast_succ] at e
    obtain ⟨Z,zr,pay,y,ns⟩ := ih (by linarith only [e,p.huge]) p' (rx.trans xq)
      nu (by linarith only [p.kp]) (by linarith only [p.reserve_step,budget])
    have w := tail_drop p'
    rw [show 2*(K/2)=K by ring] at w
    exact ⟨Z,zr.trans rx,(rp.trans pay).relax (size_nonneg _) (by linarith only [w]),y,ns⟩

#print axioms run_levels
end ShiftRoth.Pair.Optimize

