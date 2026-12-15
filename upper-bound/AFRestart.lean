import AFScale
import AERestart
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical


variable {G : Type*} [AddCommGroup G] [Fintype G] {D Q P E : Finset G}
    {B : ℝ → Finset G} {L a s b : ℝ}

structure Start (F : G → ℝ) (D P : Finset G) (B : ℝ → Finset G) (L s : ℝ) : Prop where
  sub : P ⊆ B ((s-1)*L)
  pn : P.Nonempty
  slow : 1 ≤ s
  price : Paid (size D) (size P) (fund L s)
  high : High s (energy F P P)

def Found (F : G → ℝ) (Q : Finset G) (L a : ℝ) :=
  ∃ s : ℝ, 1 ≤ s ∧ s ≤ 3*L ∧ ∃ σ, High s σ ∧
    ∃ Y R Z : Finset G, Y.Nonempty ∧ R.Nonempty ∧ Z ⊆ Q ∧ ∃ z ∈ Z,
      Paid (size Q) (size Z) (10^95*a^20*s) ∧
      (∃ w, 995/1000*σ ≤ w ∧ ∀ x ∈ Z, 9999/10000 ≤ rate (level F w) Y R (x-z)) ∧
      energy F Y Y ≤ 2*σ ∧ energy F R R ≤ 2*σ

lemma Start.bound (sc : Sixth L a) (he : E.Nonempty) (hb : 0 < b)
    (hβ : exp (-L) ≤ size E/b)
    (seed : Start (corr E b) D P B L s) : s ≤ 3*L := by
  have upper : b / size E ≤ exp L := by
    rw [exp_neg] at hβ
    have h := (inv_le_iff_one_le_mul₀ (exp_pos L)).mp hβ
    rw [mul_comm (size E / b),←mul_div_assoc] at h
    rw [div_le_iff₀ (size_pos.mpr he)]
    linarith [(le_div_iff₀ hb).mp h]
  apply seed.high.cap (by linarith [sc.scale.large])
  exact avg_upper seed.pn fun x _ => avg_upper seed.pn fun y _ =>
    (corr_le he hb.le (x-y)).trans upper

theorem restart (sc : Sixth L a) (he : E.Nonempty) (hb : 0 < b)
    (hβ : exp (-L) ≤ size E/b) (geo : Path D Q B L)
    (n : ℕ) : ∀ {s P}, 3*L < s + (n:ℝ) → Start (corr E b) D P B L s →
      Found (corr E b) Q L a := by
  induction n with
  | zero =>
    intro s P lt st
    simp only [Nat.cast_zero,add_zero] at lt
    exact False.elim (lt.not_ge (st.bound sc he hb hβ))
  | succ n ih =>
    intro s P lt st
    have su := st.bound sc he hb hβ
    have hs := st.slow
    have p := rules sc hs su st.high
    have h := one_stage p geo he hb hβ st.pn st.sub st.price le_rfl
    obtain ⟨Y,ys,R,rs,ny,nr,y,r,Z,z,o,oz,zp,rate⟩ := h.relax
      (fund_up sc hs (width_range sc hs).2.2.1)
      (p.toBlock.full_le sc (width_range sc hs).2.2.2)
    rw [Nat.cast_succ] at lt
    have l : 3*L < s+1+(n:ℝ) := by linarith
    by_cases i : energy (corr E b) Y Y ≤ 2*energy (corr E b) P P
    case neg =>
      exact ih l (P:=Y) ⟨by simpa using ys,ny,by linarith,y,st.high.next (le_of_not_ge i)⟩
    by_cases j : energy (corr E b) R R ≤ 2*energy (corr E b) P P
    case neg =>
      exact ih l (P:=R) ⟨by simpa using rs,nr,by linarith,r,st.high.next (le_of_not_ge j)⟩
    exact ⟨s,hs,su,_,st.high,Y,R,Z,ny,nr,z,o,oz,zp,rate,i,j⟩

theorem sample (sc : Sixth L a) (he : E.Nonempty) (hb : 0 < b)
    (hβ : exp (-L) ≤ size E/b) (geo : Path D Q B L)
    (hp : P.Nonempty) (sub : P ⊆ B 0)
    (cost : Paid (size D) (size P) (10^16*L^2))
    (h : 103/100 ≤ energy (corr E b) P P) : Found (corr E b) Q L a := by
  obtain ⟨n,hn⟩ := exists_nat_gt (3*L)
  refine restart sc he hb hβ geo n (s:=1) (P:=P) (by linarith)
    ⟨by simpa using sub,hp,le_rfl,cost.relax (size_nonneg _) ?_,High.start h⟩
  unfold fund
  rw [Real.sqrt_one,div_one]
  linarith only [sq_nonneg L,sc.scale.large]

#print axioms sample
end ShiftRoth.Pair
