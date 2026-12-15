import AECover
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [AddCommGroup G]

def countSteps (Γ : Finset (CharG G)) := 100000000000*(Γ.card+1)
def slack (Γ : Finset (CharG G)) := 1/(4*(countSteps Γ : ℝ))

lemma steps_bound (Γ : Finset (CharG G)) : 1 ≤ (countSteps Γ : ℝ) := by
  unfold countSteps
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) Γ.card]

lemma slack_pos (Γ : Finset (CharG G)) : 0 < slack Γ := by
  have h : 0 < (countSteps Γ:ℝ) := by linarith [steps_bound Γ]
  unfold slack
  positivity
lemma slack_small (Γ : Finset (CharG G)) : slack Γ ≤ 1/4 := by
  have h : 0 < (countSteps Γ:ℝ) := by linarith [steps_bound Γ]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [steps_bound Γ])

lemma slack_exact (Γ : Finset (CharG G)) : (4*(countSteps Γ:ℝ))*slack Γ = 1 := by
  have h : 0 < (countSteps Γ:ℝ) := by linarith [steps_bound Γ]
  unfold slack
  field_simp

def factor : ℝ := 1+1/100000000

lemma growth (Γ : Finset (CharG G)) : 100^Γ.card ≤ factor ^ (countSteps Γ) := by
  have h : (100:ℝ) ≤ factor ^ (100000000000:ℕ) := by
    apply le_trans _ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/100000000) 100000000000)
    norm_num
  unfold countSteps
  rw [pow_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 100) (Nat.le_succ Γ.card)).trans
    (pow_le_pow_left₀ (by norm_num) h _)

lemma find_gap (v : ℕ → ℝ) {n : ℕ} (h : 0 < n) (u : v n ≤ factor^n * v 0) :
    ∃ i < n, v (i+1) ≤ factor * v i := by
  by_contra! g
  have p : 0 < factor := by norm_num [factor]
  have w (j : ℕ) (hj : j ≤ n) : factor^j * v 0 ≤ v j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) p.le).trans (g j hj).le
  obtain _|k := n
  · omega
  have z := mul_le_mul_of_nonneg_left (w k (by omega)) p.le
  rw [pow_succ',mul_assoc] at u
  exact (g k (by omega)).not_ge (u.trans z)

variable [Fintype G]

structure Reg (Γ : Finset (CharG G)) (r : ℝ) : Prop where
  pos : 0 < r
  cap : r ≤ 1
  reg : 100000000*size (ball Γ (r+slack Γ*r)) ≤ 100000001*size (ball Γ (r-slack Γ*r))

theorem regularize (Γ : Finset (CharG G)) {r : ℝ} (hr : 0 < r) (hc : r ≤ 1) :
    ∃ u : ℝ, r/2 ≤ u ∧ u ≤ r ∧ Reg Γ u := by
  let n := countSteps Γ
  let w := slack Γ*r
  let q := fun i : ℕ => r/2+(i:ℝ)*(2*w)
  let v := fun i : ℕ => size (ball Γ (q i))
  have hp : 0 < n := by unfold n countSteps; positivity
  have wp : 0 < w := mul_pos (slack_pos Γ) hr
  have e : q n = r := by
    dsimp [q,n,w]
    linarith only [congrArg (fun z => z*r) (slack_exact Γ)]
  have b : v n ≤ factor ^ n * v 0 := by
    dsimp [v]
    rw [e,show q 0 = r/2 by simp [q]]
    have a := ball_double Γ (show 0 < r/2 by positivity)
    rw [show 2*(r/2)=r by ring] at a
    exact a.trans (mul_le_mul_of_nonneg_right (growth Γ) (size_nonneg _))
  obtain ⟨i,hi,u⟩ := find_gap v hp b
  have inc : q (i+1) = q i+2*w := by dsimp [q]; push_cast; ring
  have l : r/2 ≤ q i := le_add_of_nonneg_right (by positivity)
  have d : q (i+1) ≤ r := by
    apply le_trans _ e.le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hi) (by positivity))
  let z := q i+w
  have z0 : r/2 ≤ z := by unfold z; linarith
  have z1 : z ≤ r := by unfold z; linarith
  have a : slack Γ*z ≤ w := mul_le_mul_of_nonneg_left z1 (slack_pos _).le
  refine ⟨z,z0,z1,by linarith,z1.trans hc,?_⟩
  have j : z+slack Γ*z ≤ q (i+1) := by dsimp [z] at *; linarith
  have k : q i ≤ z-slack Γ*z := by dsimp [z] at *; linarith
  dsimp [v,factor] at u
  linarith only [size_mono (ball_mono Γ j),u,size_mono (ball_mono Γ k)]

#print axioms regularize
end ShiftRoth
