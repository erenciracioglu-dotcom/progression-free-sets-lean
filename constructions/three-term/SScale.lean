import SShort
import Mathlib.Analysis.SpecialFunctions.Log.Basic
noncomputable section
namespace DropThree
open Real Finset

def loss := log (250000/140143)
def better := log (2400000000000/1345374000000)
lemma better_pos : 0 < better := log_pos (by norm_num)
lemma better_strict : better < loss := log_lt_log (by norm_num) (by norm_num)
lemma loss_pos : 0 < loss := better_pos.trans better_strict

lemma relate (s m : ℕ) :
    ((2400000000000:ℝ)*s)^m = exp (better*m)*(1345374000000*s)^m := by
  rw [mul_comm better,exp_nat_mul,← mul_pow]
  unfold better
  rw [exp_log (by norm_num : (0:ℝ) < 2400000000000/1345374000000)]
  congr 1
  ring

lemma cancel_size {N s k m R t f : ℕ} (hs : 0 < s)
    (a : (1345374000000*s)^m ≤ (1+8*k*(2400000000000*s)^2*R)*t)
    (u : N*t ≤ 2*(2400000000000*s)^m*f) :
    (N:ℝ) ≤ 2*exp (better*m)*(1+8*k*(2400000000000*s)^2*R)*f := by
  let v : ℝ := 1+8*(k:ℝ)*(2400000000000*s)^2*R
  have p : 0 < ((1345374000000:ℝ)*s)^m := by positivity
  have x : ((1345374000000:ℝ)*s)^m ≤ v*t := by unfold v; exact_mod_cast a
  have y : (N:ℝ)*t ≤ 2*(2400000000000*s)^m*f := by exact_mod_cast u
  rw [relate] at y
  apply le_of_mul_le_mul_right _ p
  calc
    _ ≤ (N:ℝ)*(v*t) := mul_le_mul_of_nonneg_left x (by positivity)
    _ = v*((N:ℝ)*t) := by ring
    _ ≤ v*(2*(exp (better*m)*(1345374000000*s)^m)*f) :=
      mul_le_mul_of_nonneg_left y (by unfold v; positivity)
    _ = _ := by unfold v; ring

lemma parameters (D : ℕ) (hD : 0 < D) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    ∃ k s : ℕ, 0 < s ∧ c*t ≤ ↑(D*k) ∧ (↑(D*k):ℝ) ≤ c*t+D ∧
      exp (t/c) ≤ (s:ℝ) ∧ (s:ℝ) ≤ 2*exp (t/c) := by
  have d : (0:ℝ) < D := by positivity
  have h1 : (0:ℝ) ≤ c*t/D := by positivity
  let k := ⌊c*t/D⌋₊ + 1
  let s := ⌈exp (t/c)⌉₊
  have l : c*t/D < (⌊c*t/D⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have r : (⌊c*t/D⌋₊:ℝ) ≤ c*t/D := Nat.floor_le h1
  rw [div_lt_iff₀ d] at l
  rw [le_div_iff₀ d] at r
  have e : exp (t/c) ≤ (s:ℝ) := Nat.le_ceil _
  have u : 0 < (s:ℝ) := lt_of_lt_of_le (exp_pos _) e
  refine ⟨k,s,by exact_mod_cast u,?_,?_,e,?_⟩
  · unfold k; push_cast; linarith
  · unfold k; push_cast; linarith
  have b : (s:ℝ) < exp (t/c) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  linarith [one_le_exp (by positivity : 0 ≤ t/c)]

lemma covers {N m s : ℕ} (hn : 0 < N) {c : ℝ} (hc : 0 < c)
    (hm : c*√(log N) ≤ (m:ℝ)) (hs : exp (√(log N)/c) ≤ (s:ℝ)) :
    N ≤ (2400000000000*s)^m := by
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have h2 := log_nonneg h1
  have a : (N:ℝ) ≤ (2400000000000*s)^m := by
    calc
      _ = exp (log N) := (exp_log (by positivity : (0:ℝ) < N)).symm
      _ = exp ((c*√(log N))*(√(log N)/c)) := by
        congr 1
        field_simp
        nlinarith [sq_sqrt h2]
      _ ≤ exp ((m:ℝ)*(√(log N)/c)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm (by positivity))
      _ = exp (√(log N)/c)^m := exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (by linarith [Nat.cast_nonneg (α:=ℝ) s]) _
  exact_mod_cast a

#print axioms covers
end DropThree

