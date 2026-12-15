import AGWeights
import AFRectangle
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {G H : Type*} {P : Finset G} {Q : Finset H}
variable {m : ℕ} {θ B e : ℝ}

structure Tune (e B θ : ℝ) (m : ℕ) : Prop where
  pos : 0 < e
  lim : e ≤ 1/1000
  high : 1 ≤ e*B
  th : 0 < θ
  cap : θ ≤ e^2/10000
  length : 10*B ≤ m*θ*e

namespace Tune
lemma pb (h : Tune e B θ m) : 0 < B :=
  pos_of_mul_pos_right (by linarith only [h.high] : 0 < e*B) h.pos.le
lemma big (h : Tune e B θ m) : 1000 ≤ B := by
  linarith only [h.high,mul_le_mul_of_nonneg_right h.lim h.pb.le]
lemma up (h : Tune e B θ m) : θ ≤ 1/1000000 := by nlinarith [h.pos,h.cap,h.lim]
lemma pm (h : Tune e B θ m) : 0 < (m:ℝ) := by
  have p := h.pos
  have q := h.th
  apply pos_of_mul_pos_left _ (show 0 ≤ θ*e by positivity)
  linarith only [h.length,h.pb]
lemma nat (h : Tune e B θ m) : 0 < m := Nat.cast_pos.mp h.pm
lemma mass (h : Tune e B θ m) : 1 ≤ e*exp B := by
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp B) h.pos.le,h.high,h.pos]
end Tune

def loss (p : G → Prop) (q : H → Prop) (bad : G → H → ℝ) (θ e : ℝ) (y : G) (z : H) :=
  (1+50*e)*(miss p y + miss q z) + bad y z/θ

lemma loss_small {p : G → Prop} {q : H → Prop} {bad : G → H → ℝ}
    (h : Tune e B θ m) {y : G} {z : H} (b : bad y z ≤ 1) :
    (B/(m:ℝ))*loss p q bad θ e y z ≤ e := by
  have th := h.th
  have pb := h.pb
  have pe := h.pos
  have pm := h.pm
  have l : loss p q bad θ e y z ≤ 3+1/θ := by
    have a : miss p y + miss q z ≤ 2 := by
      unfold miss
      linarith only [flag_le (¬p y),flag_le (¬q z)]
    unfold loss
    exact add_le_add (by linarith only [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 1+50*e),h.lim]) (div_le_div_of_nonneg_right b th.le)
  have a : B/(m:ℝ) ≤ θ*e/10 := (div_le_iff₀ pm).mpr (by linarith only [h.length])
  apply (mul_le_mul_of_nonneg_left l (show 0 ≤ B/(m:ℝ) by positivity)).trans
  apply (mul_le_mul_of_nonneg_right a (by positivity)).trans
  field_simp
  linarith [h.up]

def Listed (p : G → Prop) (q : H → Prop) (bad : G → H → ℝ) (θ e : ℝ)
    (u : Fin m → G) (v : Fin m → H) :=
  empirical u (miss p) ≤ 2*e ∧ empirical v (miss q) ≤ 2*e ∧ rectangleTest bad u v ≤ (1+e)*θ

lemma list_loss {p : G → Prop} {q : H → Prop} {bad : G → H → ℝ}
    (h : Tune e B θ m) {u : Fin m → G} {v : Fin m → H}
    (ev : Listed p q bad θ e u v) : rectangleTest (loss p q bad θ e) u v ≤ 1+6*e := by
  obtain ⟨a,b,c⟩ := ev
  have d : rectangleTest bad u v/θ ≤ 1+e := (div_le_iff₀ h.th).mpr c
  unfold rectangleTest empirical loss at *
  simp only [avg_add,avg_const (fin_ne h.nat),avg_div,avg_scale]
  have pe := h.pos
  linarith only [mul_le_mul_of_nonneg_left (add_le_add a b)
      (show 0 ≤ 1+50*e by positivity),d,pe,mul_le_mul_of_nonneg_right h.lim pe.le]

end ShiftRoth.Pair.Moving
