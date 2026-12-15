import AFMean
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G : Type*} [AddCommGroup G] {P Q T M D S : Finset G}
variable {m : ℕ} {B θ : ℝ}

def bad (S : Finset G) (y z : G) := flag (y-z ∉ S)
def gaps (S : Finset G) (z y : G) := bad S y z

lemma bad_nn (S : Finset G) (y z : G) : 0 ≤ bad S y z := flag_nn _
lemma bad_le (S : Finset G) (y z : G) : bad S y z ≤ 1 := flag_le _
def failFrac (S T M : Finset G) := avg T (fun y => avg M (bad S y))
def Good (S T M : Finset G) (ε : ℝ) := ∀ y ∈ T, avg M (bad S y) ≤ ε
def Both (S T M : Finset G) (ε : ℝ) := Good S T M ε ∧ Good S M T ε

def pass (S : Finset G) (θ : ℝ) (w : Lists G G m) :=
  rectangleTest (bad S) w.1 w.2 ≤ 4*θ
def test (S : Finset G) (θ : ℝ) (w : Lists G G m) (a : G × G) :=
  pass S θ w ∧ empirical w.1 (gaps S a.1) ≤ 1/10 ∧ empirical w.2 (gaps S a.2) ≤ 1/10
def prob (S P Q : Finset G) (θ : ℝ) (m : ℕ) (a : G × G) :=
  avg (lists P Q m) (fun w => flag (test S θ w a))

def exception (S P Q : Finset G) (θ B : ℝ) (w : Lists G G m) (a : G × G) :=
  test S θ w a ∧ prob S P Q θ m a < exp (-((m:ℝ)*B))

def excPairs (S P Q D : Finset G) (θ B : ℝ) (w : Lists G G m) :=
  ∑ a ∈ D ×ˢ D, flag (exception S P Q θ B w a)

lemma exp_exception (S D : Finset G) (P Q : Finset G) (θ B : ℝ) (m : ℕ) :
    avg (lists P Q m) (excPairs S P Q D θ B) ≤ size D * size D * exp (-((m:ℝ)*B)) := by
  have h (a : G × G) (_ : a ∈ D ×ˢ D) : avg (lists P Q m)
      (fun w => flag (exception S P Q θ B w a)) ≤ exp (-((m:ℝ)*B)) := by
    by_cases e : prob S P Q θ m a < exp (-((m:ℝ)*B))
    · exact (avg_mono fun _ _ => flag_mono And.left).trans e.le
    simp only [exception,e,and_false,flag_zero (not_false),avg,sum_const_zero,zero_div]
    exact (exp_pos _).le
  have b := sum_bound h
  rw [size_product] at b
  unfold avg excPairs
  rw [sum_comm]
  simpa only [avg, div_eq_mul_inv,←sum_mul] using b

def successLists (S D T M P Q : Finset G) (θ B : ℝ) (m : ℕ) :=
  (lists P Q m).filter fun w => pass S θ w ∧ excPairs S P Q D θ B w ≤ size M*size T/8

theorem good_lists (hp : P.Nonempty) (hq : Q.Nonempty) (ht : T.Nonempty) (hm : M.Nonempty)
    (pos : 0 < m) (th : 0 < θ)
    (c : size D*size D*exp (-((m:ℝ)*B)) ≤ size M*size T/32)
    (g : failFrac S P Q ≤ θ) :
    (size P * size Q)^m/2 ≤ size (successLists S D T M P Q θ B m) := by
  have h := lists_ne hp hq m
  have a : avg (lists P Q m) (fun w => flag (¬pass S θ w)) ≤ 1/4 := by
    apply below_markov h (by positivity : 0 < 4*θ)
      (f:=fun w => rectangleTest (bad S) w.1 w.2)
    · exact fun _ _ => avg_nonneg fun _ _ => avg_nonneg fun _ _ => bad_nn _ _ _
    rw [mean_rect hp hq pos]
    unfold failFrac at g
    linarith
  have pt := size_pos.mpr ht
  have pm := size_pos.mpr hm
  have b : avg (lists P Q m)
      (fun w => flag (¬excPairs S P Q D θ B w ≤ size M*size T/8)) ≤ 1/4 := by
    apply below_markov h (f:=excPairs S P Q D θ B) (by positivity : 0 < size M*size T/8)
      (fun _ _ => sum_nonneg fun _ _ => flag_nn _)
    exact (exp_exception _ _ _ _ _ _ _).trans (by linarith only [c])
  rw [←lists_size,successLists]
  apply half_filter h (p:=fun w => pass S θ w ∧ excPairs S P Q D θ B w ≤ size M*size T/8)
  apply le_trans _ (union2 h (fun w => pass S θ w)
    (fun w => excPairs S P Q D θ B w ≤ size M*size T/8))
  linarith only [a,b]

#print axioms good_lists
end ShiftRoth.Pair
