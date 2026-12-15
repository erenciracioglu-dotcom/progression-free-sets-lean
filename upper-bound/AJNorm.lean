import AJMultiply
import Mathlib.Tactic.Choose
noncomputable section
namespace RankinAP
open Finset
open scoped Classical
variable {k n d e : ℕ} {f g : ℕ → ℤ} {a b : ℤ}

variable {ι : Type*} [Fintype ι]

lemma diff_sum (d : ℕ) (x : ι → ℕ → ℤ) (i : ℕ) :
    diff d (fun j => ∑ t, x t j) i = ∑ t, diff d (x t) i := by
  induction d generalizing i with
  | zero => simp [diff]
  | succ d ih => simp only [diff,ih,sum_sub_distrib]

lemma lead_sum {x : ι → ℕ → ℤ} {v : ι → ℤ} (u : ∀ t, Lead d k (x t) (v t)) :
    Lead d k (fun j => ∑ t, x t j) (∑ t, v t) := by
  intro i hi
  rw [diff_sum]
  exact sum_congr rfl fun t _ => u t _ hi

def energy (x : ι → ℕ → ℤ) (j : ℕ) := ∑ t, (x t j)^2

lemma square_lead (d : ℕ) :
    ∃ c : ℤ, 0 < c ∧ ∀ (x : ι → ℕ → ℤ) (v : ι → ℤ),
      (∀ t, Lead d k (x t) (v t)) → Lead (2*d) k (energy x) (c*∑ t, (v t)^2) := by
  obtain ⟨c,h,w⟩ := product_rule d d
  refine ⟨c,h,?_⟩
  intro x v u
  unfold energy
  simp only [two_mul,sq,mul_sum,←mul_assoc]
  exact lead_sum (x:=fun t i => x t i*x t i) (v:=fun t => c*v t*v t)
    (fun t => w (u t) (u t))

lemma energy_poly {x : ι → ℕ → ℤ} (p : ∀ t, Poly d k (x t)) :
    Poly (2*d) k (energy x) := by
  choose a u using p
  obtain ⟨c,_,w⟩ := square_lead (ι:=ι) (k:=k) d
  exact ⟨_,w x a u⟩

def Flat (k : ℕ) (f : ℕ → ℤ) := ∀ i < k, f i = f 0

lemma Flat.zero (p : Flat k f) (u : 0 < d) (v : d < k) : diff d f 0 = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  rw [diff_congr _ (g:=fun _ => f 0) p (by omega),diff_constant]

lemma drop_degree {x : ι → ℕ → ℤ} (len : 2*(d+1) < k)
    (p : ∀ t, Poly (d+1) k (x t)) (e : Flat k (energy x)) : ∀ t, Poly d k (x t) := by
  choose v u using p
  obtain ⟨c,h,w⟩ := square_lead (ι:=ι) (k:=k) (d+1)
  have m := w x v u 0 (by omega)
  rw [e.zero (by omega) len] at m
  have zz := (mul_eq_zero.mp m.symm).resolve_left h.ne'
  intro t
  have w0 : (v t)^2 ≤ 0 :=
    (single_le_sum (f:=fun i => (v i)^2) (fun i _ => sq_nonneg _) (mem_univ t)).trans_eq zz
  have w1 : v t = 0 := by nlinarith
  exact poly_iff.mpr (w1 ▸ u t)

theorem rigidity {x : ι → ℕ → ℤ} (len : 2*d < k)
    (p : ∀ t, Poly d k (x t)) (e : Flat k (energy x)) : ∀ t, Flat k (x t) := by
  induction d with
  | zero =>
    intro t i hi
    obtain ⟨a,h⟩ := p t
    exact (h i (by omega)).trans (h 0 (by omega)).symm
  | succ d ih => exact ih (by omega) (drop_degree len p e)

#print axioms rigidity
end RankinAP
