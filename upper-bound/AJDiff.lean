import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
noncomputable section
namespace RankinAP
open Finset
open scoped Classical
def diff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, i => f i
  | n+1, f, i => diff n f (i+1) - diff n f i

def Lead (d k : ℕ) (f : ℕ → ℤ) (a : ℤ) := ∀ i, i+d < k → diff d f i = a
def Poly (d k : ℕ) (f : ℕ → ℤ) := ∃ a, Lead d k f a
def shift (f : ℕ → ℤ) (i : ℕ) := f (i+1)
def delta (f : ℕ → ℤ) (i : ℕ) := f (i+1) - f i

variable {k n d e : ℕ} {f g : ℕ → ℤ} {a b : ℤ}


lemma diff_congr (n : ℕ) (eq : ∀ i < k, f i = g i) {i : ℕ} (hi : i+n < k) :
    diff n f i = diff n g i := by
  induction n generalizing i with
  | zero => exact eq i (by omega)
  | succ n ih =>
    simp only [diff]
    rw [ih (i:=i+1) (by omega),ih (i:=i) (by omega)]

lemma diff_add (n : ℕ) (f g : ℕ → ℤ) (i : ℕ) :
    diff n (fun i => f i+g i) i = diff n f i + diff n g i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [diff,ih];ring

lemma diff_sub (n : ℕ) (f g : ℕ → ℤ) (i : ℕ) :
    diff n (fun i => f i-g i) i = diff n f i - diff n g i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [diff,ih];ring

lemma diff_scale (n : ℕ) (a : ℤ) (f : ℕ → ℤ) (i : ℕ) :
    diff n (fun i => a*f i) i = a*diff n f i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [diff,ih];ring

lemma diff_shift (n : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    diff n (shift f) i = diff n f (i+1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [diff,ih]

lemma diff_delta (n : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    diff n (delta f) i = diff (n+1) f i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [diff,ih,ih];rfl

lemma diff_constant (d : ℕ) (a : ℤ) (i : ℕ) :
    diff (d+1) (fun _ => a) i = 0 := by
  induction d generalizing i with
  | zero => simp [diff]
  | succ d ih => rw [diff,ih,ih,sub_self]

lemma Lead.delta (h : Lead (d+1) k f a) : Lead d (k-1) (RankinAP.delta f) a := by
  intro i hi
  rw [diff_delta]
  exact h i (by omega)

lemma Lead.shift (h : Lead d k f a) : Lead d (k-1) (RankinAP.shift f) a := by
  intro i hi
  rw [diff_shift]
  exact h _ (by omega)

lemma Lead.down (h : Lead d k f a) : Lead d (k-1) f a := fun i hi => h i (by omega)

lemma Lead.add (h : Lead d k f a) (u : Lead d k g b) :
    Lead d k (fun i => f i+g i) (a+b) := by
  intro i hi
  rw [diff_add,h i hi,u i hi]

lemma Lead.congr (h : Lead d k f a) (u : ∀ i < k, f i = g i) : Lead d k g a := by
  intro i hi
  rw [←diff_congr d u hi,h i hi]

lemma Lead.succ (h : Lead d (k-1) (RankinAP.delta f) a) : Lead (d+1) k f a := by
  intro i hi
  rw [←diff_delta,h i (by omega)]

lemma poly_iff : Poly d k f ↔ Lead (d+1) k f 0 := by
  constructor
  · rintro ⟨a,h⟩ i hi
    rw [diff,h (i+1) (by omega),h i (by omega),sub_self]
  · intro h
    refine ⟨diff d f 0,?_⟩
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have v := h i (by omega)
      rw [diff] at v
      exact (sub_eq_zero.mp v).trans (ih (by omega))

lemma poly_constant (d k : ℕ) (a : ℤ) : Poly d k (fun _ => a) :=
  poly_iff.mpr fun i _ => diff_constant _ _ i

lemma Poly.add (h : Poly d k f) (u : Poly d k g) : Poly d k (fun i => f i+g i) := by
  obtain ⟨_,e⟩ := h
  obtain ⟨_,t⟩ := u
  exact ⟨_,e.add t⟩

lemma Poly.sub (h : Poly d k f) (u : Poly d k g) : Poly d k (fun i => f i-g i) := by
  apply poly_iff.mpr
  intro i hi
  rw [diff_sub,poly_iff.mp h i hi,poly_iff.mp u i hi,sub_self]

lemma Poly.congr (h : Poly d k f) (u : ∀ i < k, f i = g i) : Poly d k g :=
  h.imp fun _ w => w.congr u

#print axioms poly_iff
end RankinAP
