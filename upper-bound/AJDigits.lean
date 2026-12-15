import AJNorm
noncomputable section
namespace RankinAP
open Finset
open scoped Classical
variable {k d n m B : ℕ}

abbrev Word (n m : ℕ) := Fin n → Fin m

def code (B : ℕ) : {n : ℕ} → Word n m → ℕ
  | 0, _ => 0
  | _+1, w => (w 0).val+B*code B (fun i => w i.succ)

lemma code_lt (p : m ≤ B) (w : Word n m) : code B w < B^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code,pow_succ]
    have h := ih (fun i => w i.succ)
    have e := Nat.mul_le_mul_left B (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at e
    linarith only [e,(w 0).isLt,p]

lemma code_inj (p : m ≤ B) : Function.Injective (code (m:=m) (n:=n) B) := by
  induction n with
  | zero =>
    intro v w _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro v w h
    rw [code,code] at h
    have e := congrArg (· % B) h
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ((v 0).isLt.trans_le p),Nat.mod_eq_of_lt ((w 0).isLt.trans_le p)] at e
    rw [e] at h
    have pos : 0 < B := (Nat.zero_le _).trans_lt ((v 0).isLt.trans_le p)
    have t := ih (Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel h))
    funext i
    refine Fin.cases (Fin.ext e) ?_ i
    intro j
    exact congrFun t j

lemma differences (d : ℕ) (f : ℕ → ℤ) (h : ∀ i, 0 ≤ f i ∧ f i < m) (i : ℕ) :
    -(2^d*(m:ℤ)) < diff d f i ∧ diff d f i < 2^d*(m:ℤ) := by
  induction d generalizing i with
  | zero => rw [diff,pow_zero,one_mul]; have := h i; omega
  | succ d ih =>
    rw [diff,pow_succ]
    constructor <;> linarith only [(ih i).1,(ih i).2,(ih (i+1)).1,(ih (i+1)).2]

lemma cancel_digit {x y : ℤ} (p : 0 < B) (a : -(B:ℤ) < x) (b : x < B)
    (h : x + B*y = 0) : x = 0 ∧ y = 0 := by
  have by0 : (0:ℤ) < B := by exact_mod_cast p
  rcases lt_trichotomy y 0 with t|t|t
  · have q : y ≤ -1 := by omega
    nlinarith only [q,by0,h,b]
  · simp_all
  have q : 1 ≤ y := by omega
  nlinarith only [q,by0,h,a]

lemma split (f g : ℕ → ℤ) (h : ∀ i, 0 ≤ f i ∧ f i < m)
    (u : 2^(d+1)*m ≤ B) (p : Poly d k (fun i => f i+B*g i)) :
    Poly d k f ∧ Poly d k g := by
  have z : (2:ℤ)^(d+1)*m ≤ B := by exact_mod_cast u
  have b : 0 < B := by
    have h0 : 0 < m := by have := h 0; omega
    exact (show 0 < 2^(d+1)*m by positivity).trans_le u
  have e (i : ℕ) (hi : i+(d+1) < k) : diff (d+1) f i = 0 ∧ diff (d+1) g i = 0 := by
    have t := poly_iff.mp p i hi
    rw [diff_add,diff_scale] at t
    have w := differences (d+1) f h i
    exact cancel_digit b (by omega) (by omega) t
  exact ⟨poly_iff.mpr fun i hi => (e i hi).1,poly_iff.mpr fun i hi => (e i hi).2⟩

theorem entries (w : ℕ → Word n m) (u : 2^(d+1)*m ≤ B)
    (p : Poly d k (fun i => (code B (w i) : ℤ))) :
    ∀ t, Poly d k (fun i => ((w i t).val : ℤ)) := by
  induction n with
  | zero => intro t; exact Fin.elim0 t
  | succ n ih =>
    let v : ℕ → Word n m := fun i t => w i t.succ
    let f := fun i => ((w i 0).val:ℤ)
    have a : Poly d k (fun i => f i + B*(code B (v i) : ℤ)) :=
      p.congr fun i _ => by rw [code]; push_cast; rfl
    have b : ∀ i, 0 ≤ f i ∧ f i < m := by
      intro i
      unfold f
      exact ⟨by positivity,by exact_mod_cast (w i 0).isLt⟩
    obtain ⟨q,r⟩ := split _ _ b u a
    intro t
    refine Fin.cases q ?_ t
    intro j
    exact ih v r j

#print axioms entries
end RankinAP
