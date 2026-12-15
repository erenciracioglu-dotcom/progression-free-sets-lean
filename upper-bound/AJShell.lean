import AJDigits
noncomputable section
namespace RankinAP
open Finset
open scoped Classical
variable {k d n m B M c : ℕ} {A : Finset ℕ}

def Safe (d k : ℕ) (A : Finset ℕ) :=
  ∀ f : ℕ → ℕ, (∀ i < k, f i ∈ A) → Poly d k (fun i => (f i:ℤ)) → ∀ i < k, f i = f 0

def sqSum (w : Word n m) := ∑ t, (w t).val^2

def shell (n m c : ℕ) (A : Finset ℕ) := (univ : Finset (Word n m)).filter
    fun w => ∃ a ∈ A, sqSum w + a = c

lemma sq_bound (w : Word n m) : sqSum w ≤ n*m^2 := by
  have t := sum_le_sum (s:=univ) (f:=fun i => (w i).val^2)
    (g:=fun _ => m^2) (fun i _ => Nat.pow_le_pow_left (w i).isLt.le 2)
  simpa [sqSum] using t

lemma coord_flat (u : 2^(d+1)*m ≤ B) (len : 2*d < k)
    (w : ℕ → Word n m) (ha : Safe (2*d) k A)
    (good : ∀ i < k, w i ∈ shell n m c A)
    (p : Poly d k (fun i => (code B (w i):ℤ))) : ∀ i < k, w i = w 0 := by
  let x := fun t i => ((w i t).val:ℤ)
  have px : ∀ t, Poly d k (x t) := entries w u p
  let f := fun i => c - sqSum (w i)
  have get (i : ℕ) (hi : i < k) : f i ∈ A ∧ (f i:ℤ) = c - energy x i := by
    obtain ⟨a,hw,h⟩ := (mem_filter.mp (good i hi)).2
    have sum : energy x i = (sqSum (w i) : ℤ) := by
      unfold energy x sqSum
      push_cast
      rfl
    rw [sum,show f i = a by unfold f; omega]
    exact ⟨hw,by omega⟩
  have poly : Poly (2*d) k (fun i => (f i:ℤ)) :=
    ((poly_constant _ _ (c:ℤ)).sub (energy_poly px)).congr fun i hi => (get i hi).2.symm
  have flat := ha f (fun i hi => (get i hi).1) poly
  have z : Flat k (energy x) := by
    intro i hi
    have t := (get i hi).2
    rw [flat i hi] at t
    linarith only [t,(get 0 (by omega)).2]
  intro i hi
  funext t
  have b := rigidity len px z t i hi
  unfold x at b
  exact Fin.ext (by exact_mod_cast b)

lemma Safe.step (ha : Safe (2*d) k A) (u : 2^(d+1)*m ≤ B) (len : 2*d < k) :
    Safe d k ((shell n m c A).image (code B)) := by
  intro f ft p
  obtain ⟨w0,h0,_⟩ := mem_image.mp (ft 0 (by omega))
  have h (i : ℕ) : ∃ w : Word n m, i < k → w ∈ shell n m c A ∧ code B w = f i := by
    by_cases l : i < k
    · obtain ⟨w,m,e⟩ := mem_image.mp (ft i l)
      exact ⟨w,fun _ => ⟨m,e⟩⟩
    exact ⟨w0,fun hi => (l hi).elim⟩
  choose w hw using h
  have v := p.congr (g:=fun i => (code B (w i):ℤ)) fun i hi => by rw [(hw i hi).2]
  have eq := coord_flat u len w ha (fun i hi => (hw i hi).1) v
  intro i hi
  rw [←(hw i hi).2,eq i hi,(hw 0 (by omega)).2]

#print axioms Safe.step
end RankinAP
