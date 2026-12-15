import AJGrid
import WBase
noncomputable section
namespace RankinAP
open Finset
open scoped Classical
open Erdos142
variable {k j t N M : ℕ} {A : Finset ℕ}

lemma safe_shift (hk : 2 ≤ k) (h : Safe 1 k A) : APFree k (A.image Nat.succ) := by
  intro a d hd mem
  have get (i : ℕ) (hi : i < k) : (a-1) + i*d ∈ A := by
    obtain ⟨x,hx,w⟩ := mem_image.mp (mem i hi)
    obtain ⟨y,_,v⟩ := mem_image.mp (mem 0 (by omega))
    rw [zero_mul] at v
    rw [show a-1+i*d=x by omega]
    exact hx
  have p : Poly 1 k (fun i => ((a-1+i*d : ℕ):ℤ)) := by
    refine ⟨d,?_⟩
    intro i _
    simp only [diff]
    push_cast
    ring
  have e := h _ get p 1 (by omega)
  simp at e
  omega

lemma card_bound (hk : 2 ≤ k) (h : Fits 1 k M t) : M ≤ r k M*t := by
  obtain ⟨A,hA,safe,card⟩ := h
  have sub : A.image Nat.succ ⊆ Icc 1 M := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_Icc.mpr ⟨by omega,mem_range.mp (hA hx)⟩
  have v := le_r sub (safe_shift hk safe)
  rw [card_image_of_injective _ Nat.succ_injective] at v
  exact card.trans (Nat.mul_le_mul_right t v)

lemma blocks (k N t : ℕ) : r k (N*t) ≤ t*r k N := by
  induction t with
  | zero => simpa using r_le k 0
  | succ t ih =>
    rw [Nat.mul_succ,Nat.succ_mul]
    exact (r_add_le k _ _).trans (Nat.add_le_add_right ih _)

lemma compare (k : ℕ) (p : 0 < N) (le : N ≤ M) : N*r k M ≤ 2*M*r k N := by
  have h := Nat.mod_add_div M N
  have v := Nat.mod_lt M p
  have lo : M ≤ N*(M/N+1) := by rw [Nat.mul_succ];omega
  have hi : N*(M/N+1) ≤ 2*M := by rw [Nat.mul_succ];omega
  calc
    _ ≤ N*((M/N+1)*r k N) := Nat.mul_le_mul_left _ ((r_mono_right k lo).trans (blocks _ _ _))
    _ ≤ _ := by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ hi

theorem rankin (len : 2^j < k) (big : 2^j+1 ≤ t) (p : 0 < N) (ub : N ≤ grid t j) :
    N ≤ 2*cost (2^j+1) t j * r k N := by
  have hk : 2 ≤ k := by have h : 1 ≤ 2^j := one_le_pow₀ (by decide); omega
  have b := card_bound hk (grid_fit (d:=1) (j:=j) (by simpa using len)
    (by simp : 2^j*1+1 ≤ 2^j+1) big)
  have cap := compare k p ub
  apply Nat.le_of_mul_le_mul_left _ (p.trans_le ub)
  linarith only [Nat.mul_le_mul_right N b,Nat.mul_le_mul_right (cost (2^j+1) t j) cap]

#print axioms rankin
end RankinAP
