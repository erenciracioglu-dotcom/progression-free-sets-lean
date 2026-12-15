import AJShell
import Mathlib.Combinatorics.Pigeonhole
noncomputable section
namespace RankinAP
open Finset
open scoped Classical
variable {k d n m B M c : ℕ} {A : Finset ℕ}

theorem large_shell (ha : A ⊆ range M) (h : n*m^2 ≤ M) (p : 0 < M) :
    ∃ c, m^n * A.card ≤ 2*M*(shell n m c A).card := by
  let S := (univ : Finset (Word n m)) ×ˢ A
  let T := range (2*M)
  let f := fun x : Word n m × ℕ => sqSum x.1 + x.2
  have map : ∀ x ∈ S, f x ∈ T := by
    intro x hx
    have a := mem_range.mp (ha (mem_product.mp hx).2)
    exact mem_range.mpr (by unfold f; have := (sq_bound x.1).trans h; omega)
  have t0 : (0:ℕ) ∈ T := mem_range.mpr (by omega)
  obtain ⟨c,_,u⟩ := exists_max_image T (fun c => (shell n m c A).card) ⟨0,t0⟩
  refine ⟨c,?_⟩
  by_contra! bad
  have e : S.card = m^n*A.card := by simp [S,Word]
  have a : T.card * (shell n m c A).card < S.card := by rw [e]; simpa [T] using bad
  obtain ⟨y,hy,b⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to map a
  have l : (S.filter fun x => f x = y).card ≤ (shell n m y A).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      obtain ⟨o,k⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _,x.2,(mem_product.mp o).2,k⟩
    intro x hx z hz eq
    have v := (mem_filter.mp hx).2
    have w := (mem_filter.mp hz).2
    unfold f at v w
    rw [eq] at v
    exact Prod.ext eq (by omega)
  exact b.not_ge (l.trans (u y hy))

def Fits (d k N a : ℕ) :=
  ∃ A ⊆ range N, Safe d k A ∧ N ≤ A.card*a

lemma small (d k N : ℕ) (p : 0 < N) : Fits d k N N := by
  refine ⟨{0},singleton_subset_iff.mpr (mem_range.mpr p),?_,by simp⟩
  intro f h _ i hi
  simp only [mem_singleton] at h
  rw [h i hi,h 0 (by omega)]

lemma lifted {a : ℕ} (prev : Fits (2*d) k M a) (p : 0 < M) (len : 2*d < k)
    (cap : n*m^2 ≤ M) (b : 2^(d+1)*m ≤ B) :
    ∃ Y ⊆ range (B^n), Safe d k Y ∧ m^n ≤ Y.card*(2*a) := by
  obtain ⟨A,ha,safe,count⟩ := prev
  obtain ⟨c,v⟩ := large_shell ha cap p
  have smallB : m ≤ B := (Nat.le_mul_of_pos_left m (by positivity)).trans b
  refine ⟨(shell n m c A).image (code B),?_,safe.step b len,?_⟩
  · intro y hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (code_lt smallB w)
  rw [card_image_of_injective _ (code_inj smallB)]
  apply Nat.le_of_mul_le_mul_right _ p
  linarith only [Nat.mul_le_mul_left (m^n) count,Nat.mul_le_mul_right a v]

#print axioms lifted
end RankinAP
