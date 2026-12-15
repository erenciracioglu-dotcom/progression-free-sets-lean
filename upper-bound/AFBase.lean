import AEStrong
import AELoss
import AESift
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G H : Type*} {P : Finset G} {Q : Finset H} {n m : ℕ}

lemma seq_ne (h : P.Nonempty) (m : ℕ) : (seqs P m).Nonempty :=
  size_pos.mp (by rw [size_seqs]; exact pow_pos (size_pos.mpr h) _)

lemma pair_avg_eq (P : Finset G) (Q : Finset H) (F : G × H → ℝ) :
    avg (P ×ˢ Q) F = avg P (fun y => avg Q (fun z => F (y,z))) := by
  simp only [avg,size_product,sum_product,div_eq_mul_inv,←sum_mul]
  ring

lemma emp_eq (h : 0 < m) (s : Fin m → G) (c : ℝ) :
    empirical s (fun _ => c) = c :=
  avg_const ⟨⟨0,h⟩,mem_univ _⟩ _

lemma seq_power (P : Finset G) (m : ℕ) (f : G → ℝ) :
    avg (seqs P m) (fun v => ∏ i, f (v i)) = (avg P f)^m := by
  simp only [avg,size_seqs,seq_sum,div_pow]

def put (y : G) (v : Fin n → G) := Fin.cons (α:=fun _ : Fin (n+1) => G) y v

lemma decompose (P : Finset G) (n : ℕ) (f : (Fin (n+1) → G) → ℝ) :
    avg (seqs P (n+1)) f = avg (seqs P n) (fun v => avg P (fun y => f (put y v))) := by
  rw [←pair_avg_eq (seqs P n) P (fun z => f (put z.2 z.1))]
  unfold avg
  have h : size (seqs P (n+1)) = size (seqs P n ×ˢ P) := by
    rw [size_product,size_seqs,size_seqs,pow_succ]
  rw [h]
  congr 1
  symm
  refine sum_bij' (fun p _ => put p.2 p.1) (fun v _ => (Fin.tail v, v 0)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    refine mem_seqs.mpr (fun i => ?_)
    induction i using Fin.cases with
    | zero => simpa [put] using b
    | succ i => simpa [put] using mem_seqs.mp a i
  · intro v hv
    exact mem_product.mpr ⟨mem_seqs.mpr (fun i => mem_seqs.mp hv i.succ),mem_seqs.mp hv 0⟩
  · intro p _
    simp [put]
  · intro v _
    exact Fin.cons_self_tail _
  exact fun _ _ => rfl

lemma fin_ne (hm : 0 < m) : (univ : Finset (Fin m)).Nonempty :=
  ⟨⟨0,hm⟩,mem_univ _⟩

lemma avg_div (P : Finset G) (f : G → ℝ) (b : ℝ) :
    avg P (fun x => f x / b) = avg P f / b := by
  simp only [div_eq_mul_inv,avg_mul]

lemma avg_scale (P : Finset G) (f : G → ℝ) (c : ℝ) :
    avg P (fun i => c*f i) = c*avg P f := mul_avg _ _ _

lemma avg_filter (P : Finset G) (f : G → ℝ) (p : G → Prop) [DecidablePred p] :
    avg P (fun x => flag (p x)*f x) = (∑ x ∈ P.filter p, f x)/size P := by
  unfold avg
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

lemma mean_witness (hp : P.Nonempty) {f : G → ℝ} {b : ℝ} (h : b ≤ avg P f) :
    ∃ x ∈ P, b ≤ f x := by
  obtain ⟨x,hx,t⟩ := exists_max_image P f hp
  exact ⟨x,hx,h.trans (avg_upper hp t)⟩

lemma avg_prop_le (P : Finset G) {p : G → Prop} {f : G → ℝ} (nn : ∀ x ∈ P, 0 ≤ f x)
    {q : ℝ} (h : ∀ x ∈ P, p x → q ≤ f x) :
    q * avg P (fun x => flag (p x)) ≤ avg P f := by
  rw [←mul_avg]
  apply avg_mono
  intro x hx
  by_cases u : p x
  · rw [flag_one u,mul_one]
    exact h x hx u
  rw [flag_zero u,mul_zero]
  exact nn _ hx

lemma avg_compl (hp : P.Nonempty) (p : G → Prop) :
    avg P (fun x => flag (¬ p x)) = 1 - avg P (fun x => flag (p x)) := by
  rw [←avg_const hp 1,←avg_sub]
  apply avg_congr
  intro x _
  by_cases h : p x <;> simp [h]

lemma avg_of_average (hp : P.Nonempty) {f : G → ℝ} :
    avg P f * size P = ∑ i ∈ P, f i := by rw [mul_comm,size_avg hp]

#print axioms decompose
end ShiftRoth.Pair
