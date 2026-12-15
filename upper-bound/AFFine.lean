import AFPrune
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G I : Type*} [AddCommGroup G] [Fintype G]

def level (F : G → ℝ) (w : ℝ) := univ.filter (fun d => w ≤ F d)
omit [AddCommGroup G] in
@[simp] lemma mem_level {F : G → ℝ} {w : ℝ} {d : G} :
    d ∈ level F w ↔ w ≤ F d := by simp [level]

lemma corr_even (A : Finset G) (b : ℝ) (d : G) : corr A b (-d) = corr A b d := by
  unfold corr
  congr 1
  rw [←Equiv.sum_comp (Equiv.addLeft d) (fun y => mass A (-d+y)*mass A y)]
  apply sum_congr rfl
  intro y _
  change mass A (-d+(d+y))*mass A (d+y) = _
  rw [neg_add_cancel_left,mul_comm]

lemma level_sym (A : Finset G) (b w : ℝ) : Sym (level (corr A b) w) := by
  intro x hx
  rw [mem_level,corr_even]
  exact mem_level.mp hx

variable {X : Finset I} {M A : Finset G} {F : G → ℝ} {t u v b w : ℝ}
lemma bad_lim (hx : X.Nonempty) (hm : M.Nonempty) {x : I → G} (h : 1 ≤ t)
    (small : 10000000000*((10^8*t)*badWeight X M (fun i j => F (x i-j)) w) ≤ size X*size M) :
    avg X (fun i => avg M (bad (level F w) (x i))) ≤ eps t/4 := by
  have b1 : badWeight X M (fun i j => F (x i-j)) w =
      size X * size M * avg X (fun i => avg M (bad (level F w) (x i))) := by
    unfold badWeight
    rw [pair_avg hx hm]
    congr 1
    apply avg_congr
    intro i _
    apply avg_congr
    intro j _
    simp only [bad,mem_level,not_le]
  rw [b1] at small
  have h0 : 0 < t := by linarith
  have a := mul_pos (size_pos.mpr hx) (size_pos.mpr hm)
  apply le_of_mul_le_mul_left _ a
  unfold eps
  field_simp
  linarith only [small,a]

theorem sift_fine (hx : X.Nonempty) (hm : M.Nonempty) (x : I → G)
    (ha : A.Nonempty) (hb : 0 < b) (hu : 0 < u) (hv : 0 ≤ v) (h : 1 ≤ t)
    {n : ℕ} (tiny : 40000000000*(10^8*t)*v^n ≤ 1)
    (large : size X*size M*u^n ≤ pairSum X M (fun i j => corr A b (x i-j)^n)) :
    ∃ U ⊆ X, ∃ N ⊆ M, size X*((size A/b)*u)^n/8 ≤ size U ∧
      size M*((size A/b)*u)^n/8 ≤ size N ∧ Fine (level (corr A b) (v*u)) (U.image x) N t := by
  have h0 : 0 < t := by linarith
  obtain ⟨s,l,r,bad⟩ := sift_count hx hm x id ha hb hu hv (by positivity : 0 ≤ 10^8*t) tiny large
  let L := X.filter (fun i => survives A s (x i))
  let R := M.filter (fun j => survives A s j)
  have pu := pow_pos (div_pos (size_pos.mpr ha) hb) n
  have p : 0 < (size A/b)^n*u^n := mul_pos pu (pow_pos hu n)
  have pl : L.Nonempty := size_pos.mp ((div_pos (mul_pos (size_pos.mpr hx) p) (by norm_num)).trans_le l)
  have pr : R.Nonempty := size_pos.mp ((div_pos (mul_pos (size_pos.mpr hm) p) (by norm_num)).trans_le r)
  have z := bad_lim (F:=corr A b) (x:=x) (w:=v*u) pl pr h bad
  obtain ⟨U,hU,N,hN,lu,ln,ok⟩ := prune_labels (level_sym _ _ _) pl pr h z
  refine ⟨U,hU.trans (filter_subset _ _),N,hN.trans (filter_subset _ _),?_,?_,ok⟩
  · change _ ≤ size L at l
    rw [mul_pow]
    linarith only [l,lu]
  change _ ≤ size R at r
  rw [mul_pow]
  linarith only [r,ln]

#print axioms sift_fine
end ShiftRoth.Pair
