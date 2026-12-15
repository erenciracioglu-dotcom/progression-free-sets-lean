import AHBase
import AECorr
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {I J : Type*} {W : Finset J} {X : Finset I}

lemma avg_sq (hx : X.Nonempty) (f : I → ℝ) :
    (avg X f)^2 ≤ avg X (fun i => (f i)^2) := by
  have b : 0 ≤ avg X (fun i => (f i)^2-2*avg X f*f i+(avg X f)^2) :=
    avg_nonneg (fun i _ => by nlinarith only [sq_nonneg (f i-avg X f)])
  rw [avg_add,avg_sub,mul_avg,avg_const hx] at b
  linarith

lemma avg_inter (hx : X.Nonempty) (S : I → Finset J) {u : ℝ}
    (ss : ∀ x ∈ X, S x ⊆ W) (large : ∀ x ∈ X, u ≤ size (S x)) (pu : 0 < u) :
    u^2/size W ≤ avg X (fun x => avg X (fun y => size (S x ∩ S y))) := by
  classical
  let f := fun z => avg X (fun x => flag (z ∈ S x))
  obtain ⟨x,hx'⟩ := hx
  have pw := pu.trans_le ((large x hx').trans (size_mono (ss x hx')))
  have w := size_pos.mp pw
  have lo : u ≤ ∑ z ∈ W, f z := by
    unfold f
    rw [sum_avg]
    apply avg_lower ⟨_,hx'⟩
    intro a ha
    rw [sum_flag]
    have e : W.filter (fun z => z ∈ S a) = S a := by
      ext
      simp only [mem_filter]
      exact and_iff_right_of_imp (@ss a ha _)
    rw [e]
    exact large a ha
  have e : (∑ z ∈ W, (f z)^2) = avg X (fun x => avg X (fun y => size (S x ∩ S y))) := by
    have ee (z : J) : (f z)^2 = avg X (fun x => avg X
        (fun y => flag (z ∈ S x ∩ S y))) := by
      simp only [mem_inter,flag_and,mul_avg,avg_mul,f,sq]
    simp_rw [ee]
    rw [sum_avg]
    apply avg_congr
    intro a ha
    rw [sum_avg]
    apply avg_congr
    intro b _
    rw [sum_flag]
    have e : W.filter (fun z => z ∈ S a ∩ S b) = S a ∩ S b := by
      ext z
      rw [mem_filter]
      exact and_iff_right_of_imp fun i => ss a ha (mem_inter.mp i).1
    rw [e]
  rw [←e]
  have z := avg_sq w f
  unfold avg at z
  rw [div_pow] at z
  apply (div_le_iff₀ pw).mpr
  apply (pow_le_pow_left₀ pu.le lo 2).trans
  rw [div_le_div_iff₀ (sq_pos_of_pos pw) pw] at z
  apply le_of_mul_le_mul_right _ pw
  linarith only [z]

theorem overlaps (hx : X.Nonempty) (S : I → Finset J) {p K : ℝ}
    (ss : ∀ x ∈ X, S x ⊆ W) (large : ∀ x ∈ X, Paid p (size (S x)) K)
    (upper : ∀ x ∈ X, size (S x) ≤ p)
    (pk : 1 ≤ K) (pp : 0 < p) (c : Paid (size W) p K) :
    ∃ a ∈ X, ∃ Z ⊆ X, Z.Nonempty ∧ Paid (size X) (size Z) (4*K) ∧
      ∀ x ∈ Z, Paid p (size (S x ∩ S a)) (4*K) := by
  classical
  have sp : 0 < exp (-K)*p := mul_pos (exp_pos _) pp
  have l := fun x hx => Paid.neg_bound.mp (large x hx)
  have e := avg_inter hx S ss l sp
  obtain ⟨u,hu⟩ := hx
  have pw := sp.trans_le ((l u hu).trans (size_mono (ss u hu)))
  have w : 2*exp (-(4*K))*p ≤ (exp (-K)*p)^2/size W := by
    apply (le_div_iff₀ pw).mpr
    apply (mul_le_mul_of_nonneg_left c.le_exp (by positivity : 0 ≤ 2*exp (-(4*K))*p)).trans
    rw [show 2*exp (-(4*K))*p*(exp K*p)=2*(exp (-(4*K))*exp K)*p^2 by ring,
      ←exp_add, mul_pow,←exp_nat_mul]
    norm_num
    have a : 2 ≤ exp K := by linarith [add_one_le_exp K]
    have h := mul_le_mul_of_nonneg_right a
      (mul_nonneg (exp_pos (-(4*K)+K)).le (sq_nonneg p))
    rw [←mul_assoc,←mul_assoc,←exp_add,show K+(-(4*K)+K)=-(2*K) by ring] at h
    linarith only [h]
  obtain ⟨a,ha,v⟩ := mean_witness (show X.Nonempty from ⟨_,hu⟩) (w.trans e)
  let Z := X.filter fun x => Paid p (size (S x ∩ S a)) (4*K)
  have eq : ∀ x ∈ X, size (S a ∩ S x) ≤ exp (-(4*K))*p + flag (x ∈ Z)*p := by
    intro x h
    by_cases i : x ∈ Z
    · rw [flag_one i,one_mul]
      exact (size_mono inter_subset_left).trans ((upper a ha).trans (le_add_of_nonneg_left (by positivity)))
    rw [flag_zero i,zero_mul,add_zero,inter_comm]
    exact le_of_not_ge (fun b => i (mem_filter.mpr ⟨h,Paid.neg_bound.mpr b⟩))
  have nb : Paid (size X) (size Z) (4*K) := by
    have d := v.trans (avg_mono eq)
    rw [avg_add,avg_const ⟨a,ha⟩,avg_mul,avg_flag] at d
    have z : X.filter (fun x => x ∈ Z) = Z := by
      ext
      rw [mem_filter]
      exact and_iff_right_of_imp fun i => (mem_filter.mp i).1
    rw [z] at d
    rw [Paid.neg_bound,←le_div_iff₀ (size_pos.mpr ⟨a,ha⟩)]
    exact le_of_mul_le_mul_right (by linarith only [d]) pp
  exact ⟨a,ha,Z,filter_subset _ _,size_pos.mp (nb.pos (size_pos.mpr ⟨a,ha⟩)),nb,
    fun _ i => (mem_filter.mp i).2⟩

#print axioms overlaps
end ShiftRoth.Pair.Optimize

