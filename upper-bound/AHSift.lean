import AHRound
import AHBase
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}

def pick (h : G → ℝ) (b g : ℝ) {n : ℕ} (w : Fin n → G) (x : G) :=
  ∏ i, (exp (-g)*b*h (x+w i))

variable {n : ℕ}
lemma Bound.pick_nn (bh : Bound h b g) (w : Fin n → G) (x : G) :
    0 ≤ pick h b g w x :=
  prod_nonneg fun _ _ => mul_nonneg (mul_pos (exp_pos _) bh.bp).le (bh.nn _)

lemma Bound.pick_le (bh : Bound h b g) (w : Fin n → G) (x : G) :
    pick h b g w x ≤ 1 := by
  unfold pick
  apply Finset.prod_le_one₀ (fun _ _ => mul_nonneg (mul_pos (exp_pos _) bh.bp).le (bh.nn _))
  intro i _
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (bh.top _) (exp_pos _).le).trans_eq
    (by rw [←exp_add,neg_add_cancel,exp_zero])

lemma Bound.pick_sum (bh : Bound h b g) (x : G) (n : ℕ) :
    ∑ w ∈ seqs (univ : Finset G) n, pick h b g w x = (exp (-g)*b)^n := by
  unfold pick
  rw [seq_sum univ n (fun z => exp (-g)*b*h (x+z)),←mul_sum,
    show ∑ z, h (x+z) = 1 from (Equiv.sum_comp (Equiv.addLeft x) h).trans bh.one,mul_one]

lemma pick_two (h : G → ℝ) (b g : ℝ) (x y : G) (n : ℕ) :
    ∑ w ∈ seqs (univ : Finset G) n, pick h b g w x * pick h b g w y =
      ((exp (-g)*b)^n * exp (-g)^n) * kernel h b (x-y)^n := by
  simp only [pick,←prod_mul_distrib]
  rw [seq_sum univ n (fun z => exp (-g)*b*h (x+z) * (exp (-g)*b*h (y+z))),
    kernel,←diff_inner,←mul_pow,←mul_pow]
  congr 1
  unfold innerM
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {I : Type*} {X : Finset I}
theorem sift (bh : Bound h b g) (hX : X.Nonempty) (hY : Y.Nonempty) (x : I → G)
    {u v R : ℝ} (hu : 1 ≤ u) (hv : 0 ≤ v) (hr : 0 < R)
    (htiny : 40000000000 * R * v^n ≤ 1)
    (large : size X * size Y * u^n ≤ pairSum X Y (fun i j => kernel h b (x i - j)^n)) :
    ∃ U ⊆ X, ∃ V ⊆ Y, size X * exp (-(n*g))/8 ≤ size U ∧
      size Y * exp (-(n*g))/8 ≤ size V ∧
      1000000*R * badWeight U V (fun i j => kernel h b (x i-j)) (v*u) ≤ size U * size V := by
  have p := bh.bp
  obtain ⟨w,_,bw,cw,e⟩ := weight_core hX hY
    (fun w i => pick h b g w (x i)) (fun w j => pick h b g w j)
    (fun w _ i _ => bh.pick_nn w _) (fun w _ j _ => bh.pick_nn w _)
    (fun i _ j _ => bh.kn (x i-j))
    (pow_pos (mul_pos (exp_pos (-g)) p) n) (pow_pos (exp_pos (-g)) n)
    (by linarith : 0 < u) hv hr.le htiny
    (fun i _ => bh.pick_sum (x i) n) (fun j _ => bh.pick_sum j n)
    (fun i _ j _ => pick_two h b g (x i) j n) large
  have e1 : exp (-((n:ℝ)*g)) ≤ exp (-g)^n*u^n := by
    rw [←exp_nat_mul,mul_neg]
    exact le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hu)
  have a := mul_le_mul_of_nonneg_left e1 (size_nonneg X)
  have d := mul_le_mul_of_nonneg_left e1 (size_nonneg Y)
  obtain ⟨U,ux,V,vy,pu,pv,good⟩ := round_weight
    (fun i (_ : i ∈ X) => bh.pick_nn w (x i)) (fun _ _ => bh.pick_le w _)
    (fun j (_ : j ∈ Y) => bh.pick_nn w j) (fun _ _ => bh.pick_le w _)
    (fun _ _ _ _ => flag_nn _) (by linarith only [bw,a,mul_pos (size_pos.mpr hX) (exp_pos (-((n:ℝ)*g)))])
    (by linarith only [cw,d,mul_pos (size_pos.mpr hY) (exp_pos (-((n:ℝ)*g)))]) hr e
  exact ⟨U,ux,V,vy,by linarith only [pu,bw,a],by linarith only [pv,cw,d],good⟩

#print axioms sift
end ShiftRoth.Pair.Optimize

