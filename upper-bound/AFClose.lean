import AFPack
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical


lemma two_sample {c d q x y v w : ℝ} {m n : ℕ} (qp : 0 < q) (yp : 0 ≤ y)
    (v0 : 0 ≤ v) (w0 : 0 ≤ w) (p : Paid v q c) (r : Paid w q d)
    (h : x * (q^m/2*(q^n/2)) ≤ (v^m * w^n) * y) :
    Paid x y (4 + (m*c+n*d)) := by
  have h1 : x * (q^m/2*(q^n/2)) ≤ (exp (m*c)*q^m * (exp (n*d)*q^n)) * y :=
    h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (p.pow v0 m) (r.pow w0 n) (pow_nonneg w0 n) (by positivity)) yp)
  unfold Paid
  rw [exp_add,exp_add]
  apply le_of_mul_le_mul_right _ (show 0 < q^m/2*(q^n/2) by positivity)
  apply h1.trans
  have a : 4 ≤ exp 4 := by linarith [add_one_le_exp 4]
  linarith only [mul_le_mul_of_nonneg_right a
    (show 0 ≤ exp (m*c)*exp (n*d)*q^m*q^n*y by positivity)]

lemma final_numeric {X Y J : ℝ} {m : ℕ} (hy : 0 ≤ Y) (hj : 100 ≤ J)
    (h : Paid X Y (2*J)) (hm : 10^15*J ≤ (m:ℝ)) :
    2 * X * (2 * exp (-(m:ℝ)*δ^2)) ≤ δ * Y := by
  have z := cost_numeric hy hj h (c:= -(m:ℝ)*δ^2) (by unfold δ; linarith)
  unfold δ at *
  linarith

variable {G : Type*} [AddCommGroup G] {S Q D T M : Finset G}
  {θ c C h J : ℝ}

theorem close (p : Packed S Q T M θ c C h) (ht : T.Nonempty) (hm : M.Nonempty)
    (g : Zone D Q T M) (s : Sym Q) (hJ : 100 ≤ J) (hC : 100 ≤ C)
    (hc : 0 ≤ c) (l : c ≤ J) (r : c ≤ C) (th : θ ≤ 1/1000000)
    (d : Paid (size D) (size M) J) :
    Match S Q T M c (h+4+2*10^15*(J*c+C*(C+c))) := by
  obtain ⟨X,W,V,f⟩ := p
  obtain ⟨hw,_,P,R,src⟩ := f.sources ht hm
  obtain ⟨m,pm,lm,um⟩ := ceil_cost (b:=1) (a:=10^15*J) (by norm_num) (by linarith)
  obtain ⟨n,pn,ln,un⟩ := ceil_cost (b:=1) (a:=10^15*C) (by norm_num) (by linarith)
  simp only [mul_one] at lm um ln un
  have pl := core_pos c ht
  have pr := core_pos c hm
  have a : Paid (size M) (core c M) c := Paid.exp_mul _ _
  have b : Paid (size T) (core c T) c := Paid.exp_mul _ _
  have z1 := final_numeric pr.le hJ ((d.trans a).relax pr.le (by linarith)) lm
  have z2 := final_numeric pr.le hC ((f.right.trans a).relax pr.le (by linarith)) ln
  obtain ⟨Z,z,u,hu,k,e⟩ := unequal (S:=S) (M:=M) ht hw f.nx pm pn pl pr z1 z2 P R
    (fun x hx => by
      obtain ⟨i,j,y,w,o,q,bad⟩ := src x hx
      exact ⟨i,j,y,w,o,q,bad.trans th⟩)
    (fun _ ha _ hx _ hy => g.offsets f.whereX hx ha (mem_union.mpr (.inr hy)))
  obtain ⟨i,j,y,w,_⟩ := src u (z hu)
  obtain ⟨U,su,v,hv,eq,test⟩ := f.whereX.inside s z hu
    (f:=fun d => 9999/10000 ≤ rate S (P u) (R u) d) e
  refine ⟨P u,i,R u,j,size_pos.mp (pl.trans_le y),size_pos.mp (pr.trans_le w),
    Paid.neg_bound.mpr y,Paid.neg_bound.mpr w,U,su,v,hv,?_,test⟩
  rw [eq]
  apply (f.amount.trans (two_sample pl (size_nonneg _) (size_nonneg _)
    (size_nonneg _) b (f.left.trans b) k)).relax (size_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right um hc,
    mul_le_mul_of_nonneg_right un (show 0 ≤ C+c by linarith)]

#print axioms close
end ShiftRoth.Pair
