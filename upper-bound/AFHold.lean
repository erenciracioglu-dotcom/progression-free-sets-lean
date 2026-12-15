import AFRare
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G H : Type*} {A : Finset G} {B : ℝ}

lemma exp_slack {c : ℝ} (h : 20 ≤ c) (hb : 1 ≤ B) :
    exp (-((c+50)*B)) ≤ exp (-(50*B))*(1/10) := by
  have t : 10 ≤ exp (c*B) := by
    have p := mul_le_mul h hb (by norm_num : (0:ℝ) ≤ 1) (by linarith)
    linarith only [p,add_one_le_exp (c*B)]
  apply le_of_mul_le_mul_left _ (exp_pos (c*B))
  rw [←exp_add,show c*B + -((c+50)*B) = -(50*B) by ring]
  linarith only [mul_le_mul_of_nonneg_right t (exp_pos (-(50*B))).le]

lemma event_reduce (ha : A.Nonempty) (hb : 1 ≤ B) {f : G → ℝ} (n : ∀ x ∈ A, 0 ≤ f x)
    (h : avg A f ≤ exp (-(80*B))) :
    avg A (fun x => flag (¬f x ≤ exp (-(50*B)))) ≤ 1/10 := by
  apply below_markov ha (exp_pos _) n
  exact h.trans (by norm_num; convert exp_slack (show (20:ℝ) ≤ 30 by norm_num) hb using 1; norm_num)

lemma retain (ha : A.Nonempty) {p q : G → Prop} (h : avg A (fun x => flag (¬p x)) ≤ 1/10)
    (g : avg A (fun x => flag (¬q x)) ≤ 1/10) :
    ∃ Z ⊆ A, Z.Nonempty ∧ size A/2 ≤ size Z ∧ ∀ x ∈ Z, p x ∧ q x := by
  have a := union2 ha p q
  have b := half_filter ha (p:=fun x => p x ∧ q x) (by linarith)
  exact ⟨_,filter_subset _ _,size_pos.mp ((half_pos (size_pos.mpr ha)).trans_le b),b,
    fun _ hx => (mem_filter.mp hx).2⟩

variable [AddCommGroup G] {S T M P Q V W X : Finset G} {θ : ℝ} {m : ℕ} {d : G}

def Fits (S T M W V : Finset G) (θ c : ℝ) (x : G) (P Q : Finset G) :=
  P ⊆ T ∧ Q ⊆ M ∧ Paid (size T) (size P) c ∧ Paid (size M) (size Q) c ∧
    (∀ y ∈ P, y+x ∈ W) ∧ (∀ z ∈ Q, z+x ∈ V) ∧ failFrac S P Q ≤ θ

lemma outside_nn (S P W M : Finset G) (d : G) : 0 ≤ outside S P W M d :=
  avg_nonneg fun _ _ => avg_nonneg fun _ _ => flag_nn _

theorem compress_one (hp : P.Nonempty) (hq : Q.Nonempty) (ht : T.Nonempty) (hm : M.Nonempty)
    (th : 0 < θ) (up : θ ≤ 1/1000000) (hb : 1 ≤ B) (h : B ≤ (m:ℝ)*θ)
    (wide : Wide S T M P Q θ B m d)
    (a : outside S P W M d ≤ exp (-(80*B)))
    (b : outside S Q V T d ≤ exp (-(80*B))) :
    ∃ U R, Fits S P Q W V (100000*θ) (3000*B) d U R := by
  have mp : 0 < m := Nat.cast_pos.mp
    (pos_of_mul_pos_left (by linarith : 0 < (m:ℝ)*θ) th.le)
  have e := event_reduce hm hb (f:=fun z => avg P (spr S W d z))
    (fun _ _ => avg_nonneg fun _ _ => flag_nn _) a
  have f := event_reduce ht hb (f:=fun y => avg Q (spr S V d y))
    (fun _ _ => avg_nonneg fun _ _ => flag_nn _) b
  obtain ⟨⟨z,y⟩,_,r,g,t⟩ : ∃ r ∈ M ×ˢ T, avg P (spr S W d r.1) ≤ exp (-(50*B)) ∧
        avg Q (spr S V d r.2) ≤ exp (-(50*B)) ∧
        exp (-((m:ℝ)*B)) ≤ prob S P Q θ m (offset d r) := by
    by_contra! no
    let H := fun z => flag (¬ avg P (spr S W d z) ≤ exp (-(50*B)))
    let K := fun y => flag (¬ avg Q (spr S V d y) ≤ exp (-(50*B)))
    have g : 3/4 ≤ avg (M ×ˢ T) (fun r => H r.1+K r.2) := by
      apply le_trans wide
      apply avg_mono
      intro r hr
      have n1 : 0 ≤ H r.1 := flag_nn _
      have n2 : 0 ≤ K r.2 := flag_nn _
      by_cases i : avg P (spr S W d r.1) ≤ exp (-(50*B))
      · by_cases j : avg Q (spr S V d r.2) ≤ exp (-(50*B))
        · rw [flag_zero (no r hr i j).not_ge]
          exact add_nonneg n1 n2
        exact (flag_le _).trans (by linarith only [show K r.2=1 from flag_one j,n1])
      exact (flag_le _).trans (by linarith only [show H r.1=1 from flag_one i,n2])
    rw [avg_add (M ×ˢ T) (fun r => H r.1) (fun r => K r.2),pair_avg_eq,pair_avg_eq] at g
    simp only [avg_const ht,avg_const hm,H,K] at g
    linarith only [e,f,g]
  have lower := many_lists hp hq mp hb r g t
  obtain ⟨U,R,a1,b1,x,y,c1,c2,p⟩ := rectangle hp hq (bad_nn _) (bad_le _) th up hb h lower
  exact ⟨U,R,a1,b1,c1,c2,x,y,p⟩

theorem compress (hp : P.Nonempty) (hq : Q.Nonempty) (ht : T.Nonempty) (hm : M.Nonempty)
    (hx : X.Nonempty) (th : 0 < θ) (up : θ ≤ 1/1000000) (hb : 1 ≤ B) (h : B ≤ (m:ℝ)*θ)
    (wide : ∀ d ∈ X, Wide S T M P Q θ B m d)
    (a : avg X (outside S P W M) ≤ exp (-(100*B)))
    (b : avg X (outside S Q V T) ≤ exp (-(100*B))) :
    ∃ Z ⊆ X, Z.Nonempty ∧ size X/2 ≤ size Z ∧
      ∀ d ∈ Z, ∃ U R, Fits S P Q W V (100000*θ) (3000*B) d U R := by
  have low : exp (-(100*B)) ≤ exp (-(80*B))*(1/10) := by
    have m : 10 ≤ exp (20*B) := by linarith [add_one_le_exp (20*B)]
    apply le_of_mul_le_mul_left _ (exp_pos (20*B))
    rw [←exp_add,show 20*B+ -(100*B) = -(80*B) by ring]
    linarith only [mul_le_mul_of_nonneg_right m (exp_pos (-(80*B))).le]
  have a1 := below_markov hx (exp_pos _) (fun d _ => outside_nn S P W M d) (a.trans low)
  have b1 := below_markov hx (exp_pos _) (fun d _ => outside_nn S Q V T d) (b.trans low)
  obtain ⟨Z,sub,n,c,u⟩ := retain hx a1 b1
  exact ⟨Z,sub,n,c,fun d hd => compress_one hp hq ht hm th up hb h (wide d (sub hd))
    (u d hd).1 (u d hd).2⟩

#print axioms compress
end ShiftRoth.Pair
