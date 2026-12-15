import AFWeights
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical

variable {G H : Type*} {P : Finset G} {Q : Finset H}
variable {m : ℕ} {θ B : ℝ}

lemma weight_select (hq : Q.Nonempty) {f g : H → ℝ}
    (fn : ∀ z ∈ Q, 0 ≤ f z) (fu : ∀ z ∈ Q, f z ≤ 1) (gn : ∀ z ∈ Q, 0 ≤ g z)
    (h : avg Q (fun z => f z*g z) ≤ 4/5* avg Q f) :
    avg Q f*size Q ≤ 10*size (Q.filter (fun z => g z ≤ 9/10)) := by
  have a : avg Q (fun z => 9/10*f z) ≤
      avg Q (fun z => f z*g z+flag (g z ≤ 9/10)) := by
    apply avg_mono
    intro z hz
    by_cases b : g z ≤ 9/10
    · rw [flag_one b]
      linarith only [fu z hz,mul_nonneg (fn _ hz) (gn _ hz)]
    rw [flag_zero b]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge b) (fn _ hz)]
  rw [mul_avg,avg_add Q (fun z => f z*g z) (fun z => flag (g z ≤ 9/10)),avg_flag] at a
  have b : avg Q f/10 ≤ size (Q.filter fun z => g z ≤ 9/10)/size Q := by
    linarith only [a,h]
  linarith only [(le_div_iff₀ (size_pos.mpr hq)).mp b]

def miss (p : G → Prop) (y : G) := flag (¬p y)
def loss (p : G → Prop) (q : H → Prop) (bad : G → H → ℝ) (θ : ℝ) (y : G) (z : H) :=
  miss p y + miss q z + bad y z/(1000*θ)

lemma loss_small {p : G → Prop} {q : H → Prop} {bad : G → H → ℝ}
    (hp : 0 < θ) (ht : θ ≤ 1/1000000) (hB : 1 ≤ B) (h : B ≤ (m:ℝ)*θ)
    {y : G} {z : H} (b : bad y z ≤ 1) :
    (100*B/(m:ℝ))*loss p q bad θ y z ≤ 1/5 := by
  have bm : 0 < (m:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (m:ℝ)*θ) hp.le
  have pb : 0 < B := by linarith
  unfold loss miss
  have w : bad y z/(1000*θ) ≤ 1/(1000*θ) := div_le_div_of_nonneg_right b (by positivity)
  have v : 100*B/(m:ℝ) ≤ 100*θ := (div_le_iff₀ bm).mpr (by linarith)
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (flag_le _) (flag_le _)) w)
    (by positivity : 0 ≤ 100*B/(m:ℝ))).trans
  apply (mul_le_mul_of_nonneg_right v (by positivity)).trans
  field_simp
  nlinarith

def Listed (p : G → Prop) (q : H → Prop) (bad : G → H → ℝ) (θ : ℝ)
    (u : Fin m → G) (v : Fin m → H) :=
  empirical u (miss p) ≤ 1/5 ∧ empirical v (miss q) ≤ 1/5 ∧ rectangleTest bad u v ≤ 4*θ

lemma list_loss {p : G → Prop} {q : H → Prop} {bad : G → H → ℝ}
    (th : 0 < θ) (hm : 0 < m) {u : Fin m → G} {v : Fin m → H}
    (ev : Listed p q bad θ u v) : rectangleTest (loss p q bad θ) u v ≤ 1/2 := by
  obtain ⟨a,b,c⟩ := ev
  have d : rectangleTest bad u v/(1000*θ) ≤ 4/1000 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold rectangleTest empirical loss at *
  simp only [avg_add,avg_const (fin_ne hm),avg_div]
  linarith only [a,b,d]

theorem rectangle (hp : P.Nonempty) (hq : Q.Nonempty)
    {p : G → Prop} {q : H → Prop} {bad : G → H → ℝ}
    (bn : ∀ y z, 0 ≤ bad y z) (bu : ∀ y z, bad y z ≤ 1)
    (th : 0 < θ) (ht : θ ≤ 1/1000000) (hb : 1 ≤ B) (hm : B ≤ (m:ℝ)*θ)
    (lb : exp (-(2*(m:ℝ)*B)) ≤ avg (seqs P m) (fun u =>
        avg (seqs Q m) (fun v => flag (Listed p q bad θ u v)))) :
    ∃ U V, U ⊆ P ∧ V ⊆ Q ∧ (∀ y ∈ U, p y) ∧ (∀ z ∈ V, q z) ∧
      Paid (size P) (size U) (3000*B) ∧ Paid (size Q) (size V) (3000*B) ∧
      avg U (fun y => avg V (bad y)) ≤ 100000*θ := by
  let d := loss p q bad θ
  have dn (y : G) (z : H) : 0 ≤ d y z := add_nonneg (add_nonneg (flag_nn _) (flag_nn _))
    (div_nonneg (bn y z) (by positivity))
  have bm : 0 < (m:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (m:ℝ)*θ) th.le
  have bp : 0 < B := by linarith
  have ms : (m:ℝ)*(100*B/(m:ℝ)) = 100*B := mul_div_cancel₀ _ bm.ne'
  obtain ⟨f,fn,fu,lo,card⟩ := rectangle_weights hp hq (Nat.cast_pos.mp bm) hb
    (by positivity) ms (d:=d) (fun y _ z _ => dn y z)
    (fun y _ z _ => loss_small th ht hb hm (bu y z)) (fun _ _ _ _ => list_loss th (Nat.cast_pos.mp bm)) lb
  let U := lowRows P Q d f
  have cs : Paid (size P) (size U) (100*B) := Paid.neg_bound.mpr card
  have ne := size_pos.mp (cs.pos (size_pos.mpr hp))
  have low (y) (hy : y ∈ U) : avg Q (fun z => f z*d y z) ≤ 4/5*avg Q f :=
    (mem_filter.mp hy).2
  let g := fun z => avg U (fun y => d y z)
  have w : avg Q (fun z => f z*g z) ≤ 4/5*avg Q f := by
    dsimp only [g]
    simp_rw [←mul_avg]
    rw [avg_swap,mul_avg Q (4/5)]
    exact avg_upper ne low
  let V := Q.filter fun z => g z ≤ 9/10
  have sizeV : avg Q f*size Q ≤ 10*size V :=
    weight_select hq fn fu (fun z _ => avg_nonneg (fun y _ => dn y z)) w
  have cv : Paid (size Q) (size V) (3000*B) := by
    have pr : Paid (size Q) (avg Q f*size Q) (500*B) :=
      Paid.neg_bound.mpr (mul_le_mul_of_nonneg_right lo (size_nonneg _))
    have pc : Paid (avg Q f*size Q) (size V) 10 := Paid.by_factor (size_nonneg _) sizeV (by norm_num)
    exact (pr.trans pc).relax (size_nonneg _) (by linarith)
  have nv := size_pos.mp (cv.pos (size_pos.mpr hq))
  refine ⟨U,V,filter_subset _ _,filter_subset _ _,?_,?_,cs.relax (size_nonneg _) (by linarith),cv,?_⟩
  · intro y hy
    by_contra b
    have a : avg Q f ≤ avg Q (fun z => f z * d y z) := by
      apply avg_mono
      intro z hz
      apply le_mul_of_one_le_right (fn _ hz)
      unfold d loss miss
      rw [flag_one b]
      exact le_trans (le_add_of_nonneg_right (flag_nn _))
        (le_add_of_nonneg_right (div_nonneg (bn _ _) (by positivity)))
    linarith only [a,low y hy,lo,exp_pos (-(500*B))]
  · intro z hz
    by_contra b
    have a : 1 ≤ g z := by
      apply avg_lower ne
      intro y _
      unfold d loss miss
      rw [flag_one b]
      exact le_trans (le_add_of_nonneg_left (flag_nn _))
        (le_add_of_nonneg_right (div_nonneg (bn _ _) (by positivity)))
    exact (show ¬ g z ≤ 9/10 by linarith) (mem_filter.mp hz).2
  rw [avg_swap]
  apply avg_upper nv
  intro z hz
  have a : avg U (fun y => bad y z)/(1000*θ) ≤ g z := by
    rw [←avg_div]
    exact avg_mono fun _ _ => le_add_of_nonneg_left (add_nonneg (flag_nn _) (flag_nn _))
  have t : avg U (fun y => bad y z)/(1000*θ) ≤ 9/10 := a.trans (mem_filter.mp hz).2
  linarith only [(div_le_iff₀ (show 0 < 1000*θ by positivity)).mp t,th]

#print axioms rectangle
end ShiftRoth.Pair
