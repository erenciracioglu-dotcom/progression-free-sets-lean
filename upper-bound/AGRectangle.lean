import AGTune
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {G H : Type*} {P : Finset G} {Q : Finset H}
variable {m : ℕ} {θ B e : ℝ}

lemma weight_select (hq : Q.Nonempty) (h : Tune e B θ m) {f g : H → ℝ}
    (fn : ∀ z ∈ Q, 0 ≤ f z) (fu : ∀ z ∈ Q, f z ≤ 1) (gn : ∀ z ∈ Q, 0 ≤ g z)
    (est : avg Q (fun z => f z*g z) ≤ (1+18*e)*avg Q f) :
    e*avg Q f*size Q ≤ size (Q.filter (fun z => g z ≤ 1+20*e)) := by
  have pe := h.pos
  have a : avg Q (fun z => (1+20*e)*f z) ≤
      avg Q (fun z => f z*g z+2*flag (g z ≤ 1+20*e)) := by
    apply avg_mono
    intro z hz
    by_cases b : g z ≤ 1+20*e
    · rw [flag_one b]
      linarith only [mul_le_mul_of_nonneg_left (fu z hz) (show 0 ≤ 1+20*e by positivity),
        h.lim,mul_nonneg (fn _ hz) (gn _ hz)]
    rw [flag_zero b]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge b) (fn _ hz)]
  rw [mul_avg,avg_add Q (fun z => f z*g z) (fun z => 2*flag (g z ≤ 1+20*e)),mul_avg,avg_flag] at a
  apply (le_div_iff₀ (size_pos.mpr hq)).mp
  linarith only [a,est]

theorem rectangle (hp : P.Nonempty) (hq : Q.Nonempty)
    {p : G → Prop} {q : H → Prop} {bad : G → H → ℝ}
    (bn : ∀ y z, 0 ≤ bad y z) (bu : ∀ y z, bad y z ≤ 1)
    (h : Tune e B θ m)
    (lb : exp (-(2*(m:ℝ)*(e*B))) ≤ avg (seqs P m) (fun u =>
        avg (seqs Q m) (fun v => flag (Listed p q bad θ e u v)))) :
    ∃ U V, U ⊆ P ∧ V ⊆ Q ∧ (∀ y ∈ U, p y) ∧ (∀ z ∈ V, q z) ∧
      Paid (size P) (size U) (200*B) ∧ Paid (size Q) (size V) (200*B) ∧
      avg U (fun y => avg V (bad y)) ≤ (1+20*e)*θ := by
  let d := loss p q bad θ e
  have pe := h.pos
  have pm := h.pm
  have bp := h.pb
  have th := h.th
  have dn (y : G) (z : H) : 0 ≤ d y z := add_nonneg
    (mul_nonneg (by positivity) (add_nonneg (flag_nn _) (flag_nn _)))
    (div_nonneg (bn y z) th.le)
  have ms : (m:ℝ)*(B/(m:ℝ)) = B := mul_div_cancel₀ _ pm.ne'
  obtain ⟨f,fn,fu,lo,card⟩ := rectangle_weights hp hq h.nat pe h.lim h.high
    (by positivity) ms (d:=d) (fun y _ z _ => dn y z)
    (fun y _ z _ => loss_small h (bu y z)) (fun _ _ _ _ => list_loss h) lb
  let U := lowRows P Q d f e
  have cs : Paid (size P) (size U) (100*B) := Paid.neg_bound.mpr card
  have ne := size_pos.mp (cs.pos (size_pos.mpr hp))
  have low (y) (hy : y ∈ U) : avg Q (fun z => f z*d y z) ≤ (1+18*e)*avg Q f :=
    (mem_filter.mp hy).2
  let g := fun z => avg U (fun y => d y z)
  have w : avg Q (fun z => f z*g z) ≤ (1+18*e)*avg Q f := by
    dsimp only [g]
    simp_rw [←mul_avg]
    rw [avg_swap,mul_avg Q (1+18*e)]
    exact avg_upper ne low
  let V := Q.filter fun z => g z ≤ 1+20*e
  have sz : e*avg Q f*size Q ≤ size V :=
    weight_select hq h fn fu (fun z _ => avg_nonneg (fun y _ => dn y z)) w
  have cv : Paid (size Q) (size V) (200*B) := by
    have pr : Paid (size Q) (avg Q f*size Q) (100*B) :=
      Paid.neg_bound.mpr (mul_le_mul_of_nonneg_right lo (size_nonneg _))
    have a : exp (-B) ≤ e := by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith only [h.mass]
    have pc : Paid (avg Q f*size Q) (size V) B := Paid.neg_bound.mpr (by
      rw [←mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right a (avg_nonneg fn)) (size_nonneg _)).trans sz)
    exact (pr.trans pc).relax (size_nonneg _) (by linarith)
  have nv := size_pos.mp (cv.pos (size_pos.mpr hq))
  refine ⟨U,V,filter_subset _ _,filter_subset _ _,?_,?_,cs.relax (size_nonneg _) (by linarith),cv,?_⟩
  · intro y hy
    by_contra b
    have a : (1+50*e)*avg Q f ≤ avg Q (fun z => f z * d y z) := by
      rw [←mul_avg]
      apply avg_mono
      intro z hz
      rw [mul_comm (1+50*e)]
      apply mul_le_mul_of_nonneg_left _ (fn _ hz)
      unfold d loss miss
      rw [flag_one b]
      linarith only [mul_nonneg (by positivity : 0 ≤ 1+50*e) (flag_nn (¬q z)),
        div_nonneg (bn y z) th.le]
    linarith only [a,low y hy,mul_pos pe ((exp_pos _).trans_le lo)]
  · intro z hz
    by_contra b
    have a : 1+50*e ≤ g z := by
      apply avg_lower ne
      intro y _
      unfold d loss miss
      rw [flag_one b]
      linarith only [mul_nonneg (by positivity : 0 ≤ 1+50*e) (flag_nn (¬p y)),
        div_nonneg (bn y z) th.le]
    exact (show ¬ g z ≤ 1+20*e by linarith) (mem_filter.mp hz).2
  rw [avg_swap]
  apply avg_upper nv
  intro z hz
  have a : avg U (fun y => bad y z)/θ ≤ g z := by
    rw [←avg_div]
    exact avg_mono fun _ _ => le_add_of_nonneg_left (mul_nonneg
      (by positivity) (add_nonneg (flag_nn _) (flag_nn _)))
  exact (div_le_iff₀ th).mp (a.trans (mem_filter.mp hz).2)

#print axioms rectangle
end ShiftRoth.Pair.Moving
