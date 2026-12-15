import AELadder
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [AddCommGroup G]


def slice (E B : Finset G) (x : G) := B.filter fun y => x+y ∈ E
def freq (E B : Finset G) (x : G) := size (slice E B x) / size B

variable {E B U W : Finset G} {x : G} {a α b c : ℝ}

lemma slice_sub (E B : Finset G) (x : G) : slice E B x ⊆ B := filter_subset _ _
lemma slice_shift (E B : Finset G) (x : G) : translate (slice E B x) x ⊆ E := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp hz).2

lemma slice_size (E B : Finset G) (x : G) : size (slice E B x) = size (win E B x) := by
  have eq : translate (slice E B x) x = win E B x := by
    ext y
    rw [translate_mem]
    simp only [slice,win,mem_filter,add_sub_cancel,and_comm]
  rw [←eq,size_translate]

variable [Fintype G]

lemma freq_total (E : Finset G) (hb : B.Nonempty) : (∑ x, freq E B x) = size E := by
  simp only [freq,slice_size,←sum_div,window_total,mul_div_cancel_left₀ _ (size_pos.mpr hb).ne']

omit [Fintype G] in
lemma freq_mass (E B : Finset G) (x : G) :
    avg B (fun y => mass E (x+y)) = freq E B x / size E := by
  simp only [mass,avg,←sum_div,sum_flag,freq,slice,div_right_comm (size (B.filter _)) (size E)]

omit [Fintype G] in
lemma freq_gain (hb : 0 < b) (he : E.Nonempty) (h : α ≤ size E/b) (pc : 0 ≤ c)
    (hc : c ≤ b*avg B (fun y => mass E (x+y))) : c*α ≤ freq E B x := by
  rw [freq_mass,←mul_div_assoc] at hc
  have z := (le_div_iff₀ (size_pos.mpr he)).mp hc
  apply le_of_mul_le_mul_left _ hb
  linarith only [z,mul_le_mul_of_nonneg_left ((le_div_iff₀ hb).mp h) pc]

lemma freq_sum (hb : B.Nonempty) (g : ∀ y ∈ E, ∀ z ∈ B, y-z ∈ W) :
    (∑ x ∈ W, freq E B x) = size E := by
  rw [←freq_total E hb]
  apply sum_subset (subset_univ _)
  intro x _ hx
  have e : slice E B x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    apply hx
    simpa only [add_sub_cancel_right] using g _ he _ hz
  rw [freq,e]
  simp [size]

theorem two_windows (_p : 0 < α) (w : 100000000*size W*α ≤ 100000001*size E)
    (pe : 0 < size E) (hb : B.Nonempty) (hu : U.Nonempty)
    (g : ∀ y ∈ E, ∀ z ∈ B, y-z ∈ W) (k : ∀ y ∈ E, ∀ z ∈ U, y-z ∈ W) :
    (∃ x, 10001/10000*α ≤ freq E B x) ∨ (∃ x, 10001/10000*α ≤ freq E U x) ∨
    ∃ x, 1999/2000*α ≤ freq E B x ∧ 1999/2000*α ≤ freq E U x := by
  by_contra! bad
  have step (x : G) (_ : x ∈ W) :
      freq E B x + freq E U x ≤ 19996/10000*α := by
    by_cases h : 1999/2000*α ≤ freq E B x
    · linarith only [bad.1 x,bad.2.2 x h]
    linarith only [bad.2.1 x,h]
  have t := sum_bound step
  rw [sum_add_distrib,freq_sum hb g,freq_sum hu k] at t
  linarith only [w,t,pe]

#print axioms two_windows
end ShiftRoth
