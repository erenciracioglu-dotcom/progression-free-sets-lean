import AEGreedy
import AFPeak
noncomputable section
namespace ShiftRoth.Pair
open Finset Real
open scoped Classical
 ComplexConjugate
variable {G I : Type*} [Fintype G] [AddCommGroup G]

def waveTest (Z : Finset G) (Ω : Finset I) (p : I → G) (Λ : Finset (CharG G)) (ψ : CharG G) :=
  ∑ i ∈ Ω, ψ (p i) * ((∏ χ ∈ Λ, wave Z χ (p i) : ℝ):ℂ)

lemma wave_split (Z : Finset G) (χ : CharG G) (x : G) :
    2*(wave Z χ x:ℂ) = bias Z χ * χ x + conj (bias Z χ) * χ⁻¹ x := by
  unfold wave
  rw [AddChar.inv_apply,char_neg,←map_mul,Complex.add_conj]
  push_cast
  rfl

lemma test_split (Z : Finset G) (Ω : Finset I) (p : I → G) {Λ : Finset (CharG G)}
    {χ : CharG G} (h : χ ∉ Λ) (ψ : CharG G) :
    2 * waveTest Z Ω p (insert χ Λ) ψ =
      bias Z χ * waveTest Z Ω p Λ (ψ*χ) +
      conj (bias Z χ) * waveTest Z Ω p Λ (ψ*χ⁻¹) := by
  unfold waveTest
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [prod_insert h,Complex.ofReal_mul,mul_apply,mul_apply]
  have a := wave_split Z χ (p i)
  linear_combination
    (ψ (p i) * ((∏ χ ∈ Λ, wave Z χ (p i) : ℝ):ℂ)) * a

lemma test_bound {Z : Finset G} (hz : Z.Nonempty) {Ω : Finset I} {p : I → G}
    {Λ : Finset (CharG G)} {ψ : CharG G} {δ : ℝ}
    (h : ∀ η, Signed Λ η → ‖∑ i ∈ Ω, (ψ*η) (p i)‖ ≤ δ) :
    ‖waveTest Z Ω p Λ ψ‖ ≤ δ := by
  induction Λ using Finset.induction_on generalizing ψ with
  | empty =>
    have s : Signed (∅ : Finset (CharG G)) 1 := ⟨id,fun _ _ => .inl rfl,by simp⟩
    simpa [waveTest] using h 1 s
  | @insert χ Λ hχ ih =>
    have a : ‖waveTest Z Ω p Λ (ψ*χ)‖ ≤ δ := by
      apply ih
      intro η he
      rw [mul_assoc]
      exact h _ (signed_add hχ he (.inl rfl))
    have b : ‖waveTest Z Ω p Λ (ψ*χ⁻¹)‖ ≤ δ := by
      apply ih
      intro η he
      rw [mul_assoc]
      exact h _ (signed_add hχ he (.inr rfl))
    have c := norm_add_le (bias Z χ * waveTest Z Ω p Λ (ψ*χ))
      (conj (bias Z χ) * waveTest Z Ω p Λ (ψ*χ⁻¹))
    rw [←test_split Z Ω p hχ ψ,norm_mul,norm_mul,norm_mul,Complex.norm_conj] at c
    have w := mul_le_mul_of_nonneg_left a (norm_nonneg (bias Z χ))
    have v := mul_le_mul_of_nonneg_left b (norm_nonneg (bias Z χ))
    have d := mul_le_mul_of_nonneg_right (bias_bound hz χ) ((norm_nonneg _).trans a)
    norm_num at c
    linarith only [c,w,v,d,(norm_nonneg _).trans a]

theorem riesz_upper {Z W : Finset G} (hz : Z.Nonempty) {Ω : Finset I} {p : I → G}
    {Λ : Finset (CharG G)} (h : dissoc W Λ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (small : ∀ ψ, ‖spec W ψ‖ ≤ 1/2 → ‖∑ i ∈ Ω, ψ (p i)‖ ≤ δ)
    (cost : (2:ℝ)^Λ.card * δ ≤ size Ω) :
    (∑ i ∈ Ω, riesz Z Λ (p i)) ≤ 2*size Ω := by
  have a (S : Finset (CharG G)) (hs : S ∈ Λ.powerset) :
      (∑ i ∈ Ω, ∏ χ ∈ S, wave Z χ (p i)) ≤
        (if S = ∅ then size Ω else 0) + δ := by
    by_cases hS : S = ∅
    · subst S
      simpa [size] using hδ
    · rw [ite_eq_right hS,zero_add]
      have b : ‖waveTest Z Ω p S 1‖ ≤ δ := by
        apply test_bound hz
        intro η he
        rw [one_mul]
        exact small η (h S (mem_powerset.mp hs) (nonempty_iff_ne_empty.mpr hS) η he)
      have e : waveTest Z Ω p S 1 = (↑(∑ i ∈ Ω, ∏ χ ∈ S, wave Z χ (p i) : ℝ) : ℂ) := by
        simp only [waveTest,one_apply,one_mul,Complex.ofReal_sum]
      rw [e,Complex.norm_real,Real.norm_eq_abs] at b
      exact le_trans (le_abs_self _) b
  have up := sum_le_sum a
  rw [sum_add_distrib,sum_ite_eq',sum_size_mul] at up
  have trg : (∅ : Finset (CharG G)) ∈ Λ.powerset := mem_powerset.mpr (empty_subset _)
  rw [ite_eq_left trg,show size Λ.powerset = (2:ℝ)^Λ.card by simp [size]] at up
  unfold riesz
  simp_rw [prod_one_add]
  rw [sum_comm]
  linarith only [up,cost]

variable {m : ℕ}

lemma space_lower {U W Z : Finset G} (hz : Z.Nonempty)
    (h : Room Z W U m) {Λ : Finset (CharG G)} (large : ∀ χ ∈ Λ, 1/20000 ≤ ‖spec Z χ‖) :
    size W^m * (size Z*exp (size Λ/10^22)) ≤
    ∑ p ∈ space U W m, riesz Z Λ (value p) := by
  unfold space value
  rw [sum_product,sum_comm,←size_seqs]
  apply bound_sum
  intro t ht
  exact (riesz_lower hz large).trans (move_sum _ (h t ht) (riesz Z Λ) (riesz_nn hz Λ))

lemma dissoc_bound {U W Z : Finset G} (hu : U.Nonempty) (hw : W.Nonempty) (hz : Z.Nonempty)
    (h : Room Z W U m) {Λ : Finset (CharG G)} (large : ∀ χ ∈ Λ, 1/20000 ≤ ‖spec Z χ‖)
    (dd : dissoc W Λ) (eq : Λ.card = m) :
    size Z * exp ((m:ℝ)/10^22) ≤ 2*size U := by
  let δ := size (space U W m)*(1/2)^m
  have s : 0 ≤ δ := mul_nonneg (size_nonneg _) (by positivity)
  have cost : (2:ℝ)^Λ.card * δ ≤ size (space U W m) := by
    unfold δ
    rw [eq,mul_left_comm,←mul_pow]
    norm_num
  have a := riesz_upper hz dd s (space_bound hu hw m) cost
  have b := (space_lower hz h large).trans a
  rw [show size Λ = (m:ℝ) by unfold size; rw [eq], space, size_product, size_seqs] at b
  apply le_of_mul_le_mul_left _ (pow_pos (size_pos.mpr hw) m)
  linarith only [b]

lemma no_more {U W Z : Finset G} (hu : U.Nonempty) (hw : W.Nonempty) (hz : Z.Nonempty)
    (h : Room Z W U m) {Λ : Finset (CharG G)} (large : ∀ χ ∈ Λ, 1/20000 ≤ ‖spec Z χ‖)
    (dd : dissoc W Λ) (eq : Λ.card = m) {c : ℝ}
    (cost : Paid (size U) (size Z) c) (lim : 10^22*(c+3) ≤ (m:ℝ)) : False := by
  have a := dissoc_bound hu hw hz h large dd eq
  have b : 2*exp c < exp ((m:ℝ)/10^22) := by
    have e : 2 < exp 3 := by linarith [add_one_le_exp 3]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right e (exp_pos c))
    rw [←exp_add,exp_le_exp]
    linarith
  linarith only [mul_lt_mul_of_pos_left b (size_pos.mpr hz),a,cost.le_exp]

def covers (W Z : Finset G) (Λ : Finset (CharG G)) (r : ℝ) :=
  ∀ x : G, smallAt Λ r x → baseAt W x →
    ∀ χ : CharG G, 1/20000 ≤ ‖spec Z χ‖ → ‖χ x-1‖ ≤ 1/10000

theorem greedy {W Z : Finset G} {r : ℝ} (hr : 0 ≤ r) {m : ℕ} (hm : 1 ≤ (m:ℝ))
    (cost : (m:ℝ)*r ≤ 1/100000)
    (fail : ¬∃ Λ, size Λ ≤ (m:ℝ) ∧ covers W Z Λ r) :
    ∀ n : ℕ, n ≤ m → ∃ Λ : Finset (CharG G), Λ.card = n ∧
      (∀ χ ∈ Λ, 1/20000 ≤ ‖spec Z χ‖) ∧ dissoc W Λ := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨∅,rfl,by simp,?_⟩
    intro S hs ne
    have h : S = ∅ := subset_empty.mp hs
    exact False.elim (ne.ne_empty h)
  | succ n ih =>
    intro h
    obtain ⟨Λ,eq,large,dd⟩ := ih (by omega)
    have hl : size Λ ≤ (m:ℝ) := by
      unfold size
      exact_mod_cast (by omega : Λ.card ≤ m)
    have u : ¬ covers W Z Λ r := fun v => fail ⟨Λ,hl,v⟩
    unfold covers at u
    push Not at u
    obtain ⟨x,hx,hb,χ,p,q⟩ := u
    have y : r ≤ 1/100000 := (le_mul_of_one_le_left hr hm).trans cost
    have nmem : χ ∉ Λ := fun hw => by linarith [hx χ hw]
    have hc := (mul_le_mul_of_nonneg_right hl hr).trans cost
    refine ⟨insert χ Λ,by rw [card_insert_of_notMem nmem,eq],?_,
      new_signed dd hr hc hx hb q⟩
    intro ψ hψ
    rcases mem_insert.mp hψ with e|e
    · rw [e]; exact p
    exact large ψ e

theorem local_chang {U W Z : Finset G} (hu : U.Nonempty) (hw : W.Nonempty) (hz : Z.Nonempty)
    {m : ℕ} (h : Room Z W U m) {c r : ℝ}
    (price : Paid (size U) (size Z) c) (lim : 10^22*(c+3) ≤ (m:ℝ))
    (hr : 0 ≤ r) (hm : 1 ≤ (m:ℝ)) (cost : (m:ℝ)*r ≤ 1/100000) :
    ∃ Λ, size Λ ≤ (m:ℝ) ∧ covers W Z Λ r := by
  by_contra fail
  obtain ⟨Λ,eq,sig,dd⟩ := greedy hr hm cost fail m le_rfl
  exact no_more hu hw hz h sig dd eq price lim

#print axioms local_chang
end ShiftRoth.Pair
