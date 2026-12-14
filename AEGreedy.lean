import AEProduct
import AEWalk
noncomputable section
namespace ShiftRoth
open Finset
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]

lemma inv_dist (χ : CharG G) (x : G) : ‖χ⁻¹ x - 1‖ = ‖χ x-1‖ := by
  rw [AddChar.inv_apply,char_neg,show conj (χ x)-1 = conj (χ x-1) by simp,Complex.norm_conj]

lemma prod_dist {I : Type*} (f : I → ℂ) (S : Finset I)
    (h : ∀ i, ‖f i‖ = 1) :
    ‖(∏ i ∈ S, f i) - 1‖ ≤ ∑ i ∈ S, ‖f i - 1‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have u := norm_add_le (f i-1) (f i*((∏ j ∈ S, f j)-1))
    rw [show f i - 1 + f i*((∏ j ∈ S, f j)-1) = f i*(∏ j ∈ S, f j)-1 by ring,
      norm_mul,h,one_mul] at u
    exact u.trans (add_le_add le_rfl ih)

def smallAt (Λ : Finset (CharG G)) (r : ℝ) (x : G) :=
  ∀ χ ∈ Λ, ‖χ x-1‖ ≤ r

def baseAt (W : Finset G) (x : G) :=
  ∀ χ : CharG G, 1/2 ≤ ‖spec W χ‖ → ‖χ x-1‖ ≤ 1/100000

lemma erase_bound {S Λ : Finset (CharG G)} {f : CharG G → CharG G} {χ : CharG G}
    (hs : S ⊆ insert χ Λ) (hc : χ ∈ S)
    (hf : ∀ ψ ∈ S, f ψ = ψ ∨ f ψ = ψ⁻¹)
    {r : ℝ} (hr : 0 ≤ r) {x : G} (h : smallAt Λ r x) :
    ‖χ x-1‖ ≤ ‖(∏ ψ ∈ S, f ψ) x-1‖ + size Λ * r := by
  have hsub : S.erase χ ⊆ Λ := by
    intro y hy
    exact (mem_insert.mp (hs (mem_of_mem_erase hy))).resolve_left (mem_erase.mp hy).1
  have a : ‖(∏ ψ ∈ S.erase χ, f ψ x)-1‖ ≤ size Λ * r := by
    apply le_trans (prod_dist (fun ψ => f ψ x) _ (fun _ => char_norm _ _))
    apply le_trans _ (mul_le_mul_of_nonneg_right (size_mono hsub) hr)
    apply sum_bound
    intro ψ hψ
    rcases hf ψ (mem_of_mem_erase hψ) with e|e
    · rw [e]
      exact h ψ (hsub hψ)
    rw [e,inv_dist]
    exact h ψ (hsub hψ)
  let A := ∏ ψ ∈ S.erase χ, f ψ x
  have p : ‖f χ x - 1‖ = ‖χ x-1‖ := by
    rcases hf χ hc with e|e
    · rw [e]
    rw [e,inv_dist]
  have e : (∏ ψ ∈ S, f ψ) x = f χ x * A := by
    rw [prod_apply]
    exact (mul_prod_erase S (fun ψ => f ψ x) hc).symm
  have b := norm_sub_le (f χ x * A - 1) (f χ x * (A-1))
  rw [show f χ x * A - 1 - f χ x * (A-1) = f χ x - 1 by ring,
    norm_mul (f χ x) (A-1),char_norm,one_mul,p] at b
  rw [e]
  exact b.trans (add_le_add le_rfl a)

lemma new_signed {W : Finset G} {Λ : Finset (CharG G)} (dd : dissoc W Λ)
    {χ : CharG G} {r : ℝ} (hr : 0 ≤ r) (hcost : size Λ * r ≤ 1/100000)
    {x : G} (hx : smallAt Λ r x) (hb : baseAt W x)
    (b : 1/10000 < ‖χ x-1‖) :
    dissoc W (insert χ Λ) := by
  intro T ht ne ψ hψ
  by_cases h : χ ∈ T
  · obtain ⟨f,hf,rfl⟩ := hψ
    by_contra! v
    have a := erase_bound ht h hf hr hx
    have c := hb _ v.le
    linarith
  · have k : T ⊆ Λ := by
      intro y hy
      exact (mem_insert.mp (ht hy)).resolve_left (fun eq => h (eq ▸ hy))
    exact dd T k ne ψ hψ

def covers (W Z : Finset G) (Λ : Finset (CharG G)) (r : ℝ) :=
  ∀ x : G, smallAt Λ r x → baseAt W x →
    ∀ χ : CharG G, 1/2 ≤ ‖spec Z χ‖ → ‖χ x-1‖ ≤ 1/10000

theorem greedy {W Z : Finset G} {r : ℝ} (hr : 0 ≤ r) {m : ℕ} (hm : 1 ≤ (m:ℝ))
    (cost : (m:ℝ)*r ≤ 1/100000)
    (fail : ¬∃ Λ, size Λ ≤ (m:ℝ) ∧ covers W Z Λ r) :
    ∀ n : ℕ, n ≤ m → ∃ Λ : Finset (CharG G), Λ.card = n ∧
      (∀ χ ∈ Λ, 1/2 ≤ ‖spec Z χ‖) ∧ dissoc W Λ := by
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
    (price : Paid (size U) (size Z) c) (lim : 100*(c+3) ≤ (m:ℝ))
    (hr : 0 ≤ r) (hm : 1 ≤ (m:ℝ)) (cost : (m:ℝ)*r ≤ 1/100000) :
    ∃ Λ, size Λ ≤ (m:ℝ) ∧ covers W Z Λ r := by
  by_contra fail
  obtain ⟨Λ,eq,sig,dd⟩ := greedy hr hm cost fail m le_rfl
  exact no_more hu hw hz h sig dd eq price lim

#print axioms local_chang
end ShiftRoth
