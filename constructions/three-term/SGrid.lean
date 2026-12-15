import SFlat
import STransfer
import Mathlib.Data.Finset.Sigma
noncomputable section
namespace DropThree
open Finset
open scoped Classical
def mid (i : ℕ) : ℝ := i+(1:ℝ)/2
def Count : (d : ℕ) → (Vec d → Prop) → ℕ
  | 0, S => if S () then 1 else 0
  | d+1, S => ∑ i ∈ range 240000, Count d (fun x => S (mid i,x))

def code (q s i t : ℕ) := (s+t)+(q*s)*i
def radix (q s : ℕ) := q*s*240000
def copies (q s : ℕ) := (q-2)*s

variable {q s i t m x : ℕ}
lemma code_ends (hq : 3 ≤ q) (ht : t < copies q s) : s+t+1+s ≤ q*s := by
  have e : copies q s + 2*s = q*s := by
    unfold copies
    rw [← add_mul,Nat.sub_add_cancel (by omega)]
  omega

lemma code_lt (hq : 3 ≤ q) (ht : t < copies q s) (hi : i < 240000) :
    code q s i t < radix q s :=
  append_lt (by have := code_ends hq ht; omega) hi

lemma mid_floor (i : ℕ) : ⌊mid i⌋ = i := by
  unfold mid
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith

lemma grid_cell (hq : 3 ≤ q) (hs : 0 < s) (ht : t < copies q s)
    (hi : i < 240000) (hx : x < m) :
    Cell (1/(q:ℝ)) (mid i) (atDigit (m*radix q s) (x+m*code q s i t)) := by
  rw [atDigit_eq (append_lt hx (code_lt hq ht hi))]
  let v := (240000:ℝ)*(((x+m*code q s i t:ℕ):ℝ)/↑(m*radix q s))
  have hm : 0 < m := by omega
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have a : (i:ℝ)+1/(q:ℝ) ≤ v ∧ v ≤ (i:ℝ)+1-1/(q:ℝ) := by
    have u : (s:ℝ)+t+1+s ≤ (q:ℝ)*s := by exact_mod_cast code_ends hq ht
    have w : (x:ℝ) < m := by exact_mod_cast hx
    unfold v code radix
    push_cast
    constructor <;> field_simp
    · nlinarith [Nat.cast_nonneg (α:=ℝ) x,
         mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) t)]
    · linarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) m)]
  have hp : (0:ℝ) < 1/(q:ℝ) := by positivity
  have iv : ⌊v⌋ = i := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  change Cell _ (mid i) v
  unfold Cell Trim
  rw [mid_floor,iv]
  push_cast
  exact ⟨rfl,fun _ => a⟩

#print axioms grid_cell


lemma code_inj {i' t' : ℕ} (hq : 3 ≤ q) (ht : t < copies q s)
    (hu : t' < copies q s) (e : code q s i t = code q s i' t') : i=i' ∧ t=t' := by
  have x := code_ends hq ht
  have y := code_ends hq hu
  obtain ⟨l,r⟩ := append_inj (x:=i) (y:=i') (show s+t<q*s by omega)
    (show s+t'<q*s by omega) e
  exact ⟨r,by omega⟩

theorem word_count (hq : 3 ≤ q) (hs : 0 < s) (d : ℕ)
    (S : Vec d → Prop) (h : Stable (Related (1/(q:ℝ)) d) S) :
    ∃ W, Alphabet S (radix q s) W ∧ W.card = Count d S*(copies q s)^d := by
  induction d with
  | zero =>
    by_cases u : S ()
    · refine ⟨{0},?_,by simp [Count,u]⟩
      intro x hx
      rw [mem_singleton.mp hx]
      exact ⟨by simp,fun _ _ _ => u⟩
    · exact ⟨∅, by simp [Alphabet], by simp [Count,u]⟩
  | succ d ih =>
    let b := radix q s
    have hb : 0 < b := by unfold b radix; positivity
    let A (i : ℕ) (x : Vec d) := S (mid i,x)
    have P (i : ℕ) : Stable (Related (1/(q:ℝ)) d) (A i) := by
      intro x y e u
      exact h (x:=(mid i,x)) (y:=(mid i,y)) ⟨⟨rfl,id⟩,e⟩ u
    choose U hu hcard using fun i => ih (A i) (P i)
    obtain ⟨n,en⟩ : ∃ n : ℕ, n=240000 := ⟨_,rfl⟩
    let V : Finset (Σ _ : ℕ, ℕ × ℕ) :=
      (range n).sigma (fun i => U i ×ˢ range (copies q s))
    let f : (Σ _ : ℕ, ℕ × ℕ) → ℕ :=
      fun v => v.2.1 + b^d * code q s v.1 v.2.2
    have unpack (i a t : ℕ) (e : ⟨i,a,t⟩ ∈ V) :
        i < 240000 ∧ a ∈ U i ∧ t < copies q s := by
      rw [← en]
      exact ⟨mem_range.mp (mem_sigma.mp e).1, (mem_product.mp (mem_sigma.mp e).2).1,
        mem_range.mp (mem_product.mp (mem_sigma.mp e).2).2⟩
    refine ⟨V.image f,?_,?_⟩
    · intro w hw
      obtain ⟨⟨i,a,t⟩,u,rfl⟩ := mem_image.mp hw
      obtain ⟨hi,ha,ht⟩ := unpack i a t u
      obtain ⟨la,aa⟩ := hu i a ha
      have lt := code_lt hq ht hi
      refine ⟨by rw [pow_succ]; exact append_lt la lt,?_⟩
      intro p r hr
      have hp : 0 < p := by omega
      have eq : r+p*f ⟨i,a,t⟩ = (r+p*a)+p*b^d*code q s i t := by
        change r+p*(a+b^d*code q s i t) = _
        ring
      rw [eq]
      change S (atDigit (p*b^(d+1)) _,block p b _ d)
      rw [pow_succ b d,← mul_assoc p (b^d) b,block_period hp hb]
      exact h (x:=(mid i,block p b (r+p*a) d))
        ⟨grid_cell hq hs ht hi (append_lt hr la),rel_self _ _ _⟩ (aa p r hr)
    · have inj : Set.InjOn f ↑V := by
        rintro ⟨i,a,t⟩ x ⟨j,c,u⟩ y e
        obtain ⟨_,ha,ht⟩ := unpack i a t x
        obtain ⟨_,hc,hu'⟩ := unpack j c u y
        obtain ⟨rfl,k⟩ := append_inj (x:=code q s i t) (y:=code q s j u)
          (hu i a ha).1 (hu j c hc).1 e
        obtain ⟨rfl,rfl⟩ := code_inj hq ht hu' k
        rfl
      rw [card_image_of_injOn inj]
      unfold V
      rw [card_sigma,Count,pow_succ,← mul_assoc,sum_mul,sum_mul]
      rw [← en]
      apply sum_congr rfl
      intro i _
      rw [card_product,card_range,hcard]

#print axioms word_count


def total (η : ℝ) (d : ℕ) := Count (d+1) (tower η d).aux

theorem grid_transfer (hq : 3 ≤ q) (d : ℕ) :
    ∃ R : ℕ, ∀ s k : ℕ, 0 < s →
      ∃ T : Finset ℕ, T ⊆ Icc 1 (((radix q s)^(d+1))^k) ∧ Free3 T ∧
        (total (1/(q:ℝ)) d * copies q s ^ (d+1)) ^ k ≤
          (1+8*k*(radix q s)^2*R)*T.card := by
  have qp : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  obtain ⟨R,g⟩ := tower_transfer (η:=1/(q:ℝ)) (by positivity)
    (by rw [div_le_iff₀ (by positivity : 0 < (q:ℝ))]; linarith) d
  refine ⟨R,?_⟩
  intro s k hs
  obtain ⟨W,b,e⟩ := word_count hq hs (d+1) _ (tower_flat (1/(q:ℝ)) d).2.2
  have hb : 0 < radix q s := by unfold radix; positivity
  unfold total
  rw [← e]
  exact g _ _ hb W b

#print axioms grid_transfer
end DropThree

