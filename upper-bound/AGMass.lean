import AGDual
import AFMove
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {G : Type*} {X : Finset G} {P : G → Finset G}

abbrev Point (G : Type*) := Σ _ : G, G × ℕ

def massFactor (X : Finset G) (P : G → Finset G) := ∏ x ∈ X, (P x).card
def copies (X : Finset G) (P : G → Finset G) (x : G) :=
  P x ×ˢ range (massFactor (X.erase x) P)
def pool (X : Finset G) (P : G → Finset G) : Finset (Point G) :=
  X.sigma (copies X P)

lemma copies_card {x : G} (hx : x ∈ X) (P : G → Finset G) :
    (copies X P x).card = massFactor X P := by
  rw [copies,card_product,card_range]
  exact mul_prod_erase X (fun x => (P x).card) hx

lemma pool_size (X : Finset G) (P : G → Finset G) :
    size (pool X P) = size X*(massFactor X P : ℝ) := by
  unfold pool size
  rw [card_sigma,show ∑ x ∈ X, (copies X P x).card = ∑ _x ∈ X, massFactor X P from
    sum_congr rfl (fun _ hx => copies_card hx P)]
  simp

lemma pool_ne (hx : X.Nonempty) (h : ∀ x ∈ X, (P x).Nonempty) :
    (pool X P).Nonempty := by
  have p : 0 < massFactor X P := Finset.prod_pos (fun x h1 => card_pos.mpr (h x h1))
  rw [←size_pos,pool_size]
  exact mul_pos (size_pos.mpr hx) (Nat.cast_pos.mpr p)

lemma pool_avg (hx : X.Nonempty) (h : ∀ x ∈ X, (P x).Nonempty)
    (f : G → G → ℝ) :
    avg (pool X P) (fun t => f t.1 t.2.1) = avg X (fun x => avg (P x) (f x)) := by
  have hn := pool_ne hx h
  apply mul_left_cancel₀ (size_pos.mpr hn).ne'
  rw [size_avg hn,pool_size,mul_comm (size X),mul_assoc,size_avg hx,mul_sum,pool,sum_sigma]
  apply sum_congr rfl
  intro x hx'
  have n := h x hx'
  have c : (massFactor X P : ℝ) = size (P x)*size (range (massFactor (X.erase x) P)) := by
    rw [←size_product,show size (P x ×ˢ range (massFactor (X.erase x) P)) =
      ((copies X P x).card:ℝ) from rfl,copies_card hx']
  rw [copies,sum_product,c]
  dsimp only
  simp_rw [sum_size_mul]
  rw [←mul_sum,mul_comm (size (P x)),mul_assoc,size_avg n]

variable [AddCommGroup G] {a : G} {Q T M W S : Finset G} {g : ℝ}

def label (a : G) (t : Point G) := t.2.1+(t.1-a)

def heavy (X : Finset G) (P : G → Finset G) (a : G) (g : ℝ) :=
  ((pool X P).image (label a)).filter fun z => size (pool X P) ≤ g*reps (pool X P) (label a) z

lemma heavy_bound (hx : X.Nonempty) (h : ∀ x ∈ X, (P x).Nonempty) (a : G) (hg : 0 ≤ g) :
    size (heavy X P a g) ≤ g := by
  apply le_of_mul_le_mul_right _ (size_pos.mpr (pool_ne hx h))
  exact small_image (f:=label a) (fun _ hz => (mem_filter.mp hz).2) hg

lemma nearby_image (loc : Located Q X) (ha : a ∈ X)
    (pt : ∀ x ∈ X, P x ⊆ T) {U : Finset G} (sub : U ⊆ (pool X P).image (label a)) :
    Nearby Q T U := by
  obtain ⟨w,q⟩ := loc
  intro z hz
  obtain ⟨⟨x,y,n⟩,i,rfl⟩ := mem_image.mp (sub hz)
  obtain ⟨hx,j⟩ := mem_sigma.mp i
  have hy : y ∈ P x := (mem_product.mp j).1
  exact ⟨y,pt x hx hy,w-a,q a ha,w-x,q x hx,by simp only [label]; abel⟩

def spreadAvg (S X : Finset G) (P : G → Finset G) (W M : Finset G) (a : G) :=
  avg X fun x => outside S (P x) W M (x-a)
def lit (X : Finset G) (P : G → Finset G) (a : G) (W : Finset G) :=
  (pool X P).filter fun t => label a t ∉ W

lemma outside_eq (hx : X.Nonempty) (h : ∀ x ∈ X, (P x).Nonempty)
    (hm : M.Nonempty) (S W : Finset G) (a : G) :
    size (pool X P)*size M*spreadAvg S X P W M a =
    pairSum (lit X P a W) M (fun t j => flag (label a t - j ∈ S)) := by
  let f := fun x y j => spr S W (x-a) j y
  have u : spreadAvg S X P W M a =
      avg (pool X P) (fun t => avg M (f t.1 t.2.1)) := by
    rw [pool_avg hx h (fun x y => avg M (f x y))]
    exact avg_congr fun _ _ => avg_swap _ _ _
  rw [u,←pair_avg (pool_ne hx h) hm]
  unfold pairSum lit
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases z : label a i ∈ W
  · simp only [f,spr,spark,label] at *
    simp [z]
  simp only [f,spr,spark,label] at *
  simp [z]

#print axioms pool_avg
end ShiftRoth.Pair.Moving
