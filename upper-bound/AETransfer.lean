import AEMove
import AELoss
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical

lemma cost_numeric {X Y J c : ℝ} (hy : 0 ≤ Y) (hj : 100 ≤ J)
    (h : Paid X Y (2*J)) (hc : c ≤ -(3*J)) :
    40000000*X*exp c ≤ Y := by
  have hb : 40000000 ≤ exp J :=
    le_trans (by linarith only [big_exp]) (exp_le_exp.mpr hj)
  calc
    _ ≤ exp J * (exp (2*J) * Y) * exp c :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h.le_exp (by norm_num) |>.trans
          (mul_le_mul_of_nonneg_right hb (by positivity))) (exp_pos _).le
    _ = exp (J+2*J+c) * Y := by rw [exp_add,exp_add]; ring
    _ ≤ _ := mul_le_of_le_one_left hy (exp_le_one_iff.mpr (by linarith))

lemma weak_numeric {X Y J k : ℝ} {m : ℕ} (hy : 0 ≤ Y) (hj : 100 ≤ J)
    (h : Paid X Y (2*J)) (hm : J ≤ (m:ℝ)*k^2) :
    2 * X * exp (-(m:ℝ)*(10*k^2)*2/5) ≤ Y/100 := by
  have z := cost_numeric hy hj h (c:= -(m:ℝ)*(10*k^2)*2/5) (by linarith)
  linarith

lemma strong_numeric {X Y J : ℝ} {m : ℕ} (hy : 0 ≤ Y) (hj : 100 ≤ J)
    (h : Paid X Y (2*J)) (hm : 10^15*J ≤ (m:ℝ)) :
    2 * X * (2 * exp (-(m:ℝ)*(1/10000000)^2)) ≤ 1/10000000 * Y := by
  have z := cost_numeric hy hj h (c:= -(m:ℝ)*(1/10000000)^2) (by linarith)
  linarith

variable {G : Type*} [AddCommGroup G]

/-- A set of shifts with each member having the desired hit rate. -/
def Weak (S M Q X T : Finset G) (k : ℝ) :=
  X.Nonempty ∧ X ⊆ (Q ×ˢ Q).image (fun a => a.1 - a.2) ∧
  (∃ a : G, ∀ x ∈ X, a-x ∈ Q) ∧
  ∀ d ∈ X, (9:ℝ)/10 * exp (-(10*k^2)) ≤ rate S T M d

/-- Symmetry for a centered set, sufficient for representing shifts. -/
def Sym (Q : Finset G) := ∀ x ∈ Q, -x ∈ Q

theorem shift_subset {X Q Z : Finset G} (hQ : Sym Q)
    (h : ∃ a, ∀ x ∈ X, a-x ∈ Q) (hz : Z ⊆ X)
    {a : G} (ha : a ∈ Z) :
    let X' := Z.image (fun x => a-x)
    size X' = size Z ∧ X'.Nonempty ∧
    X' ⊆ (Q ×ˢ Q).image (fun p => p.1-p.2) ∧
    ∃ b, ∀ x ∈ X', b-x ∈ Q := by
  obtain ⟨b,hb⟩ := h
  dsimp only
  have inj : Function.Injective (fun x : G => a-x) := by
    intro x y e
    simpa using e
  refine ⟨?_,⟨a-a,mem_image_of_mem _ ha⟩,?_,a-b,?_⟩
  · unfold size
    rw [card_image_of_injective _ inj]
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨(b-x,b-a),mem_product.mpr ⟨hb x (hz hx),hb a (hz ha)⟩,
      by dsimp; abel⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    rw [show a-b-(a-x) = -(b-x) by abel]
    exact hQ _ (hb x (hz hx))

theorem weak_next {S M D W X Q : Finset G} (T : G → Finset G) (hX : X.Nonempty)
    (hQ : Sym Q) (htrans : ∃ a, ∀ x ∈ X, a-x ∈ Q)
    (hW : W.Nonempty) (hM : M.Nonempty)
    {k q J c : ℝ} (hk : 1 ≤ k) (hJ : 100 ≤ J) (hkJ : k^2 ≤ J)
    (hq : 0 < q) (hp : Paid (size W) q c)
    (ht : ∀ x ∈ X, q ≤ size (T x))
    (hw : ∀ x ∈ X, ∀ y ∈ T x, y+x ∈ W)
    (hg : ∀ x ∈ X, ∀ y ∈ T x, (99:ℝ)/100 ≤ goodAt S M y)
    (hD : ∀ x ∈ X, ∀ y ∈ T x, ∀ z, y-z ∈ S → z ∈ D)
    (hcost : Paid (size D) (size M) (2*J)) :
    ∃ a ∈ X, ∃ X', Weak S M Q X' (T a) k ∧
      ∃ m : ℕ, m*k^2 ≤ 2*J ∧ Paid (size X) (size X') (2+m*c) := by
  obtain ⟨m,hm,l,u⟩ := ceil_cost (show 0 < k^2 by nlinarith) hkJ
  obtain ⟨Z,zs,a,ha,count,tests⟩ := weak_sample T hX hW hM hm
    (show 10 ≤ 10*k^2 by nlinarith) hq ht hw hg hD
    (weak_numeric (size_nonneg _) hJ hcost l)
  obtain ⟨eq,ne,sub,tr⟩ := shift_subset hQ htrans zs ha
  refine ⟨a,zs ha,Z.image (fun x => a-x),⟨ne,sub,tr,?_⟩,m,u,?_⟩
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact tests x hx
  · rw [eq]
    exact Paid.sample hq (size_nonneg _) hp (size_nonneg _) count

end ShiftRoth
