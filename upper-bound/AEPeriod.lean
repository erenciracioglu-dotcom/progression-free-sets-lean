import AETransfer
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical
variable {G : Type*} [AddCommGroup G]

/-- Rates are estimated at all translates with a common source. -/
def Period (S M Z T : Finset G) :=
  ∀ x ∈ Z, ∀ y ∈ Z, ∀ d, |rate S T M (d+(x-y))-rate S T M d| ≤ 18*(1/10000000)

theorem finish_sample {S M D W X Y Q : Finset G} (T : G → Finset G)
    (hX : X.Nonempty) (htrans : ∃ a, ∀ x ∈ X, a-x ∈ Q)
    (hW : W.Nonempty) (hM : M.Nonempty) (hY : Y.Nonempty) {q J c : ℝ}
    (hJ : 100 ≤ J) (hq : 0 < q)
    (pq : Paid (size Y) q c) (pw : Paid (size W) q c)
    (ht : ∀ x ∈ X, q ≤ size (T x))
    (hw : ∀ x ∈ X, ∀ y ∈ T x, y+x ∈ W)
    (hy : ∀ x ∈ X, T x ⊆ Y)
    (hD : ∀ x ∈ X, ∀ y ∈ T x, ∀ z, y-z ∈ S → z ∈ D)
    (hcost : Paid (size D) (size M) (2*J)) :
    ∃ a ∈ X, ∃ Z ⊆ Q, Z.Nonempty ∧ Period S M Z (T a) ∧
      ∃ m : ℕ, (m:ℝ) ≤ 2*10^15*J ∧ Paid (size X) (size Z) (4+m*(c+c)) := by
  obtain ⟨m,hm,l,u⟩ := ceil_cost (a:=10^15*J) (b:=1) (by norm_num) (by linarith)
  rw [mul_one] at l u
  obtain ⟨Z,zs,zne,count,tests⟩ :=
    strong_sample T hX hW hM hY hm (t:=1/10000000) (by norm_num) (by norm_num) hq
      ht hw hy hD (strong_numeric (size_nonneg _) hJ hcost l)
  obtain ⟨b,hb⟩ := htrans
  obtain ⟨a,ha⟩ := zne
  let A := Z.image (fun x => b-x)
  have inj : Function.Injective (fun x : G => b-x) := by intro x y e; simpa using e
  have eq : size A = size Z := by simp only [A,size,card_image_of_injective _ inj]
  refine ⟨a,zs ha,A,?_,⟨_,mem_image_of_mem _ ha⟩,?_,m,by linarith,?_⟩
  · intro y hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    exact hb x (zs hx)
  · intro x hx y hy' d
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy'
    rw [show b-r-(b-s)=s-r by abel]
    exact tests a ha s hs r hr d
  · rw [eq]
    exact Paid.sample2 hq (size_nonneg _) (size_nonneg _) (size_nonneg _) pq pw count

lemma div8_cost {x k : ℝ} (hx : 0 < x) (hk : 1 ≤ k) :
    Paid x (x*(exp (-(10*k^2))/8)) (20*k^2) := by
  have p := (Paid.exp_mul x (10*k^2)).trans
    (Paid.divide (b:=8) (by positivity) (by norm_num))
  rw [show exp (-(10*k^2))*x/8 = x*(exp (-(10*k^2))/8) by ring] at p
  exact p.relax (by positivity) (by nlinarith)

lemma half_cost {J H k : ℝ} (hj : 100 ≤ J) (hk : 2 < k) (a : k^2 ≤ J) (hh : 20*k ≤ H)
    {m : ℕ} (hm : m*(k/2)^2 ≤ 2*J) :
    100*J*H/k + (20*k^2 + (2 + m*(2*(H*k)))) ≤ 100*J*H/(k/2) := by
  have hp : 0 < k := by linarith
  have h0 : 0 < H := by linarith
  have v : (m:ℝ)*k^2 ≤ 8*J := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right v h0.le,
    mul_le_mul_of_nonneg_right a h0.le,
    mul_le_mul_of_nonneg_right hh (sq_nonneg k), mul_le_mul_of_nonneg_right hj h0.le,
    hh,hp]

end ShiftRoth
