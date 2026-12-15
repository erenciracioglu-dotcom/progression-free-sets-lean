import AEWeights
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical
variable {G : Type*} [AddCommGroup G]

def concentrated (X T : Finset G) (θ g : ℝ) : Prop :=
  ∃ W : Finset G, size W ≤ size T * g ∧ ∃ Z ⊆ X, size X * (θ/8) ≤ size Z ∧
    ∀ x ∈ Z, size T * (θ/8) ≤ size (land T W x)

def grown (F : G → ℝ) (X T M : Finset G) (w g c : ℝ) : Prop :=
  ∃ Y ⊆ (X ×ˢ T).image plus, ∃ N ⊆ M, size T * g * c / 16 ≤ size Y ∧
    size M * c / 8 ≤ size N ∧ rows F w Y N

variable [Fintype G]
theorem move_or_concentrate {S X T M A : Finset G} (hT : T.Nonempty) (hM : M.Nonempty)
    (hX : X.Nonempty) (hA : A.Nonempty)
    {θ b w u v g : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1)
    (hb : 0 < b) (hw : 0 ≤ w) (hu : 0 < u) (hv : 0 ≤ v) (hg : 0 < g)
    (h : ∀ a ∈ S, w ≤ corr A b a)
    (high : ∀ d ∈ X, (9:ℝ)/10*θ ≤ rate S T M d)
    {n : ℕ} (p : u^n ≤ θ/2 * w^n) (tiny : 40000000000*v^n ≤ 1) :
    concentrated X T θ g ∨ grown (corr A b) X T M (v*u) g (((size A/b)*u)^n) := by
  let P := X ×ˢ T
  let W := (P.image plus).filter (fun z => size X ≤ g * reps P plus z)
  have zlim : size W ≤ size T * g :=
    large_zone hg hX W (fun _ hz => (mem_filter.mp hz).2)
  by_cases heavy : size P * (θ/4) ≤ size (P.filter (fun i => plus i ∈ W))
  · left
    refine ⟨W,zlim,popular X (land T W) (size T * (θ/8)),filter_subset _ _,?_,
      fun x hx => (mem_filter.mp hx).2⟩
    apply many_popular hT (land T W) (fun x _ => filter_subset _ _) (by positivity)
    rw [←lands_count]
    convert heavy using 1
    simp only [P,size_product]
    ring
  right
  let V := P.filter fun i => plus i ∉ W
  have h0 := rate_mass hT hM h high
  have rc := retain (P:=P) plus hθ ht h0 (le_of_not_ge heavy)
  have hp : 0 < size P := by
    dsimp only [P]
    rw [size_product]
    exact mul_pos (size_pos.mpr hX) (size_pos.mpr hT)
  have hV : V.Nonempty := size_pos.mp ((half_pos hp).trans_le rc.1)
  have hm := success_moment plus (F:=corr A b) (fun d => corr_nn A hb.le d) hw rc.2 p
  obtain ⟨U,hU,N,hN,lu,ln,r⟩ := sift hV hM plus hA hb hu hv tiny hm
  let Y := U.image plus
  have lim : ∀ i ∈ U, g * reps P plus (plus i) ≤ size X := by
    intro i hi
    obtain ⟨ip,ni⟩ := mem_filter.mp (hU hi)
    by_contra! bad
    exact ni (mem_filter.mpr ⟨mem_image_of_mem _ ip,bad.le⟩)
  have sub : U ⊆ P := hU.trans (filter_subset _ _)
  refine ⟨Y,image_mono plus sub,N,hN,?_,ln,?_⟩
  · have im := large_image plus sub lim hg.le
    have lb : size X * size T / 2 ≤ size V := by rw [←size_product]; exact rc.1
    have pc : 0 ≤ (size A / b * u)^n :=
      pow_nonneg (mul_nonneg (div_nonneg (size_nonneg _) hb.le) hu.le) _
    apply le_of_mul_le_mul_right _ (size_pos.mpr hX)
    apply le_trans _ im
    linarith only [mul_le_mul_of_nonneg_left lu hg.le,
      mul_le_mul_of_nonneg_right lb (mul_nonneg hg.le pc)]
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact r i hi

#print axioms move_or_concentrate
end ShiftRoth
