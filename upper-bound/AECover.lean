import AEBall
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]

variable {r R x y : ℝ} {n : ℕ}

def bucket (n : ℕ) (r R x : ℝ) := ⌊(x+R)*2/r⌋₊ % n

lemma same_bucket (hr : 0 < r) (hn : 4*R < (n:ℝ)*r) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (eq : bucket n r R x = bucket n r R y) :
    |x-y| ≤ r/2 := by
  have step (z : ℝ) (hz : |z| ≤ R) :
      (bucket n r R z:ℝ)*r ≤ (z+R)*2 ∧ (z+R)*2 < ((bucket n r R z:ℝ)+1)*r := by
    obtain ⟨a,b⟩ := abs_le.mp hz
    have p : 0 ≤ (z+R)*2/r := div_nonneg (by linarith) hr.le
    have u := (Nat.floor_lt p).mpr ((div_lt_iff₀ hr).mpr (by linarith : (z+R)*2 < (n:ℝ)*r))
    unfold bucket
    rw [Nat.mod_eq_of_lt u]
    exact ⟨(le_div_iff₀ hr).mp (Nat.floor_le p), (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)⟩
  have a := step x hx
  have b := step y hy
  rw [eq] at a
  rw [abs_le]
  constructor <;> linarith

lemma box_bound {D : Finset G} {Γ : Finset (CharG G)}
    (hr : 0 < r) (hn : 4*R < (n:ℝ)*r) (hpos : 0 < n)
    (hD : ∀ z ∈ D, smallAt Γ R z) :
    size D ≤ ((n:ℝ)*n)^Γ.card * size (ball Γ r) := by
  let cut : ℝ → Fin n := fun u => ⟨bucket n r R u, Nat.mod_lt _ hpos⟩
  let f : G → (Γ → Fin n × Fin n) := fun z χ =>
    (cut (χ.val z - 1).re, cut (χ.val z - 1).im)
  have sub (a b : G) (ha : a ∈ D) (hb : b ∈ D) (he : f a = f b) :
      a-b ∈ ball Γ r := by
    apply mem_ball.mpr
    intro χ hχ
    have e := congrFun he ⟨χ,hχ⟩
    have re := same_bucket hr hn
      ((Complex.abs_re_le_norm _).trans (hD a ha χ hχ))
      ((Complex.abs_re_le_norm _).trans (hD b hb χ hχ))
      (congrArg (fun u : Fin n × Fin n => u.1.val) e)
    have im := same_bucket hr hn
      ((Complex.abs_im_le_norm _).trans (hD a ha χ hχ))
      ((Complex.abs_im_le_norm _).trans (hD b hb χ hχ))
      (congrArg (fun u : Fin n × Fin n => u.2.val) e)
    rw [char_dist,←sub_sub_sub_cancel_right (χ a) (χ b) (1:ℂ)]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.sub_re, Complex.sub_im]
    linarith
  have bound (b : Γ → Fin n × Fin n) (_ : b ∈ univ) :
      (D.filter (fun i => f i = b)).card ≤ (ball Γ r).card := by
    by_cases h : (D.filter (fun i => f i = b)).Nonempty
    · obtain ⟨a,ha⟩ := h
      obtain ⟨ha,ea⟩ := mem_filter.mp ha
      refine card_le_card_of_injOn (fun z => z-a) ?_ (fun _ _ _ _ e => sub_left_injective e)
      intro z hz
      obtain ⟨hz,ez⟩ := mem_filter.mp hz
      exact sub z a hz ha (ez.trans ea.symm)
    simp [not_nonempty_iff_eq_empty.mp h]
  have main := card_le_mul_card_image_of_maps_to (s:=D) (t:=univ) (f:=f)
    (fun _ _ => mem_univ _) _ bound
  rw [card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,mul_comm] at main
  unfold size
  exact_mod_cast main

lemma ball_double (Γ : Finset (CharG G)) (hr : 0 < r) :
    size (ball Γ (2*r)) ≤ 100^Γ.card * size (ball Γ r) := by
  have h := box_bound (D:=ball Γ (2*r)) (Γ:=Γ) (n:=10) (R:=2*r) hr
    (by push_cast; linarith) (by decide) (fun _ h => mem_ball.mp h)
  norm_num at h
  exact h

lemma ball_volume (Γ : Finset (CharG G)) (hr : 0 < r) (h1 : r ≤ 1) :
    size (univ : Finset G) ≤ ((11/r)^2)^Γ.card * size (ball Γ r) := by
  let n := ⌈10/r⌉₊
  have pn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn : 10/r ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ 11/r := by
    have w : (n:ℝ) < 10/r+1 := Nat.ceil_lt_add_one (by positivity)
    rw [le_div_iff₀ hr]
    have v := mul_lt_mul_of_pos_right w hr
    rw [add_mul,div_mul_cancel₀ _ hr.ne'] at v
    linarith
  apply le_trans (box_bound (n:=n) (R:=2) (Γ:=Γ) hr (by linarith [(div_le_iff₀ hr).mp hn]) pn ?_)
  · rw [sq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_self_le_mul_self (by positivity) hn') _)
      (size_nonneg _)
  intro z _ χ _
  apply (norm_sub_le _ _).trans
  rw [char_norm,norm_one]
  norm_num

#print axioms ball_volume
end ShiftRoth
