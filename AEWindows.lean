import AEStage
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical

lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x^(n+1) + ((n:ℝ)+1)*x^n*(y-x) ≤ y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have a := mul_le_mul_of_nonneg_left ih hy
    have b := mul_nonneg (show 0 ≤ ((n:ℝ)+1)*x^n by positivity) (sq_nonneg (y-x))
    simp only [pow_succ] at *
    linarith only [a,b]

variable {G : Type*} [AddCommGroup G]

lemma mean_lower {P M : Finset G} (hp : P.Nonempty) (hm : M.Nonempty)
    {F : G → ℝ} (hf : ∀ d, 0 ≤ F d) {u : ℝ} (hu : 0 ≤ u) (h : u ≤ energy F P M)
    (n : ℕ) :
    size P * size M * u^n ≤ pairSum P M (fun i j => F (i-j)^n) := by
  cases n with
  | zero => simp only [pow_zero,pair_size,mul_one,le_refl]
  | succ n =>
    let c := ((n:ℝ)+1)*u^n
    have hc : 0 ≤ c := by dsimp [c]; positivity
    rw [pair_avg hp hm]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (size_nonneg _) (size_nonneg _))
    let f := fun x => u^(n+1) + c*(x-u)
    have av (S : Finset G) (hS : S.Nonempty) (g : G → ℝ) :
        avg S (fun i => f (g i)) = f (avg S g) := by
      dsimp only [f]
      rw [avg_add S (fun _ => u^(n+1)),avg_const hS,mul_avg,
        avg_sub S g (fun _ => u),avg_const hS]
    calc
      _ ≤ f (energy F P M) := le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr h))
      _ = avg P (fun i => avg M (fun j => f (F (i-j)))) := by
        unfold energy
        rw [←av P hp]
        apply avg_congr
        intro i _
        exact (av M hm (fun j => F (i-j))).symm
      _ ≤ _ := avg_mono fun i _ => avg_mono fun j _ => tangent hu (hf _) _

def win (P B : Finset G) (a : G) := P.filter (fun x => x-a ∈ B)

def translate (B : Finset G) (a : G) := B.image (fun y => a+y)

lemma translate_mem {B : Finset G} {a x : G} :
    x ∈ translate B a ↔ x-a ∈ B := by
  constructor
  · intro xh
    obtain ⟨y,hy,rfl⟩ := mem_image.mp xh
    simpa [add_comm] using hy
  intro hx
  exact mem_image.mpr ⟨x-a,hx,by abel⟩

lemma size_translate (B : Finset G) (a : G) : size (translate B a) = size B := by
  unfold size translate
  exact congrArg Nat.cast (card_image_of_injective B (add_right_injective a))

lemma translate_sub {B D : Finset G} (a : G) (h : B ⊆ D) :
    translate B a ⊆ translate D a := image_mono _ h

lemma win_sub (P B : Finset G) (a : G) :
    win P B a ⊆ translate B a :=
  fun _ hx => translate_mem.mpr (mem_filter.mp hx).2

variable [Fintype G]

lemma window_sum (P B : Finset G) (f : G → ℝ) :
    (∑ a, ∑ y ∈ win P B a, f y) = size B * ∑ y ∈ P, f y := by
  unfold win
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro y _
  let E : Equiv.Perm G := ⟨(y-·),(y-·),fun _ => sub_sub_cancel _ _,fun _ => sub_sub_cancel _ _⟩
  calc
    _ = ∑ a, (if a ∈ B then f y else (0:ℝ)) :=
      Equiv.sum_comp E (fun a => if a ∈ B then f y else (0:ℝ))
    _ = _ := by rw [←sum_filter]; simp [size]

lemma window_total (P B : Finset G) :
    ∑ a, size (win P B a) = size B * size P := by
  simpa [size] using window_sum P B (fun _ => 1)

lemma choose_win {P B W : Finset G} (hp : P.Nonempty) (hb : B.Nonempty)
    (guard : ∀ y ∈ P, ∀ d ∈ B, y-d ∈ W)
    (f : G → ℝ) {σ β q : ℝ} (hσ : 1 ≤ σ) (hβ : 0 < β) (hq : 0 ≤ q)
    (h : σ ≤ avg P f) (hf : ∀ y ∈ P, f y ≤ 1/β)
    (cost : size W * q ≤ size B * size P * β / 10000) :
    ∃ a : G, q ≤ size (win P B a) ∧ (999:ℝ)/1000*σ ≤ avg (win P B a) f := by
  by_contra! neg
  let t := 999/1000*σ
  have t0 : 0 ≤ t := by unfold t; linarith
  have bound (a : G) : (∑ x ∈ win P B a, f x) ≤
      size (win P B a)*t + flag (a ∈ W)*(q/β) := by
    by_cases ha : (win P B a).Nonempty
    · obtain ⟨x,hx⟩ := ha
      have xp := (mem_filter.mp hx).1
      have aw := guard x xp _ (mem_filter.mp hx).2
      rw [sub_sub_cancel] at aw
      rw [flag_one aw,one_mul]
      by_cases big : q ≤ size (win P B a)
      · have av : avg (win P B a) f < t := neg a big
        rw [←size_avg (show (win P B a).Nonempty from ⟨x,hx⟩)]
        exact (mul_le_mul_of_nonneg_left av.le (size_nonneg _)).trans
          (le_add_of_nonneg_right (div_nonneg hq hβ.le))
      · have p := sum_bound (s:=win P B a) (f:=f) (b:=1/β)
          (fun x hx => hf x (mem_filter.mp hx).1)
        rw [mul_one_div] at p
        exact p.trans ((div_le_div_of_nonneg_right (le_of_not_ge big) hβ.le).trans
          (le_add_of_nonneg_left (mul_nonneg (size_nonneg _) t0)))
    · rw [not_nonempty_iff_eq_empty.mp ha]
      simp only [sum_empty,size,card_empty,Nat.cast_zero,zero_mul,zero_add]
      exact mul_nonneg (flag_nn _) (div_nonneg hq hβ.le)
  have all := sum_le_sum (s:=univ) (fun a _ => bound a)
  rw [window_sum,sum_add_distrib,←sum_mul,←sum_mul,window_total,sum_mem] at all
  have lower := mul_le_mul_of_nonneg_left h (size_nonneg P)
  rw [size_avg hp] at lower
  have p := mul_le_mul_of_nonneg_left lower (size_nonneg B)
  have lim : size W * (q/β) ≤ size B * size P / 10000 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hβ).mpr
    linarith only [cost]
  unfold t at all
  have hi := mul_pos (size_pos.mpr hb) (size_pos.mpr hp)
  linarith only [p,lim,all,hi,mul_le_mul_of_nonneg_left hσ hi.le]

lemma local_price {P D B U W : ℝ} (pu : 0 < U) (pd : 0 < D)
    (pp : 0 < P) (pb : 0 < B) (_pw : 0 ≤ W)
    {L c β : ℝ} (hβ : exp (-L) ≤ β)
    (price : Paid D P c) (bw : W ≤ 2*D) (ub : U ≤ 2*B) :
    W * (exp (-(c+L+100))*U) ≤ B * P * β / 10000 := by
  have a := Paid.neg_bound.mp price
  have b := mul_le_mul a hβ (exp_pos _).le pp.le
  have v := mul_le_mul bw ub pu.le (by positivity)
  have z : exp (-100) * 40000 ≤ 1 := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    linarith only [big_exp]
  have w := mul_le_mul_of_nonneg_left v (exp_pos (-(c+L+100))).le
  rw [show -(c+L+100) = -100 + (-c + (-L)) by ring,exp_add,exp_add] at w ⊢
  linarith only [w,mul_le_mul_of_nonneg_left b pb.le,
    mul_le_mul_of_nonneg_right z (show 0 ≤ B*D*exp (-c)*exp (-L) by positivity)]
end ShiftRoth
