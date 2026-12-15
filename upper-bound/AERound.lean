import AELevel
noncomputable section
namespace ShiftRoth
open Real Finset
open scoped Classical

variable {J H R L k v w : ℝ}

def lossFrac (R k : ℝ) := 1 - k/(1000*R)

lemma fraction {R k : ℝ} (hk : 1 ≤ k) (hr : k ≤ R) :
    (999:ℝ)/1000 ≤ lossFrac R k ∧ lossFrac R k ≤ 1 := by
  have p : 0 < R := by linarith
  have aa : k/(1000*R) ≤ 1/1000 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have bb : 0 ≤ k/(1000*R) := div_nonneg (by linarith) (by positivity)
  unfold lossFrac
  constructor <;> linarith

lemma power_small {n : ℕ} (hk : 1 ≤ k) (hr : k ≤ R)
    (hn : 200000*R*k ≤ (n:ℝ)) :
    40000000000 * (lossFrac R k)^n ≤ 1 ∧
    (lossFrac R k)^n ≤ exp (-(10*k^2))/2 := by
  have h0 : 0 < k := by linarith
  have r0 : 0 < R := by linarith
  have a : (lossFrac R k)^n ≤ exp (-100 - 10*k^2) := by
    have p := (fraction hk hr).1
    have x : lossFrac R k ≤ exp (-(k/(1000*R))) := by
      unfold lossFrac
      linarith [add_one_le_exp (-(k/(1000*R)))]
    apply le_trans (pow_le_pow_left₀ (show 0 ≤ lossFrac R k by linarith) x n)
    rw [←exp_nat_mul,exp_le_exp]
    have y : 200*k^2 ≤ (n:ℝ)*(k/(1000*R)) := by
      rw [←mul_div_assoc]
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_right hn h0.le]
    nlinarith
  have b : (lossFrac R k)^n * exp 100 ≤ exp (-(10*k^2)) := by
    apply le_trans (mul_le_mul_of_nonneg_right a (exp_pos 100).le)
    rw [←exp_add]
    exact le_of_eq (congrArg exp (by ring))
  have nv : 0 ≤ (lossFrac R k)^n := pow_nonneg (by linarith [(fraction hk hr).1]) _
  have c := mul_le_mul_of_nonneg_left big_exp nv
  have t : exp (-(10*k^2)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  constructor <;> linarith

lemma ret_cost {β : ℝ} {n : ℕ} (hβ : exp (-L) ≤ β) (hw : 1 ≤ w)
    (hL : 0 ≤ L) (hn : (n:ℝ) ≤ 400000*R*k) :
    exp (-(400000*L*R*k)) ≤ (β*w)^n := by
  have bp := lt_of_lt_of_le (exp_pos _) hβ
  calc
    _ ≤ exp (n*(-L)) := exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hn hL])
    _ = exp (-L)^n := exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (hβ.trans (le_mul_of_one_le_right bp.le hw)) n

lemma cost_back {x y c : ℝ} (p : 0 ≤ x) (h : x*c/8 ≤ y)
    (hc : exp (-(400000*L*R*k)) ≤ c)
    (hd : 1 ≤ L*R*k) : Paid x y (1000000*L*R*k) := by
  rw [Paid.neg_bound]
  apply le_trans _ h
  have v : 8*exp (-(1000000*L*R*k)) ≤ c := by
    apply le_trans _ hc
    have b : 8 ≤ exp 8 := by linarith [add_one_le_exp 8]
    apply le_trans (mul_le_mul_of_nonneg_right b (exp_pos _).le)
    rw [←exp_add,exp_le_exp]
    linarith
  linarith only [mul_le_mul_of_nonneg_right v p]

lemma cost_forwards {x y z c : ℝ} (px : 0 ≤ x)
    (h : x * exp (H*k) * c / 16 ≤ y)
    (p : Paid z x (40*(R^2-k^2))) (hc : exp (-(400000*L*R*k)) ≤ c)
    (hk : 1 ≤ k) (hR : 1 ≤ R) (hl : R ≤ L) (hh : 10000000*L*R ≤ H) :
    Paid z y (-(H*k/2)) := by
  have rr := mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ R)
  have lr : 1 ≤ L*R := by nlinarith
  have lrk : L*R ≤ L*R*k := le_mul_of_one_le_right (by linarith) hk
  rw [Paid.inv_bound]
  apply le_trans (mul_le_mul_of_nonneg_left p.le_exp (exp_pos _).le)
  apply le_trans _ h
  have v : 16 * (exp (H*k/2)*exp (40*(R^2-k^2))) ≤ exp (H*k)*c := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hc (exp_pos _).le)
    have b : 16 ≤ exp 16 := by linarith [add_one_le_exp 16]
    apply le_trans (mul_le_mul_of_nonneg_right b (by positivity))
    rw [←exp_add,←exp_add,←exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ k by linarith),sq_nonneg k]
  linarith only [mul_le_mul_of_nonneg_right v px]

variable {G : Type*} [AddCommGroup G]
def Better (F : G → ℝ) (Y M Q : Finset G) (L H R w : ℝ) :=
  ∃ k : ℝ, 1 ≤ k ∧ k ≤ R ∧
    ∃ U ⊆ ((Q ×ˢ Q).image (fun x => x.1-x.2) ×ˢ Y).image plus,
      ∃ V ⊆ M, Paid (size Y) (size U) (-(H*k/2)) ∧
        Paid (size M) (size V) (1000000*L*R*k) ∧ rows F (lossFrac R k*(lossFrac R k*w)) U V

variable [Fintype G]
variable {S M Q Y A : Finset G} {b : ℝ}

theorem open_round (par : Frame J H R) (hA : A.Nonempty)
    (hM : M.Nonempty) (hR : R ≤ L) (hH : 10000000*L*R ≤ H)
    (hb : 0 < b) (hβ : exp (-L) ≤ size A / b)
    (hw : 101/100 ≤ w) (hS : ∀ a ∈ S, w ≤ corr A b a)
    (op : OpenLevel S M Q Y J H R) : Better (corr A b) Y M Q L H R w := by
  obtain ⟨k,T,X,l,nc⟩ := op
  have hk := l.one
  have hr := l.up
  have rk := par.r
  have k0 : 0 < k := by linarith
  have r0 : 0 < R := by linarith
  have lr : 1 ≤ L * R := by nlinarith
  have lrk : 1 ≤ L*R*k := one_le_mul_of_one_le_of_one_le lr hk
  obtain ⟨n,_,nl,nu⟩ := ceil_cost (a:=200000*R*k) (b:=1) (by norm_num) (by
    nlinarith [one_le_mul_of_one_le_of_one_le rk hk])
  rw [mul_one] at nl nu
  obtain ⟨t1,t2⟩ := power_small hk hr nl
  have vf := (fraction hk hr).1
  have vp : 0 ≤ lossFrac R k := by linarith
  have uw : 1 ≤ lossFrac R k * w := by
    nlinarith [mul_le_mul_of_nonneg_right vf (by linarith : 0 ≤ w)]
  have mo : (lossFrac R k * w)^n ≤ exp (-(10*k^2))/2 * w^n := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right t2 (pow_nonneg (by linarith) _)
  have weak := l.weak
  have a := move_or_concentrate l.tn hM weak.1 hA (exp_pos (-(10*k^2)))
    (exp_le_one_iff.mpr (by nlinarith)) hb (show 0 ≤ w by linarith)
    (show 0 < lossFrac R k * w by linarith) vp (exp_pos (H*k)) hS weak.2.2.2 mo t1
  obtain ⟨U,us,V,vs,uh,vh,gr⟩ := a.resolve_left nc
  have price := ret_cost hβ uw (by linarith) (show (n:ℝ) ≤ 400000*R*k by linarith)
  refine ⟨k,hk,hr,U,?_,V,vs,
    cost_forwards (size_nonneg _) uh l.tcost price hk rk hR hH,
    cost_back (size_nonneg _) vh price lrk,gr⟩
  apply us.trans
  apply image_mono
  intro p hp
  exact mem_product.mpr ⟨weak.2.1 (mem_product.mp hp).1,l.sub (mem_product.mp hp).2⟩

theorem single_round {D W : Finset G}
    (par : Frame J H R) (input : Inputs S M Q Y D J)
    (hA : A.Nonempty) (hY : Y.Nonempty) (hQ : Q.Nonempty)
    (wh : ∀ x ∈ Q, ∀ y ∈ Y, y+x ∈ W) (wc : Paid (size W) (size Y) (H*R))
    (hR : R ≤ L) (hH : 10000000*L*R ≤ H)
    (hb : 0 < b) (hβ : exp (-L) ≤ size A / b)
    (hw : 101/100 ≤ w) (hS : ∀ a ∈ S, w ≤ corr A b a) :
    Last S M Q Y J H R ∨ Better (corr A b) Y M Q L H R w := by
  rcases levels par input hY hQ wh wc with last|op
  · exact .inl last
  exact .inr (open_round par hA input.m hR hH hb hβ hw hS op)

#print axioms single_round
end ShiftRoth
