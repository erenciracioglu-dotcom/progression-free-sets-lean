import AGMass
import AGRare
noncomputable section
namespace ShiftRoth.Pair.Moving
open Finset Real
open scoped Classical


variable {C c h e θ B K : ℝ} {m : ℕ}

lemma weak_num {x y J : ℝ} (t : Tune e B θ m) (hy : 0 ≤ y)
    (jb : B ≤ J) (p : Paid x y (J+J)) (u : 20*J ≤ m*(e*B)) :
    x*exp (-((m:ℝ)*(e*B))) ≤ e*y/1000 := by
  rw [←two_mul] at p
  have i := cost_numeric hy (by linarith only [t.big,jb]) p
    (c:= -((m:ℝ)*(e*B))+B) (by linarith only [t.big,jb,u])
  apply le_of_mul_le_mul_right _ (exp_pos B)
  rw [exp_add] at i
  linarith only [i,mul_le_mul_of_nonneg_right t.mass hy,hy]

variable {G : Type*} [AddCommGroup G] {S T M Q X : Finset G}
    {P R : G → Finset G} {a : G}

structure Selected (S Q T M X : Finset G) (P R : G → Finset G) (a : G)
    (θ e B c h : ℝ) (m : ℕ) : Prop where
  ha : a ∈ X
  loc : Located Q X
  amount : Paid (size Q) (size X) h
  p : ∀ x ∈ X, P x ⊆ T
  r : ∀ x ∈ X, R x ⊆ M
  left : ∀ x ∈ X, Paid (size T) (size (P x)) c
  right : ∀ x ∈ X, Paid (size M) (size (R x)) c
  wide : ∀ x ∈ X, Wide S (P a) (R a) (P x) (R x) θ e B m (x-a)

theorem choose_shifts (pk : Packed S Q T M θ c C h) (ht : T.Nonempty) (hm : M.Nonempty)
    (sym : Sym S) (t : Tune e B θ m) (bc : B ≤ C+c) (lm : 20*(C+c) ≤ m*(e*B)) :
    ∃ X P R a, Selected S Q T M X P R a θ e B c (h+(B+(2+m*((C+c)+(C+c))))) m := by
  obtain ⟨Z,W,V,f⟩ := pk
  obtain ⟨hw,hv,P,R,src⟩ := f.sources ht hm
  have pl := core_pos c ht
  have pr := core_pos c hm
  have pay := (f.left.trans (Paid.exp_mul _ c)).prod
    (f.right.trans (Paid.exp_mul _ c)) pl.le (size_nonneg _)
  have cost := weak_num t (mul_pos pl pr).le bc pay lm
  obtain ⟨Y,y,a,ha,syz,u⟩ := dual_sample hw hv f.nx sym t cost pl pr P R src
  obtain ⟨w,g⟩ := f.whereX
  refine ⟨Y,P,R,a,ha,⟨w,fun _ hy => g _ (y hy)⟩,?_,fun _ hy => (src _ (y hy)).1,
    fun _ hy => (src _ (y hy)).2.1,fun _ hy => Paid.neg_bound.mpr (src _ (y hy)).2.2.1,
    fun _ hy => Paid.neg_bound.mpr (src _ (y hy)).2.2.2.1,u⟩
  have init : Paid (size Z) (size Z*e) B := by
    unfold Paid
    linarith only [mul_le_mul_of_nonneg_left t.mass (size_nonneg Z)]
  exact f.amount.trans (init.trans (Paid.sample (mul_pos pl pr) (size_nonneg _) pay
    (mul_nonneg (size_nonneg _) (size_nonneg _)) (by linarith only [syz])))

def Small (S X T : Finset G) (P : G → Finset G) (M : Finset G) (a : G) (K B : ℝ) :=
  spreadAvg S X P (heavy X P a (exp K*size T)) M a ≤ exp (-(100*B))

lemma pay_heavy (hx : X.Nonempty) (hp : ∀ x ∈ X, (P x).Nonempty) (a : G) (K : ℝ) (T : Finset G) :
    Paid (size (translate (heavy X P a (exp K*size T)) a)) (size T) K := by
  rw [size_translate]
  exact heavy_bound hx hp a (mul_nonneg (exp_pos _).le (size_nonneg _))

lemma change_position {y x : G} (h : y+(x-a) ∈ Q) : y+x ∈ translate Q a :=
  mem_image.mpr ⟨y+(x-a),h,by abel⟩

theorem Selected.compress (f : Selected S Q T M X P R a θ e B c h m)
    (ht : T.Nonempty) (hm : M.Nonempty) (par : Tune e B θ m)
    (l : Small S X T P (R a) a K B) (r : Small S X M R (P a) a K B) :
    Packed S Q T M ((1+20*e)*θ) (c+200*B) K (h+2) := by
  have hx : X.Nonempty := ⟨a,f.ha⟩
  have hp (x) (h : x ∈ X) := size_pos.mp ((f.left x h).pos (size_pos.mpr ht))
  have hr (x) (h : x ∈ X) := size_pos.mp ((f.right x h).pos (size_pos.mpr hm))
  have low : exp (-(100*B)) ≤ exp (-(80*B))*(1/10) := by
    have u : 10 ≤ exp (20*B) := by linarith only [add_one_le_exp (20*B),par.big]
    apply le_of_mul_le_mul_left _ (exp_pos (20*B))
    rw [←exp_add,show 20*B+ -(100*B) = -(80*B) by ring]
    linarith only [mul_le_mul_of_nonneg_right u (exp_pos (-(80*B))).le]
  unfold Small spreadAvg at l r
  have i := below_markov hx (exp_pos _) (fun x _ => outside_nn S (P x)
    (heavy X P a (exp K*size T)) (R a) (x-a)) (l.trans low)
  have j := below_markov hx (exp_pos _) (fun x _ => outside_nn S (R x)
    (heavy X R a (exp K*size M)) (P a) (x-a)) (r.trans low)
  obtain ⟨Z,z,nz,sz,k⟩ := retain hx i j
  obtain ⟨w,o⟩ := f.loc
  refine ⟨Z,_,_,nz,⟨w,fun _ h => o _ (z h)⟩,
    f.amount.trans (Paid.by_factor (size_nonneg _) (b:=2) (by linarith only [sz]) (by norm_num)),
    pay_heavy hx hp a K T,pay_heavy hx hr a K M,?_⟩
  intro x h
  have u := z h
  obtain ⟨U,V,g,v,y,b,m1,m2,d⟩ := compress_one (hp _ u) (hr _ u) (hp _ f.ha) (hr _ f.ha)
    par (f.wide x u) (k x h).1 (k x h).2
  exact ⟨U,V,g.trans (f.p _ u),v.trans (f.r _ u),(f.left _ u).trans y,(f.right _ u).trans b,
    fun _ e => change_position (m1 _ e),fun _ e => change_position (m2 _ e),d⟩

#print axioms choose_shifts
#print axioms Selected.compress
end ShiftRoth.Pair.Moving
