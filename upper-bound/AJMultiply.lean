import AJDiff
noncomputable section
namespace RankinAP
open Finset
open scoped Classical
variable {k n d e : ℕ} {f g : ℕ → ℤ} {a b : ℤ}

def ProductRule (d e : ℕ) := ∃ c : ℤ, 0 < c ∧
    ∀ ⦃k : ℕ⦄ ⦃f g : ℕ → ℤ⦄ ⦃a b : ℤ⦄, Lead d k f a → Lead e k g b →
      Lead (d+e) k (fun i => f i*g i) (c*a*b)

lemma left_zero (e : ℕ) : ProductRule 0 e := by
  refine ⟨1,by decide,?_⟩
  intro k f g a b u v
  rw [zero_add,one_mul]
  intro i hi
  have j : ∀ l < k, f l*g l = a*g l := by
    intro l hl
    have h : f l = a := u l (by omega)
    rw [h]
  rw [diff_congr e (f:=fun l => f l*g l) (g:=fun l => a*g l) j hi,diff_scale,v i hi]

lemma ProductRule.flip (p : ProductRule d e) : ProductRule e d := by
  obtain ⟨c,h,w⟩ := p
  refine ⟨c,h,?_⟩
  intro k f g a b u v
  rw [Nat.add_comm,show c*a*b=c*b*a by ring]
  exact (w v u).congr fun i _ => mul_comm _ _

lemma combine (l : ProductRule d (e+1)) (r : ProductRule (d+1) e) :
    ProductRule (d+1) (e+1) := by
  obtain ⟨c,h,w⟩ := l
  obtain ⟨c',h',w'⟩ := r
  refine ⟨c+c',by omega,?_⟩
  intro k f g a b u v
  have x := w u.delta v.shift
  have y := w' u.down v.delta
  rw [show d+1+e=d+(e+1) by omega] at y
  rw [show d+1+(e+1)=d+(e+1)+1 by omega,
    show (c+c')*a*b=c*a*b+c'*a*b by ring]
  apply Lead.succ
  exact (x.add y).congr fun i _ => by unfold delta shift;ring

theorem product_rule (d e : ℕ) : ProductRule d e := by
  induction d generalizing e with
  | zero => exact left_zero e
  | succ d ih =>
    induction e with
    | zero => exact (left_zero _).flip
    | succ e he => exact combine (ih _) he

lemma Poly.mul (h : Poly d k f) (u : Poly e k g) : Poly (d+e) k (fun i => f i*g i) := by
  obtain ⟨_,_,w⟩ := product_rule d e
  obtain ⟨_,h'⟩ := h
  obtain ⟨_,u'⟩ := u
  exact ⟨_,w h' u'⟩

#print axioms product_rule
end RankinAP
