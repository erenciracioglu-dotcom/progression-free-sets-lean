import TDigits
import Mathlib.Data.Finset.Prod
noncomputable section
namespace DropFour
open Finset
variable {b d : ℕ} {S : Vec d → Prop} {C : ℝ}

def Alphabet (S : Vec d → Prop) (b : ℕ) (W : Finset ℕ) : Prop :=
  ∀ a ∈ W, a < b^d ∧ ∀ p r : ℕ, r < p → S (block p b (r+p*a) d)

def All (S : Vec d → Prop) (b x : ℕ) : ℕ → Prop
  | 0 => True
  | k+1 => All S b x k ∧ S (block ((b^d)^k) b x d)

lemma periodic {x k : ℕ} (hb : 0 < b) (h : All S b x k) (a : ℕ) :
    All S b (x+(b^d)^k*a) k := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    refine ⟨?_,?_⟩
    · rw [pow_succ,mul_assoc]
      exact ih h.1 _
    · rw [pow_succ,block_period (by positivity) hb]
      exact h.2

lemma append_lt {x y m t : ℕ} (h : x < m) (j : y < t) :
    x+m*y < m*t := by
  calc
    _ < m + m*y := by omega
    _ = m*(y+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ j

lemma append_inj {a b x y n : ℕ} (h : a < n) (i : b < n)
    (e : a+n*x=b+n*y) : a=b ∧ x=y := by
  have hx : x=y := by
    rcases lt_trichotomy x y with h1|h1|h1
    · have hw := append_lt h h1
      omega
    · exact h1
    · have hw := append_lt i h1
      omega
  exact ⟨by rw [hx] at e; omega,hx⟩

lemma repeated {W : Finset ℕ} (hb : 0 < b) (hw : Alphabet S b W) (k : ℕ) :
    ∃ U : Finset ℕ, U.card = W.card^k ∧
      ∀ x ∈ U, x < (b^d)^k ∧ All S b x k := by
  induction k with
  | zero =>
    refine ⟨{0},by simp,?_⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨by simp,True.intro⟩
  | succ k ih =>
    obtain ⟨U,hu,hg⟩ := ih
    let f : ℕ × ℕ → ℕ := fun p => p.1+(b^d)^k*p.2
    have hf : Set.InjOn f ↑(U ×ˢ W) := by
      rintro ⟨x,a⟩ hx ⟨y,c⟩ hy e
      have p := (hg x (mem_product.mp hx).1).1
      have q := (hg y (mem_product.mp hy).1).1
      obtain ⟨r,s⟩ := append_inj (x:=a) (y:=c) p q e
      exact Prod.ext r s
    refine ⟨(U ×ˢ W).image f,?_,?_⟩
    · rw [card_image_of_injOn hf,card_product,hu,pow_succ]
    · intro m hm
      obtain ⟨⟨x,a⟩,hx,rfl⟩ := mem_image.mp hm
      obtain ⟨p,q⟩ := mem_product.mp hx
      obtain ⟨lx,ax⟩ := hg _ p
      obtain ⟨la,aa⟩ := hw _ q
      refine ⟨?_,periodic hb ax a,aa _ _ lx⟩
      rw [pow_succ]
      exact append_lt lx la

def Energy (b : ℕ) (g : Vec d → ℝ) (x : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => Energy b g x k+g (block ((b^d)^k) b x d)

lemma total_bound {g : Vec d → ℝ} (h : ∀ v, S v → |g v| ≤ C)
    {x k : ℕ} (a : All S b x k) : |Energy b g x k| ≤ k*C := by
  induction k with
  | zero => simp [Energy]
  | succ k ih =>
    rw [Energy,Nat.cast_succ,add_mul,one_mul]
    exact le_trans (abs_add_le _ _) (add_le_add (ih a.1) (h _ a.2))

lemma total_gain {g : Vec d → ℝ} (hb : 0 < b)
    (h : ∀ u v w r, S u → S v → S w → S r → (VScope d).ap u v w → (VScope d).ap v w r →
       (VScope d).cost v w ≤ g u+g r-g v-g w)
    {x y z r k : ℕ} (hx : All S b x k) (hy : All S b y k) (hz : All S b z k)
    (hr : All S b r k)
    (eq : x+z=2*y) (eq' : y+r=2*z) :
    0 ≤ Energy b g x k+Energy b g r k-Energy b g y k-Energy b g z k ∧
    (¬ Linked ((b^d)^k) y z →
      (1:ℝ)/(b:ℝ)^2 ≤ Energy b g x k+Energy b g r k-Energy b g y k-Energy b g z k) := by
  induction k with
  | zero =>
    refine ⟨by simp [Energy],fun ht => False.elim (ht ?_)⟩
    simp [Linked]
  | succ k ih =>
    have h1 := ih hx.1 hy.1 hz.1 hr.1
    have h2 := h _ _ _ _ hx.2 hy.2 hz.2 hr.2 (block_tri _ _ eq _) (block_tri _ _ eq' _)
    have cp := cost_pos (block ((b^d)^k) b y d) (block ((b^d)^k) b z d)
    simp only [Energy]
    constructor
    · linarith only [h1.1,h2,cp]
    · intro h3
      rw [pow_succ] at h3
      by_cases h4 : Linked ((b^d)^k) y z
      · have h5 := block_gap (by positivity) hb h4 d h3
        linarith only [h1.1,h2,h5]
      · linarith only [h1.2 h4,h2,cp]

#print axioms repeated
#print axioms total_gain
end DropFour
