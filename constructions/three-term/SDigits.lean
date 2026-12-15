import STower
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Int.Interval
noncomputable section
namespace DropThree

def VScope : (d : ℕ) → Scope (Vec d)
  | 0 => empty
  | d+1 => (VScope d).more

lemma scopes (η : ℝ) (d : ℕ) : (tower η d).space = VScope d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (tower η d).space.more = (VScope d).more
    rw [ih]

-- Shift p is the place value of the lowest digit of this block.
def atDigit (m x : ℕ) := (240000:ℝ)*Int.fract ((x:ℝ)/m)
def block (p b x : ℕ) : (d : ℕ) → Vec d
  | 0 => ()
  | d+1 => (atDigit (p*b^(d+1)) x,block p b x d)
def Linked (p y z : ℕ) := (p:ℤ) ∣ 2*((z:ℤ)-(y:ℤ))

lemma digit_tri {x y z : ℕ} (m : ℕ) (h : x+z = 2*y) :
    Tri (atDigit m x) (atDigit m y) (atDigit m z) := by
  have h' : (x:ℝ)+z=2*y := by exact_mod_cast h
  refine ⟨2*⌊(y:ℝ)/m⌋-⌊(x:ℝ)/m⌋-⌊(z:ℝ)/m⌋,?_⟩
  unfold atDigit Int.fract
  push_cast
  have hx : (x:ℝ)/m+z/m=2*((y:ℝ)/m) := by rw [← add_div,h',mul_div_assoc]
  linarith

lemma block_tri {x y z : ℕ} (p b : ℕ) (h : x+z=2*y) (d : ℕ) :
    (VScope d).ap (block p b x d) (block p b y d) (block p b z d) := by
  induction d with
  | zero => exact True.intro
  | succ d ih => exact ⟨digit_tri _ h,ih⟩

lemma qgap {p b y z : ℕ} (hp : 0 < p) (hb : 0 < b)
    (lo : Linked p y z) (hi : ¬Linked (p*b) y z) (j : ℤ) :
    (1:ℝ) / (b:ℝ)^2 ≤
      (atDigit (p*b) z-atDigit (p*b) y + 120000*(j:ℝ))^2 := by
  obtain ⟨a,ha⟩ := lo
  let c : ℤ := j+2*⌊(y:ℝ)/(p*b)⌋-2*⌊(z:ℝ)/(p*b)⌋
  have nz : a+(b:ℤ)*c ≠ 0 := by
    intro e
    apply hi
    refine ⟨-c,?_⟩
    push_cast
    rw [ha,show a = -(b:ℤ)*c by linarith]
    ring
  have ss : (1:ℤ) ≤ (a+(b:ℤ)*c)^2 := by
    generalize a+(b:ℤ)*c = k at nz ⊢
    rcases lt_or_gt_of_ne nz with hn|hn
    · have hh : k ≤ -1 := by omega
      nlinarith
    · have hh : 1 ≤ k := by omega
      nlinarith
  have ss' : (1:ℝ) ≤ ((a:ℝ)+(b:ℝ)*(c:ℝ))^2 := by exact_mod_cast ss
  have hreal : 2*((z:ℝ)-(y:ℝ)) = (p:ℝ)*(a:ℝ) := by exact_mod_cast ha
  have eq : (atDigit (p*b) z-atDigit (p*b) y+120000*(j:ℝ))*(b:ℝ) =
      120000*((a:ℝ)+(b:ℝ)*(c:ℝ)) := by
    unfold atDigit Int.fract c
    push_cast
    field_simp
    linear_combination 120000*hreal
  apply (div_le_iff₀ (by positivity : 0 < (b:ℝ)^2)).mpr
  rw [← mul_pow,eq,mul_pow]
  linarith

lemma digit_gap {p b y z : ℕ} (hp : 0 < p) (hb : 0 < b)
    (lo : Linked p y z) (hi : ¬Linked (p*b) y z) :
    (1:ℝ)/(b:ℝ)^2 ≤ dc (atDigit (p*b) y) (atDigit (p*b) z) := by
  refine le_min ?_ (le_min ?_ ?_)
  · rw [div_le_iff₀ (by positivity : 0 < (b:ℝ)^2)]
    have h : (1:ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  · simpa using qgap hp hb lo hi 0
  · have hf (w : ℝ) : ∃ j : ℤ, fold w=w+120000*(j:ℝ) := by
      unfold fold
      split
      · exact ⟨0,by simp⟩
      · exact ⟨-1,by push_cast; ring⟩
    obtain ⟨i,hi'⟩ := hf (atDigit (p*b) z)
    obtain ⟨j,hj'⟩ := hf (atDigit (p*b) y)
    rw [hi',hj']
    have h := qgap hp hb lo hi (i-j)
    push_cast at h
    linarith only [h]

lemma cost_pos {d : ℕ} (x y : Vec d) : 0 ≤ (VScope d).cost x y := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact add_nonneg (dc_nonneg _ _) (ih x.2 y.2)

lemma block_gap {p b y z : ℕ} (hp : 0 < p) (hb : 0 < b)
    (lo : Linked p y z) (d : ℕ) (hi : ¬ Linked (p*b^d) y z) :
    (1:ℝ)/(b:ℝ)^2 ≤ (VScope d).cost (block p b y d) (block p b z d) := by
  induction d with
  | zero => simp at hi; contradiction
  | succ d ih =>
    by_cases h : Linked (p*b^d) y z
    · show _ ≤ dc (atDigit (p*b^(d+1)) y) (atDigit (p*b^(d+1)) z) +
        (VScope d).cost (block p b y d) (block p b z d)
      rw [pow_succ b d,← mul_assoc p (b^d) b] at hi ⊢
      exact le_add_of_le_of_nonneg (digit_gap (by positivity) hb h hi) (cost_pos _ _)
    · exact le_add_of_nonneg_of_le (dc_nonneg _ _) (ih h)

lemma block_period {p b : ℕ} (hp : 0 < p) (hb : 0 < b) (x i d : ℕ) :
    block p b (x+p*b^d*i) d = block p b x d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    have hh (m : ℕ) (hm : 0 < m) : atDigit m (x+m*i) = atDigit m x := by
      unfold atDigit
      push_cast
      rw [show ((x:ℝ)+m*i)/m=(x:ℝ)/m+i by field_simp,Int.fract_add_natCast]
    change (atDigit _ _,block _ _ _ d) = (atDigit _ _,block _ _ _ d)
    rw [hh _ (by positivity)]
    rw [pow_succ b d,← mul_assoc p (b^d) b,mul_assoc (p*b^d) b i,ih]

lemma atDigit_eq {m x : ℕ} (h : x < m) :
    atDigit m x = 240000*((x:ℝ)/(m:ℝ)) := by
  have hh : (x:ℝ) < m := by exact_mod_cast h
  have hm : 0 < (m:ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) hh
  unfold atDigit
  rw [Int.fract_eq_self.mpr ⟨by positivity,(div_lt_one hm).mpr hh⟩]

#print axioms block_gap
end DropThree

