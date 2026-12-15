import SBase
noncomputable section
namespace DropThree
def left (x : ℝ) : ℝ := ⌊x⌋
def right (x : ℝ) : ℝ := left x + 1
def highQ (s w : ℝ) : ℝ := ⌈s + (37/25:ℝ)*(right w -120000)⌉
def lowQ (s w : ℝ) : ℝ := ⌊s + (37/25:ℝ)*left w⌋
def child (q : ℝ) : ℝ := 31344 - (13/250:ℝ)*q
def U (w : ℝ) : ℝ := 40896+(1163/1000:ℝ)*w
def auxH (w : ℝ) : ℝ := ⌈U (right w -120000)⌉
def auxL (w : ℝ) : ℝ := ⌊U (left w)⌋
def auxChild (v : ℝ) : ℝ := 31728-(11/500:ℝ)*v

lemma ends (x : ℝ) : left x ≤ x ∧ x < right x ∧ right x = left x + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _,rfl⟩

lemma hb (s w : ℝ) :
    s+(37/25:ℝ)*(right w-120000) ≤ highQ s w ∧
    highQ s w < s+(37/25:ℝ)*(right w-120000)+1 :=
  ⟨Int.le_ceil _,Int.ceil_lt_add_one _⟩

lemma lb (s w : ℝ) :
    lowQ s w ≤ s+(37/25:ℝ)*left w ∧
    s+(37/25:ℝ)*left w < lowQ s w + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma qhigh {s w : ℝ} (hs : State s) (a : 60000 ≤ w) (b : w < 180000) :
    -72000 ≤ highQ s w ∧ highQ s w ≤ 144000 := by
  unfold State at hs
  have he := ends w
  have h := hb s w
  constructor <;> linarith

lemma qlow {s w : ℝ} (hs : State s) (a : 0 ≤ w) (b : w < 60000) :
    19200 ≤ lowQ s w ∧ lowQ s w ≤ 144000 := by
  have hw : 0 ≤ left w := by unfold left; exact_mod_cast (Int.floor_nonneg.mpr a)
  have he := ends w
  have h := lb s w
  unfold State at hs
  -- The lower endpoint is integral.
  have hu : (19200:ℤ) ≤ ⌊s+(37/25:ℝ)*left w⌋ := Int.le_floor.mpr (by norm_num; linarith)
  constructor
  · unfold lowQ
    exact_mod_cast hu
  · linarith

lemma child_ok {q : ℝ} (a : -72000 ≤ q) (b : q ≤ 144000) : State (child q) := by
  unfold State child
  constructor <;> linarith

lemma aux_ok {w : ℝ} (a : -60001 ≤ w) (b : w ≤ 60001) : State (auxChild w) := by
  unfold State auxChild
  constructor <;> linarith

lemma main_transfer {x y z a b c : ℝ} (hs : Near a b c)
    (hw : x+z = 2*y+240000) :
    2*lowQ b y ≤ highQ a x + highQ c z ∧
    Near (child (highQ a x)) (child (lowQ b y)) (child (highQ c z)) := by
  have hx := ends x
  have hy := ends y
  have hz := ends z
  have px := hb a x
  have py := lb b y
  have pz := hb c z
  unfold Near at hs
  have lower : -1 < highQ a x + highQ c z - 2*lowQ b y := by linarith
  have upper : highQ a x + highQ c z - 2*lowQ b y < 11 := by linarith
  constructor
  · unfold highQ lowQ at lower ⊢
    generalize ⌈a+(37/25:ℝ)*(right x-120000)⌉ = i at *
    generalize ⌈c+(37/25:ℝ)*(right z-120000)⌉ = j at *
    generalize ⌊b+(37/25:ℝ)*left y⌋ = k at *
    have hlo : (-1:ℤ) < i+j-2*k := by exact_mod_cast lower
    exact_mod_cast (show 2*k ≤ i+j by omega)
  · unfold Near child
    constructor <;> linarith only [lower,upper]

lemma aux_transfer {x y z : ℝ} (hw : x+z=2*y+240000) :
    2*auxL y ≤ auxH x + auxH z ∧
    Near (auxChild (right x-120000)) (auxChild (left y)) (auxChild (right z-120000)) := by
  have hx := ends x
  have hy := ends y
  have hz := ends z
  have px : U (right x-120000) ≤ auxH x := Int.le_ceil _
  have py : auxL y ≤ U (left y) := Int.floor_le _
  have pz : U (right z-120000) ≤ auxH z := Int.le_ceil _
  unfold U at px py pz
  unfold Near auxChild
  constructor
  · linarith
  · constructor <;> linarith

theorem propagate {x y z q r s : ℝ} (h : Tri x y z)
    (yy : 0 ≤ fold y) (ax : x < 180000) (az : z < 180000)
    (hx : q ≤ x) (hz : s ≤ z) (hy : fold y < r) (cut : 2*r ≤ q+s) :
    x+z = 2*fold y + 240000 ∧ fold y < 60000 := by
  obtain ⟨k,hk⟩ := tri_fold h
  have a : (0:ℝ) < (k:ℝ) := by linarith
  have b : (k:ℝ) < 2 := by linarith
  have aa : (0:ℤ) < k := by exact_mod_cast a
  have bb : k < (2:ℤ) := by exact_mod_cast b
  have h1 : k=1 := by omega
  rw [h1,Int.cast_one] at hk
  constructor <;> linarith
end DropThree

