import TWords
noncomputable section
namespace DropFour
open Finset
variable {b d : ℕ} {S : Vec d → Prop} {C : ℝ}

def Free4 (T : Finset ℕ) : Prop := ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, ∀ r ∈ T, x+z=2*y → y+r=2*z → x=z

def binE (b k : ℕ) (g : Vec d → ℝ) (x : ℕ) : ℤ :=
  ⌊4*(b:ℝ)^2*Energy b g x k⌋

lemma in_levels {g : Vec d → ℝ} {B k x : ℕ}
    (hC : C ≤ B) (h : ∀ v, S v → |g v| ≤ C) (hx : All S b x k) :
    binE b k g x ∈ Icc (-((4*k*b^2*B:ℕ):ℤ)) ((4*k*b^2*B:ℕ):ℤ) := by
  have e := le_trans (total_bound h hx) (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg k))
  have hbnd := mul_le_mul_of_nonneg_left e (show 0 ≤ 4*(b:ℝ)^2 by positivity)
  have hs : |4*(b:ℝ)^2*Energy b g x k| ≤ ((4*k*b^2*B:ℕ):ℝ) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*(b:ℝ)^2 by positivity)]
    push_cast
    linarith only [hbnd]
  obtain ⟨lo,hi⟩ := abs_le.mp hs
  unfold binE
  apply mem_Icc.mpr
  constructor
  · exact Int.le_floor.mpr (by simpa only [Int.cast_neg, Int.cast_natCast] using lo)
  · have ht : 4*(b:ℝ)^2*Energy b g x k < (((4*k*b^2*B:ℕ):ℤ)+1:ℤ) := by
      push_cast at hi ⊢
      linarith
    have := Int.floor_lt.mpr ht
    omega

lemma one_level {g : Vec d → ℝ} (hb : 0 < b)
    (h : ∀ u v w r, S u → S v → S w → S r → (VScope d).ap u v w → (VScope d).ap v w r →
       (VScope d).cost v w ≤ g u+g r-g v-g w)
    {x y z r k : ℕ} (hx : All S b x k) (hy : All S b y k) (hz : All S b z k)
    (hr : All S b r k)
    (lx : x < (b^d)^k) (lz : z < (b^d)^k)
    (e1 : binE b k g x = binE b k g y) (e2 : binE b k g z = binE b k g y)
    (e3 : binE b k g r = binE b k g y)
    (eq : x+z=2*y) (eq' : y+r=2*z) : x=z := by
  by_cases j : Linked ((b^d)^k) y z
  · unfold Linked at j
    have hz0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs j (by omega)
    omega
  have ep := (total_gain hb h hx hy hz hr eq eq').2 j
  have ee := (div_le_iff₀ (show 0 < (b:ℝ)^2 by positivity)).mp ep
  have a : 4*(b:ℝ)^2*Energy b g x k < (binE b k g x:ℝ)+1 := Int.lt_floor_add_one _
  have c : 4*(b:ℝ)^2*Energy b g r k < (binE b k g r:ℝ)+1 := Int.lt_floor_add_one _
  have z0 : (binE b k g z:ℝ) ≤ 4*(b:ℝ)^2*Energy b g z k := Int.floor_le _
  have y0 : (binE b k g y:ℝ) ≤ 4*(b:ℝ)^2*Energy b g y k := Int.floor_le _
  rw [e1] at a
  rw [e3] at c
  rw [e2] at z0
  exfalso
  linarith only [ee,a,c,y0,z0]

theorem finite_transfer {W : Finset ℕ} (hb : 0 < b) (hw : Alphabet S b W)
    (h : Good (VScope d) S C) (k : ℕ) :
    ∃ T : Finset ℕ, T ⊆ Icc 1 ((b^d)^k) ∧ Free4 T ∧
      W.card^k ≤ (1+8*k*b^2*⌈C⌉₊) * T.card := by
  obtain ⟨g,hg,hG⟩ := h
  obtain ⟨U,hu,hx⟩ := repeated hb hw k
  let J := 4*k*b^2*⌈C⌉₊
  let levels := Icc (-(J:ℤ)) (J:ℤ)
  have hl : (0:ℤ) ∈ levels := mem_Icc.mpr ⟨by simp,by simp⟩
  have hm : Set.MapsTo (binE b k g) ↑U ↑levels := by
    intro i hi
    exact in_levels (Nat.le_ceil C) hg (hx i hi).2
  let L := fun e => U.filter (fun x => binE b k g x = e)
  obtain ⟨e,_,maximal⟩ := exists_max_image levels (fun j => (L j).card) ⟨0,hl⟩
  refine ⟨(L e).image Nat.succ,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨by omega,(hx i (mem_filter.mp hi).1).1⟩
  · intro x hx' y hy' z hz' r hr' eq eq'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx'
    obtain ⟨u,hh,rfl⟩ := mem_image.mp hy'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz'
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr'
    obtain ⟨s1,s2⟩ := mem_filter.mp hs
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    obtain ⟨u1,u2⟩ := mem_filter.mp hh
    obtain ⟨v1,v2⟩ := mem_filter.mp hv
    apply congrArg Nat.succ
    exact one_level hb hG (hx a a1).2 (hx u u1).2 (hx v v1).2 (hx s s1).2 (hx a a1).1 (hx v v1).1
      (a2.trans u2.symm) (v2.trans u2.symm) (s2.trans u2.symm) (by omega) (by omega)
  · have card : levels.card = 1+8*k*b^2*⌈C⌉₊ := by
      unfold levels
      rw [Int.card_Icc]
      have eq : (J:ℤ)+1-(-(J:ℤ)) = ((1+8*k*b^2*⌈C⌉₊:ℕ):ℤ) := by
        unfold J
        push_cast
        ring
      rw [eq,Int.toNat_natCast]
    rw [card_image_of_injective _ Nat.succ_injective,← card,← hu,card_eq_sum_card_fiberwise hm]
    simpa only [smul_eq_mul] using
      sum_le_card_nsmul levels (fun j => (L j).card) (L e).card maximal

theorem tower_transfer {η : ℝ} (he : 0 < η) (hu : η ≤ 1) (d : ℕ) :
    ∃ R : ℕ, ∀ b k : ℕ, 0 < b → ∀ W : Finset ℕ,
      Alphabet (d:=d+1) (tower η d).aux b W →
      ∃ T : Finset ℕ, T ⊆ Icc 1 ((b^(d+1))^k) ∧ Free4 T ∧
        W.card^k ≤ (1+8*k*b^2*R)*T.card := by
  obtain ⟨_,C,_,h⟩ := all_depths he hu d
  rw [scopes] at h
  exact ⟨⌈C⌉₊,fun _ k hb _ hw => finite_transfer hb hw h k⟩

#print axioms finite_transfer
#print axioms tower_transfer
end DropFour
