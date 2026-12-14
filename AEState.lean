import AERound
noncomputable section
namespace ShiftRoth
open Real Finset
open scoped Classical

lemma Paid.self_nonneg {x c : ℝ} (h : Paid x x c) (hx : 0 < x) : 0 ≤ c := by
  apply Real.one_le_exp_iff.mp
  apply le_of_mul_le_mul_right _ hx
  rw [one_mul]
  exact h

variable {G : Type*} [AddCommGroup G]
variable {L J H R σ c t k w : ℝ}

structure StageSize (L J H R σ c : ℝ)  : Prop extends Frame J H R where
  sb : 103 / 100 ≤ σ
  sp : R ≤ L
  hp : 10000000*L*R ≤ H
  cap : c + 1000000*L*R^2 ≤ J

lemma StageSize.head {L J H R σ c : ℝ} (par : StageSize L J H R σ c) : c ≤ J := by
  have l : 0 ≤ L := by linarith [par.r,par.sp]
  linarith [par.cap,mul_nonneg l (sq_nonneg R)]

structure Region (D U Q : Finset G) (R : ℝ) (A : ℝ → Finset G) : Prop where
  dn : D.Nonempty
  un : U.Nonempty
  qn : Q.Nonempty
  qs : Sym Q
  encl : ∀ t : ℝ, 0 ≤ t → t ≤ 2*R → A t ⊆ U
  step : ∀ t k : ℝ, 0 ≤ t → t ≤ R → 1 ≤ k → k ≤ R →
      ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ A t, z+(x-y) ∈ A (t+k)
  source : ∃ W : Finset G, size W ≤ 2*size U ∧ ∀ x ∈ Q, ∀ y ∈ U, y+x ∈ W
  support : ∃ V : Finset G, size V ≤ 2*size D ∧
    ∀ y ∈ U, ∀ z ∈ U, ∀ x ∈ D, x+(y-z) ∈ V

structure Current (D U Y M : Finset G) (A : ℝ → Finset G) (F : G → ℝ)
    (L H R σ c t w : ℝ) : Prop where
  t0 : 0 ≤ t
  tt : t ≤ R
  yy : Y ⊆ A t
  mm : M ⊆ D
  yc : Paid (size U) (size Y) (c-H*t/2)
  mc : Paid (size D) (size M) (c+1000000*L*R*t)
  wt : (998/1000*R-t/500)*σ ≤ R*w
  top : w ≤ σ
  row : rows F w Y M

def Ended (F : G → ℝ) (D U Q : Finset G) (L J H R σ c : ℝ) :=
  ∃ Y ⊆ U, ∃ M ⊆ D, ∃ Z ⊆ Q, ∃ S : Finset G,
    Y.Nonempty ∧ M.Nonempty ∧ Z.Nonempty ∧
    Paid (size U) (size Y) (c+1000000*L*R^2) ∧
    Paid (size D) (size M) (c+1000000*L*R^2) ∧
    Paid (size Q) (size Z) (10^20*J*H) ∧
    (∀ a ∈ S, 995/1000*σ ≤ F a) ∧
    (∀ y ∈ Y, (9999:ℝ)/10000 ≤ goodAt S M y) ∧ Period S M Z Y

lemma lose_threshold (ht : (998/1000*R-t/500)*σ ≤ R*w) (h : w ≤ σ)
    (hw : 0 < w) (hk : 1 ≤ k) (hr : k ≤ R) :
    (998/1000*R-(t+k)/500)*σ ≤ R*(lossFrac R k*(lossFrac R k*w)) ∧
      lossFrac R k*(lossFrac R k*w) ≤ σ := by
  have p : 0 < R := by linarith
  have h0 : 0 ≤ k := by linarith
  have he : R * lossFrac R k = R - k/1000 := by
    unfold lossFrac
    field_simp
  obtain ⟨ll,lu⟩ := fraction hk hr
  have v : 0 ≤ lossFrac R k := by linarith
  constructor
  · have a : 0 ≤ R*w*(lossFrac R k-1)^2 :=
      mul_nonneg (mul_pos p hw).le (sq_nonneg _)
    linarith only [a, ht, mul_le_mul_of_nonneg_left h h0,
      congrArg (fun q : ℝ => q*w) he]
  · exact (mul_le_of_le_one_left (mul_nonneg v hw.le) lu).trans
      ((mul_le_of_le_one_left hw.le lu).trans h)

lemma keep_threshold (hr : 1 ≤ R) (hs : 103/100 ≤ σ) (ht : t ≤ R)
    (hw : (998/1000*R-t/500)*σ ≤ R*w) : 995/1000*σ ≤ w ∧ 101/100 ≤ w := by
  have r0 : 0 < R := by linarith
  have s0 : 0 < σ := by linarith
  have p : 995/1000*σ ≤ w := by
    apply le_of_mul_le_mul_left _ r0
    linarith only [hw,mul_le_mul_of_nonneg_right ht s0.le,mul_pos r0 s0]
  exact ⟨p,by linarith⟩

lemma next_time (par : Frame J H R) (hc : c ≤ J) (ht : 0 ≤ c-H*(t+k)/2) :
    t+k ≤ R := by
  have hr := par.r
  have hh : 0 < H := by linarith [par.h]
  apply le_of_mul_le_mul_left _ hh
  linarith only [par.eq,par.j,hc,ht]

variable {D U Q Y M : Finset G} {A : ℝ → Finset G} {F : G → ℝ}

lemma Current.inU (h : Current D U Y M A F L H R σ c t w)
    (geo : Region D U Q R A) : Y ⊆ U :=
  h.yy.trans (geo.encl t h.t0 (by linarith [h.t0,h.tt]))

lemma advance (par : StageSize L J H R σ c) (geo : Region D U Q R A)
    (old : Current D U Y M A F L H R σ c t w)
    (h : Better F Y M Q L H R w) :
    ∃ k ≥ (1:ℝ), ∃ V N w', Current D U V N A F L H R σ c (t+k) w' := by
  obtain ⟨k,hk,kr,V,hs,N,ns,cv,cn,row⟩ := h
  have t0 := old.t0
  have tr := old.tt
  have t1 : 0 ≤ t+k := by linarith
  have t2 : t+k ≤ 2*R := by linarith
  have vs : V ⊆ A (t+k) := by
    intro y hy
    obtain ⟨⟨d,z⟩,hdz,eq⟩ := mem_image.mp (hs hy)
    obtain ⟨hd,hz⟩ := mem_product.mp hdz
    obtain ⟨⟨x,x'⟩,hx,eq'⟩ := mem_image.mp hd
    obtain ⟨p,q⟩ := mem_product.mp hx
    change z+d = y at eq
    change x-x' = d at eq'
    rw [←eq,←eq']
    exact geo.step t k t0 tr hk kr x p x' q z (old.yy hz)
  have price : Paid (size U) (size V) (c-H*(t+k)/2) := by
    convert old.yc.trans cv using 1
    ring
  have maxcost : 0 ≤ c-H*(t+k)/2 :=
    (price.right (size_mono (vs.trans (geo.encl (t+k) t1 t2)))).self_nonneg (size_pos.mpr geo.un)
  have mx : Paid (size D) (size N) (c+1000000*L*R*(t+k)) := by
    convert old.mc.trans cn using 1
    ring
  have a := (keep_threshold par.r par.sb tr old.wt).2
  have pp := lose_threshold old.wt old.top (by linarith) hk kr
  exact ⟨k,hk,V,N,_,t1,next_time par.toFrame par.head maxcost,vs,ns.trans old.mm,
    price,mx,pp.1,pp.2,row⟩

end ShiftRoth
