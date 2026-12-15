import AEState
noncomputable section
namespace ShiftRoth
open Real Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G]
variable {L J H R σ c t w : ℝ}
variable {D U Q Y M : Finset G} {A : ℝ → Finset G} {F : G → ℝ}

lemma stage_source_bound (par : StageSize L J H R σ c)
    (cur : Current D U Y M A F L H R σ c t w) :
    Paid (size U) (size Y) c :=
  cur.yc.relax (size_nonneg _) (by
    have hp : 0 ≤ H := by linarith [par.h,par.r]
    linarith [mul_nonneg hp cur.t0])

lemma stage_target_bound (par : StageSize L J H R σ c)
    (cur : Current D U Y M A F L H R σ c t w) :
    Paid (size D) (size M) (c+1000000*L*R^2) :=
  cur.mc.relax (size_nonneg _) (by
    have hp : 0 ≤ L*R := mul_nonneg (by linarith [par.r,par.sp]) (by linarith [par.r])
    linarith only [mul_le_mul_of_nonneg_left cur.tt hp])

def cut (Y M : Finset G) (F : G → ℝ) (w : ℝ) :=
  ((Y ×ˢ M).image (fun p => p.1 - p.2)).filter (fun d => w ≤ F d)

lemma cut_rows (h : rows F w Y M) {y : G} (hy : y ∈ Y) :
    (9999:ℝ)/10000 ≤ goodAt (cut Y M F w) M y := by
  refine (h y hy).trans (avg_mono ?_)
  intro z hz
  apply flag_mono
  intro a
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(y,z),mem_product.mpr ⟨hy,hz⟩,rfl⟩,a⟩

lemma cut_guard {V : Finset G} (geo : Region D U Q R A)
    (cur : Current D U Y M A F L H R σ c t w)
    (hv : ∀ y ∈ U, ∀ z ∈ U, ∀ x ∈ D, x+(y-z) ∈ V)
    (y : G) (hy : y ∈ Y) (z : G) (hz : y-z ∈ cut Y M F w) : z ∈ V := by
  obtain ⟨⟨v,x⟩,vh,eq⟩ := mem_image.mp (mem_filter.mp hz).1
  obtain ⟨p,q⟩ := mem_product.mp vh
  have a := hv y (cur.inU geo hy) v (cur.inU geo p) x (cur.mm q)
  change v-x = y-z at eq
  rw [show x+(y-v)=z from by
    calc
      _ = y-(v-x) := by abel
      _ = z := by rw [eq,sub_sub_cancel]] at a
  exact a

lemma stage_done (par : StageSize L J H R σ c)
    (geo : Region D U Q R A)
    (cur : Current D U Y M A F L H R σ c t w)
    (h : Last (cut Y M F w) M Q Y J H R) :
    Ended F D U Q L J H R σ c := by
  obtain ⟨V,sv,Z,sz,vn,zn,p,vc,zc⟩ := h
  have pm := stage_target_bound par cur
  have mn := size_pos.mp (pm.pos (size_pos.mpr geo.dn))
  have a := (keep_threshold par.r par.sb cur.tt cur.wt).1
  refine ⟨V,sv.trans (cur.inU geo),M,cur.mm,Z,sz,cut Y M F w,vn,mn,zn,?_,pm,zc,
    fun d hd => a.trans (mem_filter.mp hd).2,
    fun y hy => cut_rows cur.row (sv hy),p⟩
  exact ((stage_source_bound par cur).trans vc).relax (size_nonneg _)
    (by
      have p : 1 ≤ L := by linarith [par.sp,par.r]
      linarith only [mul_le_mul_of_nonneg_right p (sq_nonneg R),sq_nonneg R])

variable [Fintype G] {E : Finset G} {b : ℝ}

theorem stage_step (par : StageSize L J H R σ c)
    (geo : Region D U Q R A)
    (he : E.Nonempty) (hb : 0 < b) (hβ : exp (-L) ≤ size E / b)
    (cur : Current D U Y M A (corr E b) L H R σ c t w) :
    Ended (corr E b) D U Q L J H R σ c ∨
    (∃ k ≥ (1:ℝ), ∃ V N w', Current D U V N A (corr E b) L H R σ c (t+k) w') := by
  have py := stage_source_bound par cur
  have pm := stage_target_bound par cur
  have mn := size_pos.mp (pm.pos (size_pos.mpr geo.dn))
  have yn := size_pos.mp (py.pos (size_pos.mpr geo.un))
  obtain ⟨D',bd,v⟩ := geo.support
  obtain ⟨W,bw,z⟩ := geo.source
  have input : Inputs (cut Y M (corr E b) w) M Q Y D' J := by
    refine ⟨mn,geo.qs,fun y hy => le_trans (by norm_num) (cut_rows cur.row hy),
      cut_guard geo cur v,?_⟩
    exact ((Paid.by_factor (size_nonneg _) bd (show (2:ℝ) ≤ 1+1 by norm_num)).trans
      pm).relax (size_nonneg _) (by linarith [par.j,par.cap])
  have wh : ∀ x ∈ Q, ∀ y ∈ Y, y+x ∈ W :=
    fun x hx y hy => z x hx y (cur.inU geo hy)
  have wc : Paid (size W) (size Y) (H*R) :=
    ((Paid.by_factor (size_nonneg _) bw (show (2:ℝ) ≤ 1+1 by norm_num)).trans
      py).relax (size_nonneg _) (by linarith [par.eq,par.j,par.head])
  have high := keep_threshold par.r par.sb cur.tt cur.wt
  rcases single_round par.toFrame input he yn geo.qn wh wc par.sp par.hp hb hβ high.2
    (fun a ha => (mem_filter.mp ha).2) with last|more
  · exact .inl (stage_done par geo cur last)
  · exact .inr (advance par geo cur more)

theorem stage_loop (par : StageSize L J H R σ c)
    (geo : Region D U Q R A)
    (he : E.Nonempty) (hb : 0 < b) (hβ : exp (-L) ≤ size E / b)
    (n : ℕ) : ∀ {t w Y M}, R < t + (n:ℝ) →
      Current D U Y M A (corr E b) L H R σ c t w →
      Ended (corr E b) D U Q L J H R σ c := by
  induction n with
  | zero =>
    intro t w Y M h cur
    norm_num at h
    linarith [cur.tt]
  | succ n ih =>
    intro t w Y M h cur
    rcases stage_step par geo he hb hβ cur with a|⟨k,hk,V,N,w',next⟩
    · exact a
    · apply ih _ next
      push_cast at h
      linarith

theorem stage (par : StageSize L J H R σ c)
    (geo : Region D U Q R A)
    (he : E.Nonempty) (hb : 0 < b) (hβ : exp (-L) ≤ size E / b)
    (hy : Y ⊆ A 0) (hm : M ⊆ D)
    (cy : Paid (size U) (size Y) c) (cm : Paid (size D) (size M) c)
    (h : rows (corr E b) (998/1000*σ) Y M) :
    Ended (corr E b) D U Q L J H R σ c := by
  apply stage_loop par geo he hb hβ (⌈R⌉₊+1) (t:=0) (Y:=Y) (M:=M) (w:=998/1000*σ)
  · push_cast
    linarith [Nat.le_ceil R]
  · exact ⟨le_rfl,by linarith [par.r],hy,hm,by simpa using cy,by simpa using cm,
      le_of_eq (by ring),by linarith [par.sb],h⟩

#print axioms stage
end ShiftRoth
