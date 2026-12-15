import AEInit
import AEBudget
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical
variable {G : Type*} [AddCommGroup G]

structure Band (D U Q : Finset G) (L : ℝ) : Prop where
  dn : D.Nonempty
  un : U.Nonempty
  localize : ∃ B W : Finset G, B.Nonempty ∧
    size W ≤ 2*size D ∧ size U ≤ 2*size B ∧
    (∀ y ∈ D, ∀ d ∈ B, y-d ∈ W) ∧
    ∀ R : ℝ, 1 ≤ R → R ≤ L → ∀ x : G, ∃ A : ℝ → Finset G,
      Region D (translate U x) Q R A ∧ translate B x ⊆ A 0

lemma avg_move (Y : Finset G) (a : G) (f : G → ℝ) :
    avg (translate Y a) f = avg Y (fun y => f (a+y)) := by
  unfold avg
  rw [size_translate]
  unfold translate
  rw [sum_image (add_right_injective a).injOn]

lemma energy_move (F : G → ℝ) (Y : Finset G) (a : G) :
    energy F (translate Y a) (translate Y a) = energy F Y Y := by
  unfold energy
  rw [avg_move]
  apply avg_congr
  intro x _
  rw [avg_move]
  apply avg_congr
  intro y _
  rw [show a+x-(a+y)=x-y by abel]

lemma move_back {Y U : Finset G} {x : G} (h : Y ⊆ translate U x) :
    translate Y (-x) ⊆ U := by
  intro y hy
  have v := translate_mem.mp (h (translate_mem.mp hy))
  simpa using v

structure Seed (F : G → ℝ) (D : ℕ → Finset G) (L s : ℝ) (i : ℕ) (P : Finset G) : Prop where
  sub : P ⊆ D i
  pne : P.Nonempty
  slow : 1 ≤ s
  ix : (i:ℝ)+1 ≤ s
  cost : Paid (size (D i)) (size P) (budget L s)
  high : High s (energy F P P)

def Ready (F : G → ℝ) (Q : ℕ → Finset G) (L a : ℝ) :=
  ∃ s : ℝ, 1 ≤ s ∧ s ≤ 3*L ∧ ∃ i : ℕ, (i:ℝ)+1 ≤ s ∧
    ∃ σ : ℝ, High s σ ∧ ∃ Y M S Z : Finset G,
    Y.Nonempty ∧ M.Nonempty ∧ Z.Nonempty ∧ Z ⊆ Q i ∧
    Paid (size (Q i)) (size Z) (10^63*a^7*s) ∧
    (∀ d ∈ S, 995/1000*σ ≤ F d) ∧
    (∀ y ∈ Y, (9999:ℝ)/10000 ≤ goodAt S M y) ∧
    Period S M Z Y ∧ energy F Y Y ≤ 2*σ ∧ energy F M M ≤ 2*σ

variable [Fintype G]
variable {D Q : ℕ → Finset G} {E P : Finset G} {b s L a : ℝ} {i : ℕ}
lemma seed_bound (sc : Scale L a) (he : E.Nonempty) (hb : 0 < b)
    (hβ : exp (-L) ≤ size E/b)
    (seed : Seed (corr E b) D L s i P) : s ≤ 3*L := by
  have upper : b / size E ≤ exp L := by
    rw [exp_neg] at hβ
    have h := (inv_le_iff_one_le_mul₀ (exp_pos L)).mp hβ
    rw [mul_comm (size E / b),←mul_div_assoc] at h
    rw [div_le_iff₀ (size_pos.mpr he)]
    linarith [(le_div_iff₀ hb).mp h]
  apply seed.high.cap (by linarith [sc.large])
  exact avg_upper seed.pne fun x _ => avg_upper seed.pne fun y _ =>
    (corr_le he hb.le (x-y)).trans upper

theorem do_stage (sc : Scale L a) (he : E.Nonempty) (hb : 0 < b)
    (hβ : exp (-L) ≤ size E/b) (bands : ∀ i, Band (D i) (D (i+1)) (Q i) L)
    (seed : Seed (corr E b) D L s i P) :
    Ready (corr E b) Q L a ∨ ∃ j P', Seed (corr E b) D L (s+1) j P' := by
  let σ := energy (corr E b) P P
  have hs := seed.slow
  have su := seed_bound sc he hb hβ seed
  have par := make_stage sc hs su seed.high
  have geo := bands i
  obtain ⟨B,W,bn,bw,ub,guard,reg⟩ := geo.localize
  obtain ⟨x,Y,ys,M,ms,cy,cm,row⟩ := init_rows seed.pne he geo.dn bn geo.un
    hb (by linarith [sc.large]) hβ (seed.high.min hs) le_rfl
    seed.sub guard seed.cost bw ub
  obtain ⟨A,v,g⟩ := reg _ par.r par.sp x
  rw [←size_translate (D (i+1)) x] at cy
  obtain ⟨Y',yu,M',md,Z,zq,S,yn,mn,zn,py,pm,pz,good,rows',per⟩ :=
    stage par v he hb hβ (ys.trans g) ms cy cm row
  by_cases ym : 2*σ ≤ energy (corr E b) Y' Y'
  · right
    rw [size_translate] at py
    have bd := py.relax (size_nonneg _) (budget_up sc hs)
    refine ⟨i+1,translate Y' (-x),move_back yu,?_,by linarith,?_,?_,?_⟩
    · exact size_pos.mp (by rw [size_translate]; exact size_pos.mpr yn)
    · push_cast
      linarith [seed.ix]
    · rwa [size_translate]
    · rw [energy_move]
      exact seed.high.next ym
  by_cases mm : 2*σ ≤ energy (corr E b) M' M'
  · exact .inr ⟨i,M',md,mn,by linarith,by linarith [seed.ix],
      pm.relax (size_nonneg _) (budget_up sc hs),seed.high.next mm⟩
  exact .inl ⟨s,hs,su,i,seed.ix,σ,seed.high,Y',M',S,Z,yn,mn,zn,zq,
    pz.relax (size_nonneg _) (terminal_cost sc hs),good,rows',per,
    le_of_not_ge ym,le_of_not_ge mm⟩

theorem restart_loop (sc : Scale L a) (he : E.Nonempty) (hb : 0 < b)
    (hβ : exp (-L) ≤ size E/b) (bands : ∀ i, Band (D i) (D (i+1)) (Q i) L)
    (n : ℕ) : ∀ {s i P}, 3*L < s + (n:ℝ) → Seed (corr E b) D L s i P →
      Ready (corr E b) Q L a := by
  induction n with
  | zero =>
    intro s i P h seed
    norm_num at h
    exact False.elim ((not_lt_of_ge (seed_bound sc he hb hβ seed)) h)
  | succ n ih =>
    intro s i P h seed
    rcases do_stage sc he hb hβ bands seed with ready|⟨j,P',seed'⟩
    · exact ready
    · apply ih _ seed'
      push_cast at h
      linarith

theorem full_sample (sc : Scale L a) (he : E.Nonempty) (hb : 0 < b)
    (hβ : exp (-L) ≤ size E/b) (bands : ∀ i, Band (D i) (D (i+1)) (Q i) L)
    (hp : P.Nonempty) (sub : P ⊆ D 0)
    (cost : Paid (size (D 0)) (size P) (10^14*L^2))
    (h : 103/100 ≤ energy (corr E b) P P) :
    Ready (corr E b) Q L a := by
  have v : Seed (corr E b) D L 1 0 P := by
    refine ⟨sub,hp,le_rfl,by norm_num,cost.relax (size_nonneg _) ?_,High.start h⟩
    unfold budget
    norm_num
    linarith [sc.large]
  exact restart_loop sc he hb hβ bands ⌈3*L⌉₊ (by linarith [Nat.le_ceil (3*L)]) v

#print axioms full_sample
end ShiftRoth
