import AIStable
import AEWindows
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}

omit [Fintype G] in
lemma good_at {r : ℝ} (f : Fine S Y M r) (x : G) (hx : x ∈ Y) :
    99/100 ≤ goodAt S M x := by
  have u := f.both.1 x hx
  unfold bad at u
  rw [avg_compl f.fm] at u
  unfold goodAt hit
  linarith only [u]

lemma energy_fine {r w : ℝ} (bh : Bound h b g)
    (f : Fine (level (kernel h b) w) Y M r) (nw : 0 ≤ w) :
    w*(1-eps r) ≤ energy (kernel h b) Y M := by
  have i : avg Y (fun y => avg M (fun a => w*(1-bad (level (kernel h b) w) y a))) ≤
      energy (kernel h b) Y M := by
    apply avg_mono
    intro y _
    apply avg_mono
    intro a _
    unfold bad
    by_cases e : w ≤ kernel h b (y-a)
    · simp only [mem_level,e,not_true_eq_false,flag_zero (by simp : ¬False),sub_zero,mul_one]
    · rw [flag_one (show y-a ∉ level (kernel h b) w from fun z => e (mem_level.mp z)),sub_self,mul_zero]
      exact bh.kn _
  simp_rw [mul_avg,avg_sub,avg_const f.fm,avg_const f.ft] at i
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left f.dense 1) nw).trans i

lemma cost16 {x y a f : ℝ} (p : 0 ≤ x) (s : x*exp (-a)/16 ≤ y) (c : a+16 ≤ f) :
    Paid x y f := by
  have r := (Paid.exp_mul x a).trans
    (Paid.divide (b:=16) (mul_nonneg (exp_pos _).le p) (by norm_num))
  rw [mul_comm x] at s
  exact (r.relax (by positivity) c).right s

theorem get_rows (o : Opt A U W b L D g z s t h P)
    (p : Level L D g z s R J T K v B r j) (ev : Eligible h P b z r V)
    (bh : Bound (smooth h V) b j) (hy : Y.Nonempty) (sub : Y ⊆ P) (pay : Paid (size P) (size Y) (T/10^9)) :
    ∃ X ⊆ Y, ∃ M ⊆ Y, X.Nonempty ∧ M.Nonempty ∧
      Paid (size Y) (size X) (fee j v) ∧ Paid (size Y) (size M) (fee j v) ∧
      ∀ y ∈ X, 99/100 ≤ goodAt (level (kernel (smooth h V) b) (exp (z-v))) M y := by
  obtain ⟨n,tiny,cost⟩ := p.self_n
  have large := mean_lower hy hy bh.kn (exp_pos _).le
    (stable o p ev hy sub pay) n
  have lo : 1 ≤ exp (z-v/2) := one_le_exp_iff.mpr (by linarith only [p.vz,p.vp])
  obtain ⟨V,vy,M,my,l,r,f⟩ := sift_fine hy hy id bh lo
    (exp_pos _).le (by norm_num) tiny large
  rw [image_id,←exp_add,show -(v/2)+(z-v/2)=z-v by ring] at f
  exact ⟨V,vy,M,my,f.ft,f.fm,cost16 (size_nonneg _) l cost,cost16 (size_nonneg _) r cost,
    good_at f⟩

#print axioms get_rows
end ShiftRoth.Pair.Optimize.Levels

