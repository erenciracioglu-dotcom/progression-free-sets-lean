import AHBest
import AHTake
import AHResult
noncomputable section
namespace ShiftRoth.Pair.Optimize
open Finset Real
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L q D z s t T K v B C c : ℝ} {W : ℝ → Finset G} {U Q X S M : Finset G}


def Found (A Q : Finset G) (b L q : ℝ) :=
  ∃ g e, 1 ≤ g ∧ g ≤ L ∧ 0 < e ∧ 1 ≤ 10^15*q*e ∧
    ∃ Z ⊆ Q, Z.Nonempty ∧ Paid (size Q) (size Z) (maxCost L q g) ∧
      ∀ V : Finset G, V.Nonempty → Accurate Z V e →
        ∃ x, 1001/1000*exp (max 1 (g/2)/100) ≤ b*smooth (mass A) V x

theorem achieve (pl : Plan L q D)
    (geo : Path U Q W (L^3))
    (ha : A.Nonempty) (hb : 0 < b) (hβ : exp (-L) ≤ size A/b)
    (pn : P.Nonempty) (sub : P ⊆ W 0)
    (price : Paid (size U) (size P) (D/1000))
    (high : 103/100 ≤ energy (corr A b) P P) : Found A Q b L q := by
  have ly := pl.large
  have lp := pl.lp
  have room0 : 0 ≤ 10*(L^3)^2 := by positivity
  have cap : Bound (mass A) b L := by
    refine ⟨hb,mass_nn A,mass_one ha,fun x => ?_⟩
    have i := (le_div_iff₀ hb).mp hβ
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at i
    exact (mul_le_mul_of_nonneg_left (mass_le A x) hb.le).trans (by
      rw [←mul_div_assoc,mul_one]; exact (div_le_iff₀ (size_pos.mpr ha)).mpr i)
  have ht : 103/100 ≤ self (mass A) b P := high
  have seed : Fits A U W b L L 0 (mass A) P :=
    ⟨Blend.start ha,cap,by linarith,le_rfl,le_rfl,sub.trans (geo.encl _ room0),sub,pn,
      by linarith only [ht]⟩
  obtain ⟨g,t,h,Y,u⟩ := best_exists pl seed
  obtain ⟨low,C,lo,h1,h2,th,pay⟩ := start_best pl u seed price ht
  let z := log (self h b Y)
  have zp : 0 < 1+z := by unfold z; linarith only [low]
  let s := 1 / (1/(1+z)+q/L)
  have e : 0 < 1/(1+z)+q/L := add_pos (one_div_pos.mpr zp) (div_pos pl.qp lp)
  have p : Point L q D g z s := ⟨pl,u.gl,u.gu,low,u.toFits.level.2,
    one_div_pos.mpr e,one_div_mul_cancel e.ne'⟩
  have o : Opt A U W b L q D g z s t h Y :=
    ⟨u,p,(exp_log (by linarith only [u.high] : 0 < self h b Y)).symm⟩
  obtain ⟨T,st⟩ := plane p
  have tmax : t+1 ≤ 10*(L^3)^2 := by
    have x := h1
    rw [pl.budget] at x
    have up := mul_le_mul_of_nonneg_left pl.qL (sq_nonneg L)
    have r : 10^160 ≤ L^3 := ly.trans (le_self_pow₀ (by linarith only [ly]) (by decide))
    linarith only [th,x,up,mul_le_mul_of_nonneg_right r (pow_pos lp 3).le,r]
  have room : ∀ y ∈ Y, ∀ x ∈ Q, ∀ a ∈ Q, y+(x-a) ∈ U ∧ y+(x-a) ∈ W (t+1) := by
    intro y hy x hx a ha'
    have j := geo.step _ 1 le_rfl x hx a ha' y (u.inW hy)
    exact ⟨geo.encl _ tmax j,j⟩
  obtain ⟨a,Z,subq,zn,cost,hit⟩ := sample o st room geo.q0 lo h1 h2 pay
  have sig := signal h hb.le zn o.val hit
  exact ⟨g,_,u.gl,u.gu,st.ep,st.minErr,Z,subq,zn,cost,
    fun _ vn acc => earn o st vn (retain zn hb.le st.ep.le acc o.val sig)⟩

#print axioms achieve
end ShiftRoth.Pair.Optimize

