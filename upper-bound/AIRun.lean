import AIOne
import AICharge
import AIStop
noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}

def State (P Q : Finset G) (D s R J T r : ℝ) :=
  ∃ X ⊆ Q, Paid (size Q) (size X) (spent D J R r) ∧
    ∃ Y N C c, Pack P Y X N C c ∧ width D s r ≤ C ∧ C^2*s*r^2 ≤ 10^8*D^2 ∧ c ≤ allowed T r

def Room (P U Q : Finset G) (W : ℝ → Finset G) (t : ℝ) :=
  ∀ y ∈ P, ∀ x ∈ Q, ∀ a ∈ Q, y+(x-a) ∈ U ∧ y+(x-a) ∈ W (t+1)

theorem start (o : Opt A U W b L D g z s t h P)
    (p : Plane L D g z s R J T) (room : Room P U Q W t)
    (zero : (0:G) ∈ Q) (cost : Paid (size U) (size P) (3*D))
    (a : Choice h P b z 1 j) (jl : j ≤ L) (rate : j*R ≤ J*1) :
    State P Q D s R J T 1 := by
  have init : Pack P U Q (fun _ => P) (3*D) 0 := by
    refine ⟨⟨_,zero⟩,fun _ _ => Subset.rfl,?_,fun _ _ => Paid.refl _,cost⟩
    intro x hx y hy
    simpa using (room y hy x hx 0 zero).1
  obtain ⟨V,e,bh⟩ := a.witness
  have lv := p.wide a.jl jl rate
  obtain ⟨X,xq,u,Y,N,pk⟩ := one o lv e bh room Subset.rfl init p.broad_le
    (by linarith only [lv.reserve,p.tp])
  exact ⟨X,xq,u.relax (size_nonneg _) p.first,Y,N,_,_,pk,p.first_width,p.first_C,
    by unfold allowed; linarith only [lv.reserve,p.tp]⟩

theorem advance (o : Opt A U W b L D g z s t h P)
    (p : Plane L D g z s R J T) (room : Room P U Q W t)
    (pr : 1 ≤ r) (le : r ≤ R)
    (a : Choice h P b z r j) (jl : j ≤ L) (rate : j*R ≤ J*r)
    (st : State P Q D s R J T r) :
    ∃ X ⊆ Q, Paid (size Q) (size X) (spent D J R (r*10^16)) ∧
      ∃ Y N c, Pack P Y X N (width D s r) c ∧ c ≤ allowed T (r*10^16) ∧ c ≤ T/10^9 := by
  obtain ⟨X,xq,pay,Y,N,C,c,pk,ck,cap,hc⟩ := st
  obtain ⟨V,e,bh⟩ := a.witness
  have lv := p.thin pr le a.jl jl rate
  have ok := lv.enough hc
  obtain ⟨Z,zx,pz,Y',N',pk'⟩ := one o lv e bh room xq pk ck ok.2
  exact ⟨Z,zx.trans xq,(pay.trans pz).relax (size_nonneg _) (p.next pr cap),Y',N',_,pk',ok⟩

theorem run_levels (o : Opt A U W b L D g z s t h P)
    (p : Plane L D g z s R J T) (room : Room P U Q W t)
    {n : ℕ} (nr : R = idx (n+1)) (f : ℕ → ℝ)
    (a : ∀ i, Choice h P b z (idx i) (f i)) (jl : ∀ i, f i ≤ L)
    (rate : ∀ i ≤ n+1, f i*R ≤ J*idx i)
    (zero : (0:G) ∈ Q) (cost : Paid (size U) (size P) (3*D)) :
    ∃ X ⊆ Q, Paid (size Q) (size X) (10^121*D*J) ∧
      ∃ Y N, Pack P Y X N T (T/10^9) := by
  have loop (i : ℕ) (hi : i ≤ n+1) : State P Q D s R J T (idx i) := by
    induction i with
    | zero =>
      have b0 := a 0
      have g0 := rate 0 (by omega)
      rw [idx_zero] at b0 g0 ⊢
      exact start o p room zero cost b0 (jl 0) g0
    | succ i ih =>
      have k : i ≤ n+1 := by omega
      have up : idx i ≤ R := nr ▸ idx_mono k
      obtain ⟨Z,zq,pay,Y,N,c,v,w,_⟩ :=
        advance o p room (idx_one i) up (a i) (jl i) (rate i k) (ih k)
      rw [idx_step]
      exact ⟨Z,zq,pay,Y,N,_,c,v,(p.next_C (idx_one i)).1,(p.next_C (idx_one i)).2,w⟩
  have b0 := a (n+1)
  have g0 := rate (n+1) le_rfl
  have st := loop (n+1) le_rfl
  rw [←nr] at b0 g0 st
  obtain ⟨X,xq,pay,Y,N,c,pk,_,small⟩ :=
    advance o p room p.ro le_rfl b0 (jl _) g0 st
  rw [p.finish] at pk
  exact ⟨X,xq,pay.relax (size_nonneg _) (p.last le_rfl),Y,N,pk.ne,pk.inside,pk.cover,
    fun x hx => (pk.count x hx).relax (size_nonneg _) small,pk.bound⟩

#print axioms run_levels
end ShiftRoth.Pair.Optimize.Levels
