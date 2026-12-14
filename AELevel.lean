import AEPeriod
noncomputable section
namespace ShiftRoth
open Finset Real
open scoped Classical
variable {G : Type*} [AddCommGroup G]

structure Frame (J H R : ℝ) : Prop where
  j : 100 ≤ J
  r : 1 ≤ R
  r2 : R^2 ≤ J
  h : 20*R ≤ H
  eq : H*R = 20*J

structure Inputs (S M Q Y D : Finset G) (J : ℝ) : Prop where
  m : M.Nonempty
  q : Sym Q
  rows : ∀ y ∈ Y, (99:ℝ)/100 ≤ goodAt S M y
  supp : ∀ y ∈ Y, ∀ z, y-z ∈ S → z ∈ D
  cost : Paid (size D) (size M) (2*J)

structure Level (S M Q Y T X : Finset G) (J H R k : ℝ) : Prop where
  one : 1 ≤ k
  up : k ≤ R
  tn : T.Nonempty
  sub : T ⊆ Y
  tcost : Paid (size Y) (size T) (40*(R^2-k^2))
  xcost : Paid (size Q) (size X) (100*J*H/k)
  weak : Weak S M Q X T k

def Last (S M Q Y : Finset G) (J H R : ℝ) : Prop :=
  ∃ U ⊆ Y, ∃ Z ⊆ Q, U.Nonempty ∧ Z.Nonempty ∧ Period S M Z U ∧
    Paid (size Y) (size U) (40*R^2) ∧ Paid (size Q) (size Z) (10^20*J*H)

lemma full_cost {J H k : ℝ} (hj : 100 ≤ J) (hk : 1 ≤ k) (hh : 20*k ≤ H)
    (h2 : k ≤ 2) {m : ℕ} (hm : (m:ℝ) ≤ 2*10^15*J) :
    100*J*H/k + (20*k^2 + (4 + m*(2*(H*k)+2*(H*k)))) ≤ 10^20*J*H := by
  have h0 : 0 < H := by linarith
  have h1 : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hj0 : 0 ≤ J := by linarith
  have a := div_le_self (show 0 ≤ 100*J*H by positivity) hk
  have b := mul_le_mul_of_nonneg_right hm h0.le
  have c := mul_le_mul_of_nonneg_right h2 (mul_nonneg h1 h0.le)
  have e : k^2 ≤ 4 := by nlinarith
  linarith only [a,b,c,e,hk,hh,mul_le_mul_of_nonneg_right hj h0.le]

variable {J H R k : ℝ} {S M Q Y D T X : Finset G}

theorem concentrated_level (par : Frame J H R) (h : Inputs S M Q Y D J)
    (l : Level S M Q Y T X J H R k)
    (cc : concentrated X T (exp (-(10*k^2))) (exp (H*k))) :
    Last S M Q Y J H R ∨
      (2 < k ∧ ∃ U V, Level S M Q Y U V J H R (k/2)) := by
  obtain ⟨W,hw,A,ax,a0,al⟩ := cc
  have kk := l.one
  have k0 : 0 < k := by linarith
  have kh : 20*k ≤ H := by linarith [par.h,l.up]
  have kp : 0 < H := by linarith
  have k2 : k^2 ≤ J := (pow_le_pow_left₀ k0.le l.up 2).trans par.r2
  have xp := size_pos.mpr l.weak.1
  have tp := size_pos.mpr l.tn
  have ap : A.Nonempty := size_pos.mp (lt_of_lt_of_le (by positivity) a0)
  let q := size T * (exp (-(10*k^2))/8)
  have hq : 0 < q := by dsimp [q]; positivity
  have p : Paid (size T) q (20*k^2) := div8_cost tp kk
  have qcost : Paid (size T) q (2*(H*k)) :=
    p.relax hq.le (by nlinarith [mul_le_mul_of_nonneg_right kh k0.le])
  have wcost : Paid (size W) q (2*(H*k)) := by
    have w : Paid (size W) (size T) (H*k) := by
      unfold Paid
      rw [mul_comm]
      exact hw
    exact (w.trans p).relax hq.le (by nlinarith [mul_le_mul_of_nonneg_right kh k0.le])
  have ac := (div8_cost xp kk).right a0
  have tr : ∃ b, ∀ x ∈ A, b-x ∈ Q := by
    obtain ⟨b,hb⟩ := l.weak.2.2.1
    exact ⟨b,fun x hx => hb x (ax hx)⟩
  have sub : ∀ x ∈ A, land T W x ⊆ T := fun _ _ => filter_subset _ _
  have into : ∀ x ∈ A, ∀ y ∈ land T W x, y+x ∈ W := fun _ _ _ hy => (mem_filter.mp hy).2
  have wn : W.Nonempty := by
    obtain ⟨x,hx⟩ := ap
    obtain ⟨y,hy⟩ := size_pos.mp (lt_of_lt_of_le hq (al x hx))
    exact ⟨_,into x hx y hy⟩
  have d : ∀ x ∈ A, ∀ y ∈ land T W x, ∀ z, y-z ∈ S → z ∈ D :=
    fun x hx y hy => h.supp y (l.sub (sub x hx hy))
  by_cases h2 : 2 < k
  · right
    have gr : ∀ x ∈ A, ∀ y ∈ land T W x, (99:ℝ)/100 ≤ goodAt S M y :=
      fun x hx y hy => h.rows y (l.sub (sub x hx hy))
    obtain ⟨a,ha,V,w,m,hm,pc⟩ := weak_next (land T W) ap h.q tr wn h.m
      (show 1 ≤ k/2 by linarith) par.j (by nlinarith)
      hq wcost al into gr d h.cost
    refine ⟨h2,land T W a,V,?_,?_,?_,(sub a ha).trans l.sub,?_,?_,w⟩
    · linarith
    · linarith [l.up]
    · exact size_pos.mp (lt_of_lt_of_le hq (al a ha))
    · exact (l.tcost.trans (p.right (al a ha))).relax (size_nonneg _) (by nlinarith)
    · exact (l.xcost.trans (ac.trans pc)).relax (size_nonneg _) (half_cost par.j h2 k2 kh hm)
  · left
    obtain ⟨a,ha,Z,hZ,hne,peri,m,hm,pc⟩ := finish_sample (land T W) ap tr wn h.m l.tn
      par.j hq qcost wcost al into sub d h.cost
    exact ⟨land T W a,(sub a ha).trans l.sub,Z,hZ,size_pos.mp (lt_of_lt_of_le hq (al a ha)),
      hne,peri,(l.tcost.trans (p.right (al a ha))).relax (size_nonneg _) (by nlinarith),
      (l.xcost.trans (ac.trans pc)).relax (size_nonneg _)
        (full_cost par.j kk kh (le_of_not_gt h2) hm)⟩

lemma start_cost (par : Frame J H R) {m : ℕ} (hm : (m:ℝ)*R^2 ≤ 2*J) :
    2+m*(H*R) ≤ 100*J*H/R := by
  have jr := par.j
  have hr := par.r
  have ht := par.h
  have p : 0 < H := by linarith
  apply (le_div_iff₀ (show 0 < R by linarith)).2
  linarith only [mul_le_mul_of_nonneg_right hm p.le, ht, hr,
    mul_le_mul_of_nonneg_right jr p.le]

theorem first_level (par : Frame J H R) (h : Inputs S M Q Y D J)
    (hY : Y.Nonempty) (hQ : Q.Nonempty)
    {W : Finset G} (wh : ∀ x ∈ Q, ∀ y ∈ Y, y+x ∈ W)
    (wc : Paid (size W) (size Y) (H*R)) :
    ∃ X, Level S M Q Y Y X J H R R := by
  have wn : W.Nonempty := by
    obtain ⟨x,hx⟩ := hQ
    obtain ⟨y,hy⟩ := hY
    exact ⟨_,wh x hx y hy⟩
  have tr : ∃ a, ∀ x ∈ Q, a-x ∈ Q :=
    ⟨0,fun x hx => by simpa only [zero_sub] using h.q x hx⟩
  obtain ⟨_,_,V,w,_,hm,pc⟩ := weak_next (fun _ => Y) hQ h.q tr wn h.m
    par.r par.j par.r2 (size_pos.mpr hY) wc (fun _ _ => le_rfl)
    wh (fun _ _ => h.rows) (fun _ _ => h.supp) h.cost
  refine ⟨V,par.r,le_rfl,hY,Subset.rfl,?_,pc.relax (size_nonneg _) (start_cost par hm),w⟩
  simpa only [sub_self,mul_zero] using Paid.refl (size Y)

def OpenLevel (S M Q Y : Finset G) (J H R : ℝ) :=
  ∃ k T X, Level S M Q Y T X J H R k ∧
    ¬concentrated X T (exp (-(10*k^2))) (exp (H*k))

lemma level_loop (par : Frame J H R) (h : Inputs S M Q Y D J)
    (n : ℕ) : ∀ {k T X}, k ≤ (n:ℝ) → Level S M Q Y T X J H R k →
      Last S M Q Y J H R ∨ OpenLevel S M Q Y J H R := by
  induction n with
  | zero =>
    intro k T X hk l
    have h1 := l.one
    norm_num at hk
    linarith
  | succ n ih =>
    intro k T X hk l
    by_cases c : concentrated X T (exp (-(10*k^2))) (exp (H*k))
    · rcases concentrated_level par h l c with endnow|⟨k2,t,x,l'⟩
      · exact .inl endnow
      · apply ih _ l'
        push_cast at hk
        linarith
    · exact .inr ⟨k,T,X,l,c⟩

theorem levels (par : Frame J H R) (h : Inputs S M Q Y D J)
    (hY : Y.Nonempty) (hQ : Q.Nonempty)
    {W : Finset G} (wh : ∀ x ∈ Q, ∀ y ∈ Y, y+x ∈ W)
    (wc : Paid (size W) (size Y) (H*R)) :
    Last S M Q Y J H R ∨ OpenLevel S M Q Y J H R := by
  obtain ⟨X,l⟩ := first_level par h hY hQ wh wc
  exact level_loop par h _ (Nat.le_ceil R) l

#print axioms levels
end ShiftRoth
