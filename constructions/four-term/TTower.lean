import TFree
noncomputable section
namespace DropFour
variable {X : Type} {η : ℝ}

-- A pack on d coordinates X stores the main and free level sets in dimension
-- d+1, and the previous free set in dimension d.
structure Pack (X : Type) where
  space : Scope X
  main : Family X
  previous : X → Prop
  aux : Body X

def Strong (T : Pack X) : Prop :=
  Valid T.space T.main ∧
    ∃ C, Bounded T.space T.main T.previous C ∧ Good T.space.more T.aux C

def step (η : ℝ) (T : Pack X) : Pack (ℝ × X) where
  space := T.space.more
  main := Main η T.main T.previous
  previous := T.aux
  aux := Aux η T.main T.previous

lemma grow (he : 0 < η) (hu : η ≤ 1) {T : Pack X} (h : Strong T) :
    Strong (step η T) := by
  obtain ⟨v,C,g,hf⟩ := h
  obtain ⟨M,hm⟩ := ramp_exists he
  let D := AuxCost T.space η M C
  have h1 : BothCost T.space η C ≤ D := aux_ge T.space he g.nonneg M
  refine ⟨main_valid η _ v,max C D,⟨le_trans g.nonneg (le_max_left _ _),?_,?_⟩,?_⟩
  · intro s hs
    exact (main_score he hu hs v g).mono (fun _ hx => hx) (h1.trans (le_max_right _ _))
  · exact hf.mono (fun _ hx => hx) (le_max_left _ _)
  · exact (aux_score he hu hm v g).mono (fun _ hx => hx) (le_max_right _ _)

def Start (η : ℝ) (x : ℝ × Unit) : Prop := 0 ≤ x.1 ∧ x.1 < 120000 ∧ Trim η x.1
def initial (η : ℝ) : Pack Unit where
  space := empty
  main := fun _ => Start η
  previous := fun _ => True
  aux := Start η

lemma zero (S : Unit → Prop) : Good empty S 0 := by
  refine ⟨fun _ => 0,fun _ _ => by simp,?_⟩
  intro w x y z _ _ _ _ _ _
  simp [empty]

lemma start_valid (η : ℝ) : Valid empty (initial η).main := by
  constructor
  · intro s _ x hx
    change Start η x at hx
    exact ⟨hx.1, by linarith [hx.2.1]⟩
  · intro _ _ _ _ _ _ _ x y z hx hy hz _
    change Start η x at hx
    change Start η y at hy
    change Start η z at hz
    linarith [hx.2.1,hz.2.1,hy.1]

lemma begin_good (he : 0 < η) (hu : η ≤ 1) : Strong (initial η) := by
  have a : Good empty.more (Start η) (StackCost empty η 0) := by
    refine plain_stack empty _ le_rfl he hu ?_ ?_ (fun i => zero _)
    · intro x hx
      exact ⟨⟨hx.1, by linarith [hx.2.1]⟩,hx.2.2⟩
    · intro x y z hx hy hz _
      linarith [hx.2.1,hz.2.1,hy.1]
  have h := stack_nonneg empty he (le_refl 0)
  exact ⟨start_valid η,_,⟨h, fun _ _ => a,(zero _).mono (fun _ hx => hx) h⟩,a⟩

def Vec : ℕ → Type
  | 0 => Unit
  | d+1 => ℝ × Vec d
def tower (η : ℝ) : (d : ℕ) → Pack (Vec d)
  | 0 => initial η
  | d+1 => step η (tower η d)

theorem all_depths (he : 0 < η) (hu : η ≤ 1) (d : ℕ) : Strong (tower η d) := by
  induction d with
  | zero => exact begin_good he hu
  | succ _ ih => exact grow he hu ih

-- The geometric conclusion for the auxiliary set in dimension d+1.
theorem potential (he : 0 < η) (hu : η ≤ 1) (d : ℕ) :
    ∃ (C : ℝ) (f : ℝ × Vec d → ℝ),
    (∀ x, (tower η d).aux x → |f x| ≤ C) ∧
    ∀ w x y z, (tower η d).aux w → (tower η d).aux x → (tower η d).aux y → (tower η d).aux z →
      (tower η d).space.more.ap w x y → (tower η d).space.more.ap x y z →
      (tower η d).space.more.cost x y ≤ f w+f z-f x-f y := by
  obtain ⟨_,C,_,h⟩ := all_depths he hu d
  exact ⟨C,h⟩

#check all_depths
#check potential
#print axioms all_depths
#print axioms potential
end DropFour
