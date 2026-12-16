import OMAStatements.S_mo_289903
import Mathlib.Tactic

-- Problem: mo-289903: Reedy cofibrancy of the bar construction for algebras
-- Upstream: formal-conjectures statements/mo-289903.lean:0 (declaration OMA.S_mo_289903.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: with cofibrations = isomorphisms and fibrations = weak equivalences = all maps, every model
-- axiom is immediate (lifts of isos, factor f = 𝟙 ≫ f); transfer along the equivalence of
-- Algebra O with Prop. At degree 0 the latching category is empty (a proper surjection into [0]
-- would need a source of length < 0), so the latching object is initial, below the algebra False,
-- and a latching map to True that is an isomorphism would give True → False.

open CategoryTheory Limits HomotopicalAlgebra Opposite OMA.S_mo_289903

/-- A model structure in which cofibrations are the isomorphisms and every map is a
fibration and a weak equivalence. -/
@[reducible] def isoModel (C : Type*) [Category C] [HasFiniteLimits C] [HasFiniteColimits C]
    (c : CategoryWithCofibrations C) (f : CategoryWithFibrations C)
    (w : CategoryWithWeakEquivalences C)
    (hc : c.cofibrations = MorphismProperty.isomorphisms C) (hf : f.fibrations = ⊤)
    (hw : w.weakEquivalences = ⊤) : ModelCategory C where
  categoryWithFibrations := f
  categoryWithCofibrations := c
  categoryWithWeakEquivalences := w
  cm2 := by
    change w.weakEquivalences.HasTwoOutOfThreeProperty
    rw [hw]; infer_instance
  cm3a := by
    change w.weakEquivalences.IsStableUnderRetracts
    rw [hw]; exact ⟨fun _ _ => trivial⟩
  cm3b := by
    change f.fibrations.IsStableUnderRetracts
    rw [hf]; exact ⟨fun _ _ => trivial⟩
  cm3c := by
    change c.cofibrations.IsStableUnderRetracts
    rw [hc]; infer_instance
  cm4a := by
    intro A B X Y i p hi _ _
    have h1 : c.cofibrations i := hi.mem
    rw [hc] at h1
    have : IsIso i := h1
    infer_instance
  cm4b := by
    intro A B X Y i p hi _ _
    have h1 : c.cofibrations i := hi.mem
    rw [hc] at h1
    have : IsIso i := h1
    infer_instance
  cm5a := ⟨fun {X Y} g => ⟨{
    Z := X
    i := 𝟙 X
    p := g
    fac := by simp
    hi := ⟨by change c.cofibrations (𝟙 X); rw [hc]; exact MorphismProperty.isomorphisms.infer_property _,
      by change w.weakEquivalences (𝟙 X); rw [hw]; trivial⟩
    hp := by change f.fibrations g; rw [hf]; trivial }⟩⟩
  cm5b := ⟨fun {X Y} g => ⟨{
    Z := X
    i := 𝟙 X
    p := g
    fac := by simp
    hi := by change c.cofibrations (𝟙 X); rw [hc]; exact MorphismProperty.isomorphisms.infer_property _
    hp := ⟨by change f.fibrations g; rw [hf]; trivial,
      by change w.weakEquivalences g; rw [hw]; trivial⟩ }⟩⟩

/-- The identity operad with one color. -/
def idOperad : ThinOperad where
  operations n := n = 1
  unit := rfl
  substitute n k hn hk := by
    subst hn
    simp [hk 0]

lemma idOperad_isIdentity : IsIdentityOperad idOperad := fun _ => Iff.rfl

theorem main_aux : ∃ (model : ModelCategory Prop) (O : ThinOperad) (h : IsIdentityOperad O)
      (algModel : ModelCategory (Algebra O)),
      model.categoryWithCofibrations = cof ∧
      model.categoryWithFibrations = fib ∧
      model.categoryWithWeakEquivalences = weq ∧
      algModel.categoryWithCofibrations = algebraCof h ∧
      algModel.categoryWithFibrations = algebraFib h ∧
      algModel.categoryWithWeakEquivalences = algebraWeq h ∧
      ¬ ReedyCofibrant h (bar h True) := by
  set O := idOperad
  have h : IsIdentityOperad O := idOperad_isIdentity
  let E := algebraEquivalence h
  have hL : HasFiniteLimits (Algebra O) :=
    ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence E.functor⟩
  have hC : HasFiniteColimits (Algebra O) :=
    ⟨fun _ _ _ => Adjunction.hasColimitsOfShape_of_equivalence E.functor⟩
  have hc : (algebraCof h).cofibrations = MorphismProperty.isomorphisms (Algebra O) := by
    ext X Y g
    change IsIso (E.functor.map g) ↔ IsIso g
    exact isIso_iff_of_reflects_iso g E.functor
  have hf : (algebraFib h).fibrations = ⊤ := by
    ext X Y g; exact iff_of_true trivial trivial
  have hw : (algebraWeq h).weakEquivalences = ⊤ := by
    ext X Y g; exact iff_of_true trivial trivial
  refine ⟨isoModel Prop cof fib weq rfl rfl rfl, O, h,
    isoModel (Algebra O) (algebraCof h) (algebraFib h) (algebraWeq h) hc hf hw,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro hR
  letI := algebraColimits h
  have h0 := hR 0
  have hI : IsIso (E.functor.map (latchingMap (bar h True) 0)) := h0
  have hle := leOfHom (inv (E.functor.map (latchingMap (bar h True) 0)))
  have hval : (colimit (latchingForget 0 ⋙ bar h True)).val := hle trivial
  have hEmpty : ∀ a : LatchingIndex 0, False := by
    intro a
    have := a.prop.2
    exact Nat.not_lt_zero _ this
  let bot : Algebra O := (algebraOrderIso h).symm False
  let cc : Cocone (latchingForget 0 ⋙ bar h True) :=
    { pt := bot
      ι := { app := fun a => (hEmpty a).elim
             naturality := fun a => (hEmpty a).elim } }
  exact leOfHom (colimit.desc _ cc) hval

theorem OMA.solution : type_of% @OMA.S_mo_289903.main := main_aux
