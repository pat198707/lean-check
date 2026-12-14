import Mathlib

/-!
# Reedy cofibrancy of the bar construction for algebras

Source: https://mathoverflow.net/questions/289903

The question asks whether, for an admissible colored operad O in a model
category M and an arbitrary O-algebra A, the simplicial bar construction of
the free-forgetful adjunction at A is Reedy cofibrant. There is no assumption
that the underlying object of A is cofibrant. We state the negative answer
by exhibiting a counterexample with one color, namely the identity operad
in the cartesian category of propositions.

In a thin cartesian category all parallel maps agree. Thus for one color
an operad consists of arity objects, a unit map, and substitution maps.
Symmetric group actions are necessarily identities, and all operad and
algebra equations hold by thinness. The identity operad has arity object
True in arity one and False in every other arity, including arity zero.
Every proposition has its unique algebra structure and all morphisms are
algebra morphisms. The underlying-object functor is therefore an equivalence
with Prop. Its inverse is the free functor. The model structure transfers
along this equivalence. The bar construction is constant because the
free-forgetful comonad acts as the identity on the subtype of algebras.
For a simplicial object the latching category at degree n
uses the proper surjections from [n], passing to the opposite category.
The theorem certifies the model structure and a failure of Reedy
cofibrancy at the algebra True.
-/

namespace OMA.S_mo_289903

open CategoryTheory Limits HomotopicalAlgebra Opposite

/-- An operad with one color in the cartesian category of propositions. -/
structure ThinOperad where
  operations : ℕ → Prop
  unit : operations 1
  substitute : ∀ (n : ℕ) (k : Fin n → ℕ),
    operations n → (∀ i : Fin n, operations (k i)) → operations (∑ i, k i)

/-- A proposition has an algebra structure when it admits the action maps. -/
def HasAction (O : ThinOperad) (X : Prop) : Prop :=
  ∀ n : ℕ, O.operations n → (Fin n → X) → X

def IsIdentityOperad (O : ThinOperad) : Prop :=
  ∀ n, O.operations n ↔ n = 1

abbrev cof : CategoryWithCofibrations Prop where
  cofibrations := MorphismProperty.isomorphisms Prop

abbrev fib : CategoryWithFibrations Prop where
  fibrations := ⊤

abbrev weq : CategoryWithWeakEquivalences Prop where
  weakEquivalences := ⊤

/-- All arrows of the ambient category between algebras preserve the action,
because the action squares have parallel arrows in a thin category. -/
abbrev Algebra (O : ThinOperad) := {X : Prop // HasAction O X}

/-- The inverse sends each proposition to its unique algebra structure. -/
def algebraOrderIso {O : ThinOperad} (h : IsIdentityOperad O) : Algebra O ≃o Prop where
  toFun := Subtype.val
  invFun X := ⟨X, by
    intro n hn xs
    have hn' := (h n).mp hn
    subst n
    exact xs 0⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

abbrev algebraEquivalence {O : ThinOperad} (h : IsIdentityOperad O) : Algebra O ≌ Prop :=
  (algebraOrderIso h).equivalence

/-- The free algebra functor is left adjoint to the underlying-object functor. -/
def freeForgetAdjunction {O : ThinOperad} (h : IsIdentityOperad O) :
    (algebraEquivalence h).inverse ⊣ (algebraEquivalence h).functor :=
  (algebraEquivalence h).symm.toAdjunction

/-- The bar construction for this adjunction is constant at the algebra on X. -/
def bar {O : ThinOperad} (h : IsIdentityOperad O) (X : Prop) : SimplicialObject (Algebra O) :=
  (Functor.const SimplexCategoryᵒᵖ).obj ((algebraEquivalence h).inverse.obj X)

/-- The direct maps in the opposite of the simplex category. -/
abbrev direct : MorphismProperty SimplexCategoryᵒᵖ :=
  (MorphismProperty.epimorphisms SimplexCategory).op

/-- The proper direct maps in the opposite of the simplex category. -/
def properDirect : MorphismProperty SimplexCategoryᵒᵖ :=
  fun a b f => Epi f.unop ∧ a.unop.len < b.unop.len

abbrev LatchingIndex (n : ℕ) :=
  properDirect.Over direct (op (SimplexCategory.mk n))

def latchingForget (n : ℕ) : LatchingIndex n ⥤ SimplexCategoryᵒᵖ :=
  MorphismProperty.Over.forget properDirect direct _ ⋙ CategoryTheory.Over.forget _

def latchingCocone {D : Type*} [Category D] (X : SimplicialObject D) (n : ℕ) :
    Cocone (latchingForget n ⋙ X) where
  pt := X.obj (op (SimplexCategory.mk n))
  ι :=
    { app := fun f => X.map ((MorphismProperty.Over.forget properDirect direct _).obj f).hom
      naturality := by
        intro a b f
        dsimp [latchingForget]
        rw [Category.comp_id, ← X.map_comp]
        exact congrArg X.map (MorphismProperty.Over.w f) }

noncomputable def latchingMap {D : Type*} [Category D] (X : SimplicialObject D) (n : ℕ)
    [HasColimit (latchingForget n ⋙ X)] :
    colimit (latchingForget n ⋙ X) ⟶ X.obj (op (SimplexCategory.mk n)) :=
  colimit.desc _ (latchingCocone X n)

abbrev algebraCof {O : ThinOperad} (h : IsIdentityOperad O) :
    CategoryWithCofibrations (Algebra O) where
  cofibrations := cof.cofibrations.inverseImage (algebraEquivalence h).functor

abbrev algebraFib {O : ThinOperad} (h : IsIdentityOperad O) :
    CategoryWithFibrations (Algebra O) where
  fibrations := fib.fibrations.inverseImage (algebraEquivalence h).functor

abbrev algebraWeq {O : ThinOperad} (h : IsIdentityOperad O) :
    CategoryWithWeakEquivalences (Algebra O) where
  weakEquivalences := weq.weakEquivalences.inverseImage (algebraEquivalence h).functor

abbrev algebraColimits {O : ThinOperad} (h : IsIdentityOperad O) :
    HasColimitsOfSize.{0, 0} (Algebra O) :=
  ⟨fun _ _ => Adjunction.hasColimitsOfShape_of_equivalence (algebraEquivalence h).functor⟩

/-- Reedy cofibrancy in the transferred model structure. -/
def ReedyCofibrant {O : ThinOperad} (h : IsIdentityOperad O)
    (X : SimplicialObject (Algebra O)) : Prop :=
  letI := algebraColimits h
  ∀ n : ℕ, (algebraCof h).cofibrations (latchingMap X n)

/-- The identity operad is admissible in the model category with isomorphisms as
cofibrations and all maps as fibrations and weak equivalences. The bar construction
of its algebra on True fails to be Reedy cofibrant. -/
theorem main :
    ∃ (model : ModelCategory Prop) (O : ThinOperad) (h : IsIdentityOperad O)
      (algModel : ModelCategory (Algebra O)),
      model.categoryWithCofibrations = cof ∧
      model.categoryWithFibrations = fib ∧
      model.categoryWithWeakEquivalences = weq ∧
      algModel.categoryWithCofibrations = algebraCof h ∧
      algModel.categoryWithFibrations = algebraFib h ∧
      algModel.categoryWithWeakEquivalences = algebraWeq h ∧
      ¬ ReedyCofibrant h (bar h True) := by
  sorry

end OMA.S_mo_289903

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

#print axioms OMA.solution
