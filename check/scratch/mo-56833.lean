import Mathlib

/-!
# Symplectic manifolds as locally ringed spaces

Source: https://mathoverflow.net/questions/56833

The first question asks whether symplectic manifolds and symplectomorphisms admit a fully
faithful functor to locally ringed spaces which commutes with the forgetful functors to
topological spaces, up to natural isomorphism.

We state the necessary restriction to finite zero-dimensional symplectic manifolds.
Each finite discrete space has a unique smooth zero-dimensional structure and a unique
symplectic form: the zero form is closed and nondegenerate on zero tangent spaces.
Its symplectomorphisms are exactly the homeomorphisms. Thus the source of the restricted
problem is the full subcategory of the core of topological spaces on finite discrete spaces.
A disproof for this subcategory rules out the functor in the first question.
-/

namespace OMA.S_mo_56833

open AlgebraicGeometry CategoryTheory

universe u

def finiteDiscrete : ObjectProperty (Core TopCat.{u}) :=
  fun X => Finite X.of ∧ DiscreteTopology X.of

abbrev FiniteZeroSymp := finiteDiscrete.FullSubcategory

def underlying : FiniteZeroSymp.{u} ⥤ TopCat.{u} :=
  finiteDiscrete.ι ⋙ Core.inclusion TopCat.{u}

theorem main :
    ∃ F : FiniteZeroSymp.{u} ⥤ LocallyRingedSpace.{u},
      F.Full ∧ F.Faithful ∧ Nonempty (F ⋙ LocallyRingedSpace.forgetToTop ≅ underlying) := by
  sorry


end OMA.S_mo_56833

open AlgebraicGeometry CategoryTheory OMA.S_mo_56833

universe v

noncomputable def toOfEmptyLRS (X Y : LocallyRingedSpace.{v}) (h : IsEmpty X.carrier) : X ⟶ Y :=
  ⟨⟨TopCat.ofHom ⟨fun x => (h.false x).elim,
    ⟨fun s _ => by
      have := h
      first
      | (rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty)
      | exact (Set.eq_empty_of_isEmpty _).symm ▸ isOpen_empty
      | (convert isOpen_empty; exact Set.eq_empty_of_isEmpty _)⟩⟩,
    { app := fun U => by
        have := h
        exact (TopCat.Sheaf.isTerminalOfEqEmpty X.sheaf (Subsingleton.elim _ _)).from _
      naturality := fun U V i => by
        have := h
        exact (TopCat.Sheaf.isTerminalOfEqEmpty X.sheaf (Subsingleton.elim _ _)).hom_ext _ _ }⟩,
    fun x => (h.false x).elim⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56833.main) := by
  rintro ⟨F, hFull, hFaith, ⟨e⟩⟩
  let E : FiniteZeroSymp := ⟨⟨TopCat.of PEmpty⟩, ⟨inferInstanceAs (Finite PEmpty),
    inferInstanceAs (DiscreteTopology PEmpty)⟩⟩
  let P : FiniteZeroSymp := ⟨⟨TopCat.of PUnit⟩, ⟨inferInstanceAs (Finite PUnit),
    inferInstanceAs (DiscreteTopology PUnit)⟩⟩
  have hE : IsEmpty (F.obj E).carrier := ⟨fun x => PEmpty.elim (e.hom.app E x)⟩
  let g : E ⟶ P := F.preimage (toOfEmptyLRS (F.obj E) (F.obj P) hE)
  exact PEmpty.elim (g.hom.iso.inv PUnit.unit)

#print axioms OMA.disproof
