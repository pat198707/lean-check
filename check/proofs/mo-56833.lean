import OMAStatements.S_mo_56833
import Mathlib.Tactic

-- Problem: mo-56833: Symplectic manifolds as locally ringed spaces (restriction to finite zero-dimensional symplectic manifolds).
-- Upstream: formal-conjectures statements/mo-56833.lean:0 (declaration OMA.S_mo_56833.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: the empty space is sent to a locally ringed space with empty carrier, which maps to every
-- locally ringed space; fullness would then give an isomorphism from the empty space to a point.

open AlgebraicGeometry CategoryTheory OMA.S_mo_56833

universe v

noncomputable def toOfEmptyLRS (X Y : LocallyRingedSpace.{v}) (h : IsEmpty X.carrier) : X ⟶ Y :=
  ⟨⟨TopCat.ofHom ⟨fun x => (h.false x).elim,
    ⟨fun s _ => by
      have := h
      rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]
      exact isOpen_empty⟩⟩,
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
