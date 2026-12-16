import OMAStatements.S_mo_191724
import Mathlib.Tactic

-- Problem: mo-191724: Commutative spectral triples as algebras of functions.
-- Upstream: formal-conjectures statements/mo-191724.lean:0 (declaration OMA.S_mo_191724.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: the norm closure of a commutative star subalgebra of B(H) is a commutative unital
-- C*-algebra; Gelfand duality (gelfandStarTransform) gives an isometric star isomorphism with
-- C(characterSpace, C), and the original algebra is dense in its closure.
open OMA.S_mo_191724

section

theorem mo191724_gelfand_exists (B : Type) [CommCStarAlgebra B] :
    ∃ (X : Type) (t : TopologicalSpace X) (c : @CompactSpace X t) (h : @T2Space X t),
      letI : TopologicalSpace X := t
      ∃ e : B ≃⋆ₐ[ℂ] C(X, ℂ), Isometry e :=
  ⟨WeakDual.characterSpace ℂ B, inferInstance, inferInstance, inferInstance,
    gelfandStarTransform B, gelfandTransform_isometry B⟩

noncomputable def mo191724_closureCStar {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (hA : ∀ a b : A, a * b = b * a) : CommCStarAlgebra (representedClosure A) := by
  letI : CommRing (representedClosure A) := StarSubalgebra.commRingTopologicalClosure A hA
  haveI : IsClosed ((representedClosure A : Set (H →L[ℂ] H))) := A.isClosed_topologicalClosure
  letI : NormedCommRing (representedClosure A) :=
    { SubringClass.toNormedRing (representedClosure A) with mul_comm := mul_comm }
  exact { }

end

theorem OMA.solution : type_of% @OMA.S_mo_191724.main := by
  intro H _ _ _ A hA
  have hd : DenseRange (StarSubalgebra.inclusion A.le_topologicalClosure) :=
    (denseRange_inclusion_iff (s := (A : Set (H →L[ℂ] H)))
      (t := (A.topologicalClosure : Set (H →L[ℂ] H))) A.le_topologicalClosure).2
      A.topologicalClosure_coe.le
  obtain ⟨X, t, c, h, e, he⟩ :=
    @mo191724_gelfand_exists (representedClosure A) (mo191724_closureCStar A hA)
  exact ⟨X, t, c, h, e, he, e.surjective.denseRange.comp hd he.continuous⟩
