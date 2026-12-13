import Mathlib

/-!
# Commutative spectral triples as algebras of functions

Source: https://mathoverflow.net/questions/191724

We formalize the first structural question, which asks whether the algebra of every
commutative spectral triple embeds into the continuous functions on a compact space.

In the unital convention, identify the algebra of the triple with its faithful
representation as a commutative unital complex star subalgebra of the bounded
operators on a complex Hilbert space. Its operator-norm closure is isometrically
star isomorphic to the algebra of continuous complex-valued functions on some
compact Hausdorff space. The restriction to the original algebra is an isometric
unital star algebra embedding with dense range.

The statement holds for every such represented algebra, so it requires no
conditions on the Dirac operator.
-/

namespace OMA.S_mo_191724

/-- The operator-norm closure of the represented algebra. -/
noncomputable def representedClosure {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (H →L[ℂ] H) :=
  A.topologicalClosure

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : StarSubalgebra ℂ (H →L[ℂ] H)), (∀ a b : A, a * b = b * a) →
    ∃ (X : Type) (t : TopologicalSpace X) (c : @CompactSpace X t) (h : @T2Space X t),
      letI : TopologicalSpace X := t
      letI : CompactSpace X := c
      letI : T2Space X := h
      ∃ e : representedClosure A ≃⋆ₐ[ℂ] C(X, ℂ),
        Isometry e ∧
          DenseRange (e ∘ StarSubalgebra.inclusion (A.le_topologicalClosure)) := by
  sorry


theorem gelfand_exists (B : Type) [CommCStarAlgebra B] :
    ∃ (X : Type) (t : TopologicalSpace X) (c : @CompactSpace X t) (h : @T2Space X t),
      letI : TopologicalSpace X := t
      ∃ e : B ≃⋆ₐ[ℂ] C(X, ℂ), Isometry e :=
  ⟨WeakDual.characterSpace ℂ B, inferInstance, inferInstance, inferInstance,
    gelfandStarTransform B, gelfandTransform_isometry B⟩

noncomputable def closureCStar {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : StarSubalgebra ℂ (H →L[ℂ] H)) (hA : ∀ a b : A, a * b = b * a) :
    CommCStarAlgebra (representedClosure A) := by
  letI : CommRing (representedClosure A) := StarSubalgebra.commRingTopologicalClosure A hA
  haveI : IsClosed ((representedClosure A : Set (H →L[ℂ] H))) := A.isClosed_topologicalClosure
  letI : NormedCommRing (representedClosure A) :=
    { SubringClass.toNormedRing (representedClosure A) with mul_comm := mul_comm }
  exact { }

theorem main_proof :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : StarSubalgebra ℂ (H →L[ℂ] H)), (∀ a b : A, a * b = b * a) →
    ∃ (X : Type) (t : TopologicalSpace X) (c : @CompactSpace X t) (h : @T2Space X t),
      letI : TopologicalSpace X := t
      letI : CompactSpace X := c
      letI : T2Space X := h
      ∃ e : representedClosure A ≃⋆ₐ[ℂ] C(X, ℂ),
        Isometry e ∧
          DenseRange (e ∘ StarSubalgebra.inclusion (A.le_topologicalClosure)) := by
  intro H _ _ _ A hA
  have hd : DenseRange (StarSubalgebra.inclusion A.le_topologicalClosure) :=
    (denseRange_inclusion_iff (s := (A : Set (H →L[ℂ] H)))
      (t := (A.topologicalClosure : Set (H →L[ℂ] H))) A.le_topologicalClosure).2
      A.topologicalClosure_coe.le
  obtain ⟨X, t, c, h, e, he⟩ := @gelfand_exists (representedClosure A) (closureCStar A hA)
  exact ⟨X, t, c, h, e, he, e.surjective.denseRange.comp hd he.continuous⟩

#print axioms main_proof

end OMA.S_mo_191724
