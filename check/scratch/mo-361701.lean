import Mathlib

/-!
# An explicit free left fibration

Source: https://mathoverflow.net/questions/361701

The question asks for a construction of the free left fibration without passing through
its classifying functor, and in particular for an explicit covariant fibrant replacement.
Here is the left horn construction. Given a map of simplicial sets `p : X → C`,
attach fillers for left horns over `C`, then take the colimit of the resulting countable
sequence. This gives a functorial factorization `X → E → C`. The first map is a
countable composite of pushouts of coproducts of left horn inclusions and is left anodyne.
The second map is a left fibration.

This is a model for the free left fibration when `X` and `C` are quasicategories,
and applies in particular to a cocartesian fibration as in the question. The construction
works for all simplicial sets. A left anodyne map over `C` is a covariant trivial
cofibration and a left fibration over `C` is covariantly fibrant (Lurie, Higher Topos
Theory, Proposition 2.1.4.9 and the dual of Corollary 2.2.3.12).
-/

namespace OMA.S_mo_361701

open CategoryTheory MorphismProperty

universe u

/-- The horns `Λ[n,i] → Δ[n]` for `n ≥ 1` and `0 ≤ i < n`.
The index in the supremum is one less than the simplex dimension. -/
def leftHorns : MorphismProperty SSet.{u} :=
  ⨆ n : ℕ, MorphismProperty.ofHoms
    (fun i : Fin (n + 1) ↦ (SSet.horn.{u} (n + 1) i.castSucc).ι)

/-- Left fibrations have the right lifting property against every left horn. -/
def leftFibrations : MorphismProperty SSet.{u} :=
  leftHorns.rlp

/-- Left anodyne maps have the left lifting property against every left fibration. -/
def leftAnodyne : MorphismProperty SSet.{u} :=
  leftFibrations.llp

theorem main :
    ∃ F : FunctorialFactorizationData (leftAnodyne.{u}) (leftFibrations.{u}),
      ∀ f : Arrow SSet.{u},
        transfiniteCompositionsOfShape (coproducts.{u} leftHorns.{u}).pushouts ℕ
          (F.i.app f) := by
  sorry

end OMA.S_mo_361701

-- Problem: mo-361701: An explicit free left fibration
-- Upstream: formal-conjectures statements/mo-361701.lean:0 (declaration OMA.S_mo_361701.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: Quillen's small object argument for the left horns at the cardinal aleph0 (horns are
-- finite, hence finitely presentable). Mathlib's SmallObject.functorialFactorizationData gives
-- the factorization into I.rlp.llp = leftAnodyne and I.rlp = leftFibrations, and its first map is a
-- transfinite composition of pushouts of coproducts of left horns of shape aleph0.ord.ToType,
-- which is order-isomorphic to ℕ (same pattern as Mathlib's innerHornInclusions instances).

open CategoryTheory MorphismProperty OMA.S_mo_361701

universe u

attribute [local instance] Cardinal.fact_isRegular_aleph0
  Cardinal.orderBotAleph0OrdToType

instance leftHorns_isSmall : MorphismProperty.IsSmall.{u} leftHorns.{u} := by
  have (n : ℕ) : MorphismProperty.IsSmall.{u}
    (MorphismProperty.ofHoms.{u}
      (fun i : Fin (n + 1) ↦ (SSet.horn.{u} (n + 1) i.castSucc).ι)) :=
    isSmall_ofHoms ..
  exact isSmall_iSup _

instance leftHorns_isCardinal :
    IsCardinalForSmallObjectArgument leftHorns.{u} Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{u} A := by
      simp only [leftHorns, iSup_iff] at hi
      obtain ⟨n, ⟨i⟩⟩ := hi
      infer_instance
    infer_instance

theorem main_aux :
    ∃ F : FunctorialFactorizationData (leftAnodyne.{u}) (leftFibrations.{u}),
      ∀ f : Arrow SSet.{u},
        transfiniteCompositionsOfShape (coproducts.{u} leftHorns.{u}).pushouts ℕ
          (F.i.app f) := by
  let e : ℕ ≃o Cardinal.aleph0.{u}.ord.ToType :=
    ULift.orderIso.{u}.symm.trans
      (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))
  refine ⟨SmallObject.functorialFactorizationData leftHorns.{u} Cardinal.aleph0.{u}, fun f => ?_⟩
  rw [MorphismProperty.transfiniteCompositionsOfShape_eq_of_orderIso _ e]
  exact SmallObject.transfiniteCompositionsOfShape_ιObj leftHorns.{u} Cardinal.aleph0.{u} f.hom

theorem OMA.solution : type_of% @OMA.S_mo_361701.main := main_aux

#print axioms OMA.solution
