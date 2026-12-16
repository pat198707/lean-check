import OMAStatements.S_mo_361701
import Mathlib.Tactic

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

instance aleph0_isRegular_fact : Fact (Cardinal.IsRegular Cardinal.aleph0.{u}) := Cardinal.fact_isRegular_aleph0
noncomputable instance aleph0OrdToType_orderBot : OrderBot Cardinal.aleph0.{u}.ord.ToType := Cardinal.orderBotAleph0OrdToType.{u}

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
