import Mathlib
/-! # C4zb: local L¹ bounds on `Fin 2 → S` transfer to `S × S` (camp 3, pure Mathlib)

A bound `IntegrableOn Ψ P ∧ ∫_P ‖Ψ‖ ≤ C` for the product measure `Measure.pi (fun _ => μ)` on `Fin 2 → S` gives the
same bound for `Ψ ∘ finTwoArrow.symm` on `S × S` with `μ.prod μ`, over the preimage of `P`. For the set
`{s | ∀ i, ‖s i‖ ≤ R}` the preimage is `{p | ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R}`. -/

open MeasureTheory

namespace C4zb

variable {S : Type*} [MeasurableSpace S]

/-- **Transfer of a local L¹ bound from `Fin 2 → S` to `S × S`.** -/
theorem bound_prod (μ : Measure S) [SigmaFinite μ] (Ψ : (Fin 2 → S) → ℂ) (P : Set (Fin 2 → S)) {C : ℝ}
    (h : IntegrableOn Ψ P (Measure.pi fun _ => μ) ∧ ∫ s in P, ‖Ψ s‖ ∂(Measure.pi fun _ => μ) ≤ C) :
    IntegrableOn (fun p : S × S => Ψ (MeasurableEquiv.finTwoArrow.symm p))
        (MeasurableEquiv.finTwoArrow.symm ⁻¹' P) (μ.prod μ) ∧
      ∫ p in MeasurableEquiv.finTwoArrow.symm ⁻¹' P, ‖Ψ (MeasurableEquiv.finTwoArrow.symm p)‖ ∂(μ.prod μ) ≤ C := by
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → S) ≃ᵐ S × S).symm
      (μ.prod μ) (Measure.pi fun _ => μ) :=
    (measurePreserving_finTwoArrow μ).symm _
  have he := MeasurableEquiv.measurableEmbedding (MeasurableEquiv.finTwoArrow : (Fin 2 → S) ≃ᵐ S × S).symm
  refine ⟨(hmp.integrableOn_comp_preimage he).2 h.1, ?_⟩
  calc ∫ p in MeasurableEquiv.finTwoArrow.symm ⁻¹' P, ‖Ψ (MeasurableEquiv.finTwoArrow.symm p)‖ ∂(μ.prod μ)
      = ∫ s in P, ‖Ψ s‖ ∂(Measure.pi fun _ => μ) := hmp.setIntegral_preimage_emb he (fun s => ‖Ψ s‖) P
    _ ≤ C := h.2

/-- The preimage of the box `{s | ∀ i, ‖s i‖ ≤ R}` under `finTwoArrow.symm`. -/
lemma preimage_box [Norm S] (R : ℝ) :
    (MeasurableEquiv.finTwoArrow : (Fin 2 → S) ≃ᵐ S × S).symm ⁻¹' {s | ∀ i, ‖s i‖ ≤ R}
      = {p : S × S | ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R} := by
  ext p
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Fin.forall_fin_two]
  first
    | rfl
    | simp [MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo, piFinTwoEquiv]

end C4zb

#print axioms C4zb.bound_prod
#print axioms C4zb.preimage_box
