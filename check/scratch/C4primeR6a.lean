import Mathlib
/-! C4primeR6a: R6 step (a) for C4' (uniform exponent): partial integrals of a function that is integrable on
every `K ×ˢ univ` (K compact) are locally integrable. Used twice in the de-smearing (B3c applied twice). -/
namespace C4primeR6a
open MeasureTheory Set

theorem locallyIntegrable_partial {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [LocallyCompactSpace E]
    [MeasurableSpace F] {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]
    (G : E × F → ℂ) (hG : ∀ K : Set E, IsCompact K → IntegrableOn G (K ×ˢ univ) (μ.prod ν)) :
    LocallyIntegrable (fun x => ∫ y, G (x, y) ∂ν) μ := by
  rw [locallyIntegrable_iff]
  intro K hK
  have h1 : Integrable G ((μ.restrict K).prod ν) := by
    have e : (μ.restrict K).prod ν = (μ.prod ν).restrict (K ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [e]
    exact hG K hK
  exact h1.integral_prod_left

end C4primeR6a
#print axioms C4primeR6a.locallyIntegrable_partial
