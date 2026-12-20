import Mathlib

/-!
# C4cw: a box L¹ bound gives a full-space L¹ bound against a bounded weight supported in the box
(pure Mathlib). Used per circle point `θ` for `hcirc` of `C4cl.hloc_of_circle`, with
`Φ = continuation at ![a - u θ, a + u θ]`, `g = g0 ⊗ g1`, `B` = the (A)(b) box (C4hc).
-/

open MeasureTheory Set

namespace C4cw

variable {α : Type*} [MeasurableSpace α]

theorem weighted_bound (μ : Measure α) (Φ g : α → ℂ) {B : Set α} {C Cg : ℝ}
    (hB : MeasurableSet B) (hCg : 0 ≤ Cg) (hg : ∀ s, ‖g s‖ ≤ Cg) (hgB : ∀ s, s ∉ B → g s = 0)
    (hgm : AEStronglyMeasurable g μ)
    (hΦ : IntegrableOn Φ B μ ∧ ∫ s in B, ‖Φ s‖ ∂μ ≤ C) :
    Integrable (fun s => Φ s * g s) μ ∧ ∫ s, ‖Φ s * g s‖ ∂μ ≤ Cg * C := by
  have hpt : ∀ s, ‖Φ s * g s‖ ≤ Cg * ‖Φ s‖ := by
    intro s
    rw [norm_mul, mul_comm Cg]
    exact mul_le_mul_of_nonneg_left (hg s) (norm_nonneg _)
  have heq : (fun s => Φ s * g s) = B.indicator (fun s => Φ s * g s) := by
    funext s
    by_cases hs : s ∈ B
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, hgB s hs, mul_zero]
  have hIB : IntegrableOn (fun s => Φ s * g s) B μ :=
    Integrable.mono' (hΦ.1.norm.const_mul Cg) (hΦ.1.aestronglyMeasurable.mul hgm.restrict)
      (Filter.Eventually.of_forall hpt)
  have hI : Integrable (fun s => Φ s * g s) μ := by
    rw [heq]; exact (integrable_indicator_iff hB).2 hIB
  refine ⟨hI, ?_⟩
  have h1 : ∫ s, ‖Φ s * g s‖ ∂μ = ∫ s in B, ‖Φ s * g s‖ ∂μ := by
    rw [← integral_indicator hB]
    congr 1
    funext s
    by_cases hs : s ∈ B
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, hgB s hs, mul_zero, norm_zero]
  rw [h1]
  calc ∫ s in B, ‖Φ s * g s‖ ∂μ ≤ ∫ s in B, Cg * ‖Φ s‖ ∂μ :=
        setIntegral_mono hIB.norm (hΦ.1.norm.const_mul Cg) hpt
    _ = Cg * ∫ s in B, ‖Φ s‖ ∂μ := integral_const_mul _ _
    _ ≤ Cg * C := mul_le_mul_of_nonneg_left hΦ.2 hCg

end C4cw

#print axioms C4cw.weighted_bound
