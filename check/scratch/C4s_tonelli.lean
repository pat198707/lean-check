import Mathlib
/-! # C4s: the `hint` input of C4q from an (A)-shaped bound (camp 3, pure Mathlib; UNCHECKED draft, Session 101)

(A) gives, for every `w'` in a band, `IntegrableOn (F w') Sset` and `∫ s in Sset, ‖F w' s‖ ≤ B`. With
`k s := c * ∫⁻ w' in band, ‖F w' s‖ₑ` (C4r's shell function, `c = (π ρ²)⁻¹`) Tonelli gives
`∫⁻ s in Sset, k s ≤ c * (ofReal B * volume band)`. -/

open MeasureTheory Set
open scoped ENNReal

namespace C4s

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] {μ : Measure S} [SFinite μ]

/-- Bochner bound ⇒ lintegral bound. -/
theorem lintegral_enorm_le_ofReal {f : S → E} {B : ℝ} (hf : Integrable f μ) (hB : ∫ s, ‖f s‖ ∂μ ≤ B) :
    ∫⁻ s, ‖f s‖ₑ ∂μ ≤ ENNReal.ofReal B := by
  rw [← ofReal_integral_norm_eq_lintegral_enorm hf]
  exact ENNReal.ofReal_le_ofReal hB

/-- Tonelli over the band. -/
theorem lintegral_band_le (F : ℂ → S → E) {band : Set ℂ} (hband : MeasurableSet band)
    (hmeas : AEMeasurable (fun p : S × ℂ => ‖F p.2 p.1‖ₑ) (μ.prod (volume.restrict band)))
    {B : ℝ≥0∞} (hB : ∀ w ∈ band, ∫⁻ s, ‖F w s‖ₑ ∂μ ≤ B) :
    ∫⁻ s, (∫⁻ w in band, ‖F w s‖ₑ) ∂μ ≤ B * volume band := by
  rw [lintegral_lintegral_swap (f := fun s w => ‖F w s‖ₑ) hmeas]
  calc ∫⁻ w in band, ∫⁻ s, ‖F w s‖ₑ ∂μ ≤ ∫⁻ _ in band, B := setLIntegral_mono' hband hB
    _ = B * volume band := setLIntegral_const band B

/-- The `hint` of C4q for one level, (A)-shaped hypotheses on the restricted parameter measure. -/
theorem shell_hint (F : ℂ → S → E) {band : Set ℂ} (hband : MeasurableSet band) {Sset : Set S}
    (hmeas : AEMeasurable (fun p : S × ℂ => ‖F p.2 p.1‖ₑ) ((μ.restrict Sset).prod (volume.restrict band)))
    {B : ℝ} (hint : ∀ w ∈ band, IntegrableOn (F w) Sset μ)
    (hbd : ∀ w ∈ band, ∫ s in Sset, ‖F w s‖ ∂μ ≤ B) (c : ℝ≥0∞) (hc : c ≠ ∞) :
    ∫⁻ s in Sset, c * (∫⁻ w in band, ‖F w s‖ₑ) ∂μ ≤ c * (ENNReal.ofReal B * volume band) := by
  rw [lintegral_const_mul' c _ hc]
  gcongr
  exact lintegral_band_le (μ := μ.restrict Sset) F hband hmeas
    (fun w hw => lintegral_enorm_le_ofReal (hint w hw) (hbd w hw))

end C4s

#print axioms C4s.shell_hint
