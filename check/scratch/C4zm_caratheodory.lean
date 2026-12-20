import Mathlib
/-! # C4zm: joint measurability of the two-point integrand (camp 3, pure Mathlib)

If `Φ τ s` is continuous in the times `τ ∈ ℝ × ℝ` for each spatial argument `s` and measurable in `s` for each `τ`
(Carathéodory), and the tests `t`, `g` are measurable, then `Φ τ s · (t τ · g s)` is a.e.-strongly measurable on the
product, for any measures. No cut-off is needed: for a fixed imaginary shift the complex times stay in the domain of
holomorphy for every real `τ`. -/

open MeasureTheory

namespace C4zm

/-- **Carathéodory measurability of the product integrand.** -/
theorem aestronglyMeasurable_integrand {Y : Type*} [MeasurableSpace Y] (Φ : ℝ × ℝ → Y → ℂ)
    (hc : ∀ s, Continuous fun τ => Φ τ s) (hmeas : ∀ τ, Measurable (Φ τ))
    {t : ℝ × ℝ → ℂ} {g : Y → ℂ} (ht : Measurable t) (hg : Measurable g)
    (μ : Measure (ℝ × ℝ)) (ν : Measure Y) :
    AEStronglyMeasurable (fun p : (ℝ × ℝ) × Y => Φ p.1 p.2 * (t p.1 * g p.2)) (μ.prod ν) := by
  have hu : Measurable (Function.uncurry Φ) :=
    measurable_uncurry_of_continuous_of_measurable hc hmeas
  have h : Measurable (fun p : (ℝ × ℝ) × Y => Function.uncurry Φ p * (t p.1 * g p.2)) :=
    hu.mul ((ht.comp measurable_fst).mul (hg.comp measurable_snd))
  exact h.aestronglyMeasurable

end C4zm

#print axioms C4zm.aestronglyMeasurable_integrand
