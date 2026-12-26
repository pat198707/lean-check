import Mathlib
open MeasureTheory Filter Set Complex Topology
open scoped ContDiff
namespace C4M4
/-- `G a j` is the `j`-th `w`-derivative of a function `G a 0` that is holomorphic on the upper half-plane. -/
theorem ae_top_derivative_zero {L : ℕ} (hL : 1 ≤ L) {T : ℝ} (hT : 0 < T) {G : ℝ → ℕ → ℂ → ℂ}
    (hGm : ∀ j ≤ L, StronglyMeasurable
      (Function.uncurry fun a w => {w : ℂ | 0 < w.im}.indicator (G a j) w))
    (hG : ∀ a, ∀ j < L, ∀ w : ℂ, 0 < w.im → HasDerivAt (G a j) (G a (j + 1) w) w)
    (hGL : ∀ a, DifferentiableOn ℂ (G a L) {w : ℂ | 0 < w.im})
    (hB : ∃ K : ℝ, ∀ j ≤ 1, ∀ w : ℂ, |w.re| ≤ 3 → 0 < w.im → w.im ≤ 2 →
      IntegrableOn (fun a => G a j w) (Icc (-T) T) ∧ ∫ a in Icc (-T) T, ‖G a j w‖ ≤ K)
    (hlim : ∀ t0 t1 : ℝ → ℝ, ContDiff ℝ ∞ t0 → HasCompactSupport t0 → ContDiff ℝ ∞ t1 →
      HasCompactSupport t1 → (∀ a u : ℝ, t0 (a - u) * t1 (a + u) ≠ 0 → |a| ≤ T ∧ |u| ≤ 2) →
      Tendsto (fun y : ℝ => ∫ p : ℝ × ℝ, G p.1 0 ((p.2 : ℂ) + y * I) *
        ((iteratedDeriv L (fun u => t0 (p.1 - u) * t1 (p.1 + u)) p.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ a ∂(volume : Measure ℝ), |a| < T → ∀ w : ℂ, 0 < w.im → G a L w = 0 := by
  sorry
end C4M4
