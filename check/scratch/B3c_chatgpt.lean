import Mathlib

open MeasureTheory Set
open scoped ContDiff

namespace B3c

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V]
  {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]

/-- The Stone-Weierstrass step: tensor-product tests
determine all smooth compactly supported tests. -/
private theorem integral_smooth_test_eq_zero
    (H : E × F → V)
    (hH : LocallyIntegrable H (μ.prod ν))
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      HasCompactSupport f →
      ∀ g : F → ℝ, ContDiff ℝ ∞ g →
        HasCompactSupport g →
        ∫ p, (f p.1 * g p.2) • H p ∂(μ.prod ν) = 0) :
    ∀ Ψ : E × F → ℝ, ContDiff ℝ ∞ Ψ →
      HasCompactSupport Ψ →
      ∫ p, Ψ p • H p ∂(μ.prod ν) = 0 := by
  sorry

/-- Tensor products of smooth compactly supported
tests determine a locally integrable function. -/
theorem ae_eq_zero_of_integral_tensor_smul_eq_zero
    (H : E × F → V) (hH : LocallyIntegrable H (μ.prod ν))
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      HasCompactSupport f →
      ∀ g : F → ℝ, ContDiff ℝ ∞ g →
        HasCompactSupport g →
        ∫ p, (f p.1 * g p.2) • H p ∂(μ.prod ν) = 0) :
    ∀ᵐ p ∂(μ.prod ν), H p = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hH
  intro Ψ hΨ hΨc
  exact integral_smooth_test_eq_zero H hH h Ψ hΨ hΨc

end B3c

#print axioms B3c.ae_eq_zero_of_integral_tensor_smul_eq_zero
