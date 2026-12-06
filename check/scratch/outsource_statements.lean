import Mathlib

open MeasureTheory Set
open scoped ContDiff

namespace B4a

theorem exists_const_of_integral_deriv_mul_eq_zero {A B : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, ((deriv φ x : ℝ) : ℂ) * u x = 0) :
    ∃ c : ℂ, ∀ x ∈ Ioo A B, u x = c := by
  sorry

theorem exists_poly_of_integral_iteratedDeriv_mul_eq_zero {A B : ℝ} (m : ℕ) {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x = 0) :
    ∃ a : Fin m → ℂ, ∀ x ∈ Ioo A B, u x = ∑ i, a i * (x : ℂ) ^ (i : ℕ) := by
  sorry

end B4a

namespace B3c

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]

theorem ae_slice_zero (H : E × F → V) (hH : Integrable H (μ.prod ν))
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : F → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ p, (f p.1 * g p.2) • H p ∂(μ.prod ν) = 0)
    (g : F → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∀ᵐ x ∂μ, ∫ y, g y • H (x, y) ∂ν = 0 := by
  sorry

theorem ae_eq_zero_of_integral_tensor_smul_eq_zero
    (H : E × F → V) (hH : LocallyIntegrable H (μ.prod ν))
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : F → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ p, (f p.1 * g p.2) • H p ∂(μ.prod ν) = 0) :
    ∀ᵐ p ∂(μ.prod ν), H p = 0 := by
  sorry

end B3c
