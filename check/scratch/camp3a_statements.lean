import Mathlib

open MeasureTheory Set Filter Complex
open scoped ContDiff Topology

namespace P7

/-- A bounded operator that kills the vacuum and a set whose closure contains the
orthogonal complement of the vacuum is zero. -/
theorem eq_zero_of_dense {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : H →L[ℂ] H) (Ω : H) (D : Set H) (hD : ((ℂ ∙ Ω)ᗮ : Set H) ⊆ closure D)
    (hQD : ∀ ψ ∈ D, Q ψ = 0) (hQΩ : Q Ω = 0) : Q = 0 := by
  sorry

/-- Measure form: diagonal measures `μ ψ` with `(μ ψ).real s = ‖P ψ‖ ^ 2` for one measurable `s`;
if `μ ψ s = 0` on `D` and at the vacuum, then `μ ψ s = 0` for every `ψ`. -/
theorem diagonal_eq_zero {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2)
    (Ω : H) (D : Set H) (hD : ((ℂ ∙ Ω)ᗮ : Set H) ⊆ closure D)
    (hμD : ∀ ψ ∈ D, μ ψ s = 0) (hμΩ : μ Ω s = 0) : ∀ ψ, μ ψ s = 0 := by
  sorry

end P7

namespace P4

/-- Laplace transform of a push-forward (warm-up). -/
theorem integral_exp_map {X : Type*} [MeasurableSpace X] (μ : Measure X) {t : X → ℝ} (ht : Measurable t)
    (r : ℝ) : ∫ E, Real.exp (-(r * E)) ∂(μ.map t) = ∫ x, Real.exp (-(r * t x)) ∂μ := by
  sorry

/-- Vacuum-atom version of the Laplace support lemma: if the Laplace transform minus the atom
at `0` decays like `K e^{-m r}`, then `ν` gives no mass to `(0, m)`. -/
theorem measure_Ioo_eq_zero_of_atom {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0}| ≤ K * Real.exp (-(m * r))) :
    ν (Ioo 0 m) = 0 := by
  sorry

end P4

namespace P5

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]

/-- Localised tensor-test uniqueness: on an open product `U ×ˢ W`, smooth tensor tests supported in
`U` and `W` determine every pairing with a continuous compactly supported test supported in `U ×ˢ W`. -/
theorem integral_smul_eq_of_tensor {U : Set E} {W : Set F} (hU : IsOpen U) (hW : IsOpen W)
    (G₁ G₂ : E × F → V) (h₁ : LocallyIntegrableOn G₁ (U ×ˢ W) (μ.prod ν))
    (h₂ : LocallyIntegrableOn G₂ (U ×ˢ W) (μ.prod ν))
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∀ g : F → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ W →
        ∫ p, (f p.1 * g p.2) • G₁ p ∂(μ.prod ν) = ∫ p, (f p.1 * g p.2) • G₂ p ∂(μ.prod ν))
    (k : E × F → ℝ) (hk : Continuous k) (hks : HasCompactSupport k) (hkU : tsupport k ⊆ U ×ˢ W) :
    ∫ p, k p • G₁ p ∂(μ.prod ν) = ∫ p, k p • G₂ p ∂(μ.prod ν) := by
  sorry

end P5

namespace N2glue

/-- Parametric boundary-value uniqueness: `f p` holomorphic on the rectangle `(A,B) × (0,c)` for each
parameter `p`, measurable in `p`, with an `L¹`-in-`p` growth bound `K (Im z)^(-N)` on every ball, and
boundary pairings that vanish after smearing in all variables with tensor tests. Then for almost
every `p`, `f p = 0` on the rectangle. -/
theorem ae_eq_zero {d N : ℕ} {A B c : ℝ} (hc : 0 < c)
    (f : EuclideanSpace ℝ (Fin d) → ℂ → ℂ)
    (hhol : ∀ p, DifferentiableOn ℂ (f p) (Ioo A B ×ℂ Ioo 0 c))
    (hmeas : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, Measurable (fun p => f p z))
    (hbound : ∀ R : ℝ, ∃ K : ℝ, ∀ z ∈ Ioo A B ×ℂ Ioo 0 c,
      ∫ p in Metric.closedBall 0 R, ‖f p z‖ ≤ K * z.im ^ (-(N : ℝ)))
    (hlim : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioo A B →
        Tendsto (fun y : ℝ => ∫ p, ∫ x : ℝ, f p (x + y * I) * ((χ x * φ p : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ p, ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, f p z = 0 := by
  sorry

end N2glue
