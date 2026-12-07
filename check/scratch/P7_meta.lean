import Mathlib

open MeasureTheory Set Filter Complex
open scoped ContDiff Topology

namespace P7

/-- A bounded operator that kills the vacuum and a set
whose closure contains the
orthogonal complement of the vacuum is zero. -/
theorem eq_zero_of_dense {H : Type*}
[NormedAddCommGroup H] [InnerProductSpace ℂ H]
[CompleteSpace H]
    (Q : H →L[ℂ] H) (Ω : H) (D : Set H) (hD : ((ℂ ∙
Ω)ᗮ : Set H) ⊆ closure D)
    (hQD : ∀ ψ ∈ D, Q ψ = 0) (hQΩ : Q Ω = 0) : Q = 0
:= by
  -- Q agrees with 0 on D, hence on closure D, by continuity.
  have hEqD : Set.EqOn Q (0 : H →L[ℂ] H) D := by
    intro ψ hψ
    simp [hQD ψ hψ]
  have hEqCl : Set.EqOn Q (0 : H →L[ℂ] H) (closure D) :=
    Set.EqOn.closure hEqD Q.continuous (continuous_const)
  -- In particular Q vanishes on the orthogonal complement of ℂ ∙ Ω.
  have hQorth : ∀ z ∈ ((ℂ ∙ Ω)ᗮ : Set H), Q z = 0 := by
    intro z hz
    have hz' : z ∈ closure D := hD hz
    have := hEqCl hz'
    simpa using this
  -- Decompose an arbitrary vector and use linearity.
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨y, hy, z, hz, hv⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (ℂ ∙ Ω) v
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
  -- y = a • Ω, and ha : a • Ω = y (check orientation from mem_span_singleton)
  have hQy : Q y = 0 := by
    rw [← ha]
    simp [hQΩ]
  have hQz : Q z = 0 := hQorth z hz
  rw [hv, map_add, hQy, hQz, add_zero]

/-- Measure form: diagonal measures μ ψ with `(μ
ψ).real s = ‖P ψ‖ ^ 2` for one measurable s;
if μ ψ s = 0 on D and at the vacuum, then `μ ψ s =
0` for every ψ. -/
theorem diagonal_eq_zero {H α : Type*}
[NormedAddCommGroup H] [InnerProductSpace ℂ H]
[CompleteSpace H]
    [MeasurableSpace α] (μ : H → Measure α) [∀ ψ,
IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ
ψ).real s = ‖P ψ‖ ^ 2)
    (Ω : H) (D : Set H) (hD : ((ℂ ∙ Ω)ᗮ : Set H) ⊆
closure D)
    (hμD : ∀ ψ ∈ D, μ ψ s = 0) (hμΩ : μ Ω s = 0) : ∀
ψ, μ ψ s = 0 := by
  -- Vanishing of the measure implies vanishing of its real version,
  -- hence vanishing of P, on D and at Ω.
  have hPD : ∀ ψ ∈ D, P ψ = 0 := by
    intro ψ hψ
    have hreal : (μ ψ).real s = 0 := by
      rw [hμD ψ hψ]
      simp [Measure.real]
    rw [hdiag ψ] at hreal
    have : ‖P ψ‖ = 0 := by
      have h2 : ‖P ψ‖ ^ 2 = 0 := hreal.symm
      exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h2
    exact norm_eq_zero.mp this
  have hPΩ : P Ω = 0 := by
    have hreal : (μ Ω).real s = 0 := by
      rw [hμΩ]
      simp [Measure.real]
    rw [hdiag Ω] at hreal
    have h2 : ‖P Ω‖ ^ 2 = 0 := hreal.symm
    have hnorm : ‖P Ω‖ = 0 :=
      pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h2
    exact norm_eq_zero.mp hnorm
  -- Part 1 applied to P.
  have hP0 : P = 0 := eq_zero_of_dense P Ω D hD hPD hPΩ
  -- Hence every real measure vanishes, and finiteness turns this
  -- back into vanishing of the measure itself.
  intro ψ
  have hreal : (μ ψ).real s = 0 := by
    rw [hdiag ψ, hP0]
    simp
  -- (μ ψ).real s = ((μ ψ) s).toReal
  have htoReal : ((μ ψ) s).toReal = 0 := by
    have := hreal
    rwa [Measure.real] at this
    -- fallback: Measure.real is defined as toReal of the measure
  rcases (ENNReal.toReal_eq_zero_iff.mp htoReal) with h | htop
  · exact h
  · exfalso
    exact measure_ne_top (μ ψ) s htop

end P7

#print axioms P7.eq_zero_of_dense
#print axioms P7.diagonal_eq_zero
