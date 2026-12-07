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
    (Q : H →L[ℂ] H) (Ω : H) (D : Set H) (hD : ((ℂ ∙ Ω)ᗮ : Set H) ⊆ closure D)
    (hQD : ∀ ψ ∈ D, Q ψ = 0) (hQΩ : Q Ω = 0) : Q = 0 := by
  -- Q vanishes on D, and both Q and the zero map are continuous,
  -- so Q vanishes on closure D (hence on (ℂ ∙ Ω)ᗮ).
  have hQ_on_orth : ∀ z ∈ ((ℂ ∙ Ω)ᗮ : Set H), Q z = 0 := by
    intro z hz
    have hz_cl : z ∈ closure D := hD hz
    have hEqOn : EqOn Q (0 : H →L[ℂ] H) D := fun ψ hψ => by
      simp [hQD ψ hψ]
    have hEqOn_cl : EqOn Q (0 : H →L[ℂ] H) (closure D) :=
      Set.EqOn.closure hEqOn Q.continuous continuous_const
    exact hEqOn_cl hz_cl
  -- For an arbitrary vector v, decompose v = y + z with y ∈ ℂ ∙ Ω and z ∈ (ℂ ∙ Ω)ᗮ.
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨y, hy, z, hz, hv⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := ℂ ∙ Ω) v
  -- y is a multiple of Ω, so Q y = 0 by hQΩ; Q z = 0 by the previous step.
  have hy' : ∃ a : ℂ, a • Ω = y := (Submodule.mem_span_singleton.mp hy)
  obtain ⟨a, rfl⟩ := hy'
  have hQy : Q (a • Ω) = 0 := by
    rw [map_smul]
    simp [hQΩ]
  have hQz : Q z = 0 := hQ_on_orth z hz
  -- Therefore Q v = 0.
  calc
    Q v = Q (a • Ω + z) := by rw [hv]
    _ = Q (a • Ω) + Q z := by rw [map_add]
    _ = 0 + 0 := by rw [hQy, hQz]
    _ = 0 := by simp

/-- Measure form: diagonal measures `μ ψ` with `(μ
ψ).real s = ‖P ψ‖ ^ 2` for one measurable `s`;
if `μ ψ s = 0` on `D` and at the vacuum, then `μ ψ s =
0` for every `ψ`. -/
theorem diagonal_eq_zero {H α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2)
    (Ω : H) (D : Set H) (hD : ((ℂ ∙ Ω)ᗮ : Set H) ⊆ closure D)
    (hμD : ∀ ψ ∈ D, μ ψ s = 0) (hμΩ : μ Ω s = 0) : ∀ ψ, μ ψ s = 0 := by
  -- First show that P vanishes on D ∪ {Ω}, hence P = 0 by the previous theorem.
  have hPD : ∀ ψ ∈ D, P ψ = 0 := by
    intro ψ hψ
    have hμ : μ ψ s = 0 := hμD ψ hψ
    have hreal : (μ ψ).real s = 0 := by
      rw [measureReal_eq_zero_iff]
      · exact hμ
      · exact measure_ne_top _ _
    have hnorm : ‖P ψ‖ ^ 2 = 0 := by
      rw [← hdiag ψ, hreal]
    have hP : ‖P ψ‖ = 0 := by
      simpa [sq_eq_zero_iff] using hnorm
    exact norm_eq_zero.mp hP
  have hPΩ : P Ω = 0 := by
    have hμ : μ Ω s = 0 := hμΩ
    have hreal : (μ Ω).real s = 0 := by
      rw [measureReal_eq_zero_iff]
      · exact hμ
      · exact measure_ne_top _ _
    have hnorm : ‖P Ω‖ ^ 2 = 0 := by
      rw [← hdiag Ω, hreal]
    have hP : ‖P Ω‖ = 0 := by
      simpa [sq_eq_zero_iff] using hnorm
    exact norm_eq_zero.mp hP
  have hP0 : P = 0 := eq_zero_of_dense P Ω D hD hPD hPΩ
  -- Now for arbitrary ψ we have ‖P ψ‖ = 0, so (μ ψ).real s = 0, hence μ ψ s = 0.
  intro ψ
  have hreal : (μ ψ).real s = 0 := by
    rw [hdiag ψ, hP0]
    simp
  rw [← measureReal_eq_zero_iff]
  · exact hreal
  · exact measure_ne_top _ _

end P7

#print axioms P7.eq_zero_of_dense
#print axioms P7.diagonal_eq_zero
