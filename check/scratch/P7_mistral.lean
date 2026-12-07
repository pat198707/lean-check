import Mathlib

open MeasureTheory Set Filter Complex
open scoped ContDiff Topology

namespace P7

/-- A bounded operator that kills the vacuum and a set whose closure contains the
orthogonal complement of the vacuum is zero. -/
theorem eq_zero_of_dense {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : H →L[ℂ] H) (Ω : H) (D : Set H) (hD : ((ℂ ∙ Ω)ᗮ : Set H) ⊆ closure D)
    (hQD : ∀ ψ ∈ D, Q ψ = 0) (hQΩ : Q Ω = 0) : Q = 0 := by
  have hQD0 : EqOn Q (fun _ => (0 : H)) D := fun ψ hψ => hQD ψ hψ
  have hcl : EqOn Q (fun _ => (0 : H)) (closure D) :=
    hQD0.closure Q.continuous continuous_const
  have key : ∀ v : H, Q v = 0 := by
    intro v
    obtain ⟨y, hy, z, hz, rfl⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := (ℂ ∙ Ω)) v
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hz0 : Q z = 0 := hcl z (hD hz)
    rw [map_add, map_smul, hQΩ, smul_zero, hz0, zero_add]
  exact ContinuousLinearMap.ext key

/-- From `(μ ψ).real s = ‖P ψ‖ ^ 2` for a finite family of measures:
if `μ ψ s = 0` then `P ψ = 0`. -/
private theorem apply_eq_zero_of_measure_eq_zero {H α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2)
    {ψ : H} (hμ : μ ψ s = 0) : P ψ = 0 := by
  have hreal : (μ ψ).real s = 0 := by
    rw [measureReal_eq_zero_iff (measure_ne_top (μ ψ) s)]
    exact hμ
  have h2 : ‖P ψ‖ ^ 2 = 0 := by
    rw [← hdiag ψ]
    exact hreal
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)

/-- Measure form: diagonal measures `μ ψ` with `(μ ψ).real s = ‖P ψ‖ ^ 2` for one
measurable `s`; if `μ ψ s = 0` on `D` and at the vacuum, then `μ ψ s = 0` for
every `ψ`. -/
theorem diagonal_eq_zero {H α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2)
    (Ω : H) (D : Set H) (hD : ((ℂ ∙ Ω)ᗮ : Set H) ⊆ closure D)
    (hμD : ∀ ψ ∈ D, μ ψ s = 0) (hμΩ : μ Ω s = 0) : ∀ ψ, μ ψ s = 0 := by
  have hPD : ∀ ψ ∈ D, P ψ = 0 := fun ψ hψ =>
    apply_eq_zero_of_measure_eq_zero μ P hdiag (hμD ψ hψ)
  have hPΩ : P Ω = 0 := apply_eq_zero_of_measure_eq_zero μ P hdiag hμΩ
  have hP : P = 0 := eq_zero_of_dense P Ω D hD hPD hPΩ
  intro ψ
  have hfin : μ ψ s ≠ ∞ := measure_ne_top (μ ψ) s
  have hreal : (μ ψ).real s = 0 := by
    rw [hdiag ψ, hP]
    simp
  exact (measureReal_eq_zero_iff hfin).mp hreal

end P7

#print axioms P7.eq_zero_of_dense
#print axioms P7.diagonal_eq_zero
