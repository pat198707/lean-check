import Mathlib

open MeasureTheory Set Filter Complex
open scoped ContDiff Topology

namespace P7

/-- A bounded operator that kills the vacuum and a set whose closure contains the
orthogonal complement of the vacuum is zero. -/
theorem eq_zero_of_dense {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (Q : H →L[ℂ] H) (Ω : H) (D : Set H) (hD : ((ℂ ∙ Ω)ᗮ : Set H) ⊆ closure D)
    (hQD : ∀ ψ ∈ D, Q ψ = 0) (hQΩ : Q Ω = 0) : Q = 0 := by
  have hEqClos : Set.EqOn Q (fun _ : H => (0 : H)) (closure D) :=
    (fun ψ hψ => hQD ψ hψ).closure Q.continuous continuous_const
  have hQOrtho : ∀ z ∈ (ℂ ∙ Ω)ᗮ, Q z = 0 := fun z hz => hEqClos (hD hz)
  ext v
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := ℂ ∙ Ω) v
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp [map_add, map_smul, hQΩ, hQOrtho z hz]

/-- Measure form: diagonal measures `μ ψ` with `(μ ψ).real s = ‖P ψ‖ ^ 2` for one measurable `s`;
if `μ ψ s = 0` on `D` and at the vacuum, then `μ ψ s = 0` for every `ψ`. -/
theorem diagonal_eq_zero {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2)
    (Ω : H) (D : Set H) (hD : ((ℂ ∙ Ω)ᗮ : Set H) ⊆ closure D)
    (hμD : ∀ ψ ∈ D, μ ψ s = 0) (hμΩ : μ Ω s = 0) : ∀ ψ, μ ψ s = 0 := by
  have hP_of_zero : ∀ ψ, μ ψ s = 0 → P ψ = 0 := by
    intro ψ h0
    have hnorm_sq : ‖P ψ‖ ^ 2 = 0 := by
      rw [← hdiag ψ, measureReal_def, h0]
      simp
    exact norm_eq_zero.mp (pow_eq_zero hnorm_sq)
  have hP0 : P = 0 :=
    eq_zero_of_dense P Ω D hD (fun ψ hψ => hP_of_zero ψ (hμD ψ hψ)) (hP_of_zero Ω hμΩ)
  intro ψ
  have hreal : (μ ψ).real s = 0 := by
    rw [hdiag ψ, hP0]
    simp
  exact (measureReal_eq_zero_iff (measure_ne_top (μ ψ) s)).mp hreal

end P7

#print axioms P7.eq_zero_of_dense
#print axioms P7.diagonal_eq_zero
