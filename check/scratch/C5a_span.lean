import Mathlib

/-! # C5a: P7 in closed-span form (camp 3a, pure Mathlib)

Camp 3a only identifies `continuation` with the Wightman continuation for n ≤ 2 insertions, so the
clustering argument (P4) reaches only one-field Euclidean vectors (n = k = 1). Those need not be dense,
so P7 (C1, dense ⇒ all) is replaced by: if the diagonal measures vanish on `s` for ψ ∈ D, they vanish
on `s` for every ψ in the closed linear span of D. Scratch file, no submission. -/

open MeasureTheory Set Filter

namespace C5a

theorem diagonal_eq_zero_iff {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2) (ψ : H) :
    μ ψ s = 0 ↔ P ψ = 0 := by
  constructor
  · intro h
    have hr : (μ ψ).real s = 0 := by
      rw [measureReal_eq_zero_iff]
      exact h
    have hn : ‖P ψ‖ ^ 2 = 0 := (hdiag ψ).symm.trans hr
    have hn0 : ‖P ψ‖ = 0 := by nlinarith [norm_nonneg (P ψ)]
    exact norm_eq_zero.mp hn0
  · intro h
    have hr : (μ ψ).real s = 0 := by
      rw [hdiag ψ, h]
      simp
    rw [measureReal_eq_zero_iff] at hr
    exact hr

/-- Closed-span form of P7: vanishing on `D` propagates to the closed linear span of `D`. -/
theorem diagonal_eq_zero_on_closedSpan {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2)
    (D : Set H) (hμD : ∀ ψ ∈ D, μ ψ s = 0) :
    ∀ ψ ∈ (Submodule.span ℂ D).topologicalClosure, μ ψ s = 0 := by
  have hspan : Submodule.span ℂ D ≤ LinearMap.ker (P : H →ₗ[ℂ] H) := by
    rw [Submodule.span_le]
    intro ψ hψ
    exact (diagonal_eq_zero_iff μ P hdiag ψ).1 (hμD ψ hψ)
  have hclosed : IsClosed ((LinearMap.ker (P : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
    P.isClosed_ker
  intro ψ hψ
  have hker : ψ ∈ LinearMap.ker (P : H →ₗ[ℂ] H) :=
    Submodule.topologicalClosure_minimal (Submodule.span ℂ D) hspan hclosed hψ
  exact (diagonal_eq_zero_iff μ P hdiag ψ).2 hker

/-- With the vacuum: D ∪ {Ω} (vacuum atom handled separately by C5's caller). -/
theorem diagonal_eq_zero_on_closedSpan_insert {H α : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2)
    (Ω : H) (D : Set H) (hμD : ∀ ψ ∈ D, μ ψ s = 0) (hμΩ : μ Ω s = 0) :
    ∀ ψ ∈ (Submodule.span ℂ (insert Ω D)).topologicalClosure, μ ψ s = 0 := by
  apply diagonal_eq_zero_on_closedSpan μ P hdiag
  intro ψ hψ
  rcases hψ with rfl | hψ
  · exact hμΩ
  · exact hμD ψ hψ

end C5a

#print axioms C5a.diagonal_eq_zero_on_closedSpan
#print axioms C5a.diagonal_eq_zero_on_closedSpan_insert
