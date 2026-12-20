import Mathlib
/-! # C4zg: integrability of a product test against a locally L¹ kernel (camp 3, pure Mathlib)

Let `Φ x y` be a kernel on `X × Y` such that, for every `x` in a finite-measure set `K`, `Φ x` is integrable on a
measurable set `B` with `∫_B ‖Φ x‖ ≤ C` (one constant for all `x ∈ K`). If `t` is bounded and vanishes off `K`, `g`
is bounded and vanishes off `B`, and the product integrand is a.e.-strongly measurable, then
`Φ x y · (t x · g y)` is integrable on `X × Y`. For the two-point integrand at a fixed imaginary shift, `X` carries
the times, `Y` the spatial points, and the bound comes from a local L¹ bound on the continuation. -/

open MeasureTheory Set

namespace C4zg

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- Pointwise domination of the inner integrand by the cut-off kernel norm. -/
lemma norm_le_indicator {Φ : X → Y → ℂ} {t : X → ℂ} {g : Y → ℂ} {B : Set Y} {Ct Cg : ℝ}
    (hCt : 0 ≤ Ct) (ht : ∀ x, ‖t x‖ ≤ Ct) (hg : ∀ y, ‖g y‖ ≤ Cg)
    (hgB : ∀ y, y ∉ B → g y = 0) (x : X) (y : Y) :
    ‖Φ x y * (t x * g y)‖ ≤ B.indicator (fun y => Ct * Cg * ‖Φ x y‖) y := by
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy, norm_mul, norm_mul]
    have h1 : ‖t x‖ * ‖g y‖ ≤ Ct * Cg := mul_le_mul (ht x) (hg y) (norm_nonneg _) hCt
    calc ‖Φ x y‖ * (‖t x‖ * ‖g y‖) ≤ ‖Φ x y‖ * (Ct * Cg) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = Ct * Cg * ‖Φ x y‖ := by ring
  · rw [Set.indicator_of_notMem hy, hgB y hy]
    simp

/-- **Integrability of `Φ x y · (t x · g y)` from a uniform local L¹ bound on `Φ`.** -/
theorem integrable_prod_of_local_bound [SFinite ν] {Φ : X → Y → ℂ} {t : X → ℂ} {g : Y → ℂ}
    {K : Set X} {B : Set Y} {Ct Cg C : ℝ} (hK : μ K ≠ ⊤) (hKm : MeasurableSet K) (hB : MeasurableSet B)
    (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ x, ‖t x‖ ≤ Ct) (htK : ∀ x, x ∉ K → t x = 0)
    (hg : ∀ y, ‖g y‖ ≤ Cg) (hgB : ∀ y, y ∉ B → g y = 0)
    (hΦ : ∀ x ∈ K, IntegrableOn (Φ x) B ν ∧ ∫ y in B, ‖Φ x y‖ ∂ν ≤ C)
    (hm : AEStronglyMeasurable (fun p : X × Y => Φ p.1 p.2 * (t p.1 * g p.2)) (μ.prod ν)) :
    Integrable (fun p : X × Y => Φ p.1 p.2 * (t p.1 * g p.2)) (μ.prod ν) := by
  have hdom : ∀ x ∈ K, Integrable (B.indicator (fun y => Ct * Cg * ‖Φ x y‖)) ν := fun x hx =>
    (integrable_indicator_iff hB).2 (Integrable.const_mul (Integrable.norm (hΦ x hx).1) (Ct * Cg))
  have hzero : ∀ x, x ∉ K → (fun y => Φ x y * (t x * g y)) = fun _ => (0 : ℂ) := fun x hx => by
    funext y
    simp [htK x hx]
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [hm.prodMk_left] with x hx
    by_cases hxK : x ∈ K
    · exact (hdom x hxK).mono' hx (ae_of_all _ fun y => norm_le_indicator hCt ht hg hgB x y)
    · have h0 : Integrable (fun y => Φ x y * (t x * g y)) ν := by
        rw [hzero x hxK]
        exact integrable_zero _ _ _
      exact h0
  · refine Integrable.mono' (g := K.indicator (fun _ => Ct * Cg * C)) ?_ hm.norm.integral_prod_right' ?_
    · exact (integrable_indicator_iff hKm).2 (integrableOn_const hK)
    · refine ae_of_all _ fun x => ?_
      show ‖∫ y, ‖Φ x y * (t x * g y)‖ ∂ν‖ ≤ K.indicator (fun _ => Ct * Cg * C) x
      rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
        calc ∫ y, ‖Φ x y * (t x * g y)‖ ∂ν
            ≤ ∫ y, B.indicator (fun y => Ct * Cg * ‖Φ x y‖) y ∂ν :=
              integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) (hdom x hxK)
                (ae_of_all _ fun y => norm_le_indicator hCt ht hg hgB x y)
          _ = Ct * Cg * ∫ y in B, ‖Φ x y‖ ∂ν := by
              rw [integral_indicator hB, integral_const_mul]
          _ ≤ Ct * Cg * C := mul_le_mul_of_nonneg_left (hΦ x hxK).2 (mul_nonneg hCt hCg)
      · rw [Set.indicator_of_notMem hxK]
        simp [htK x hxK]

end C4zg

#print axioms C4zg.integrable_prod_of_local_bound
