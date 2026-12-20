import Mathlib

/-! # C5b: identify the subtracted constant with the energy-zero atom (camp 3a, pure Mathlib)

C2 (P4.measure_Ioo_eq_zero_of_atom) subtracts `ν.real {0}` from the Laplace transform. H2's clustering
bound subtracts a product of expectations `c`. If `|∫ e^{-rE} dν - c| ≤ K e^{-mr}` for all r ≥ 0 with
m > 0 and ν supported in [0, ∞), letting r → ∞ (dominated convergence) forces `c = ν.real {0}`.
So no unique-vacuum assumption is needed at this step. Scratch file, no submission. -/

open MeasureTheory Set Filter Topology

namespace C5b

theorem tendsto_laplace_atTop {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) :
    Tendsto (fun r : ℝ => ∫ E, Real.exp (-(r * E)) ∂ν) atTop (𝓝 (ν.real {0})) := by
  have hpos : ∀ᵐ E ∂ν, 0 ≤ E := by
    rw [ae_iff]
    convert h0 using 2
    ext E
    simp [not_le]
  rw [← integral_indicator_one (measurableSet_singleton (0 : ℝ))]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun r =>
      (by fun_prop : Continuous fun E : ℝ => Real.exp (-(r * E))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    filter_upwards [hpos] with E hE
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hE))
  · exact integrable_const _
  · filter_upwards [hpos] with E hE
    rcases hE.lt_or_eq with hE | hE
    · have hne : E ≠ 0 := hE.ne'
      have hind : ({0} : Set ℝ).indicator (1 : ℝ → ℝ) E = 0 := by
        simp [hne]
      rw [hind]
      have h1 : Tendsto (fun r : ℝ => -(r * E)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hE)
      exact Real.tendsto_exp_atBot.comp h1
    · subst hE
      have hind : ({0} : Set ℝ).indicator (1 : ℝ → ℝ) 0 = 1 := by simp
      rw [hind]
      simp

theorem const_eq_atom {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {K m c : ℝ}
    (hm : 0 < m)
    (hK : ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E)) ∂ν - c| ≤ K * Real.exp (-(m * r))) :
    c = ν.real {0} := by
  have hg : Tendsto (fun r : ℝ => K * Real.exp (-(m * r))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => -(m * r)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hm)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul K
    simpa [Function.comp] using h2
  have hlim : Tendsto (fun r : ℝ => ∫ E, Real.exp (-(r * E)) ∂ν) atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ hg
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [Real.norm_eq_abs]
    exact hK r hr
  exact tendsto_nhds_unique hlim (tendsto_laplace_atTop h0)

/-- Ready for C2: the bound with an arbitrary subtracted constant gives the bound with the atom. -/
theorem bound_with_atom {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {K m c : ℝ}
    (hm : 0 < m)
    (hK : ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E)) ∂ν - c| ≤ K * Real.exp (-(m * r))) :
    ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0}| ≤ K * Real.exp (-(m * r)) := by
  rw [← const_eq_atom h0 hm hK]
  exact hK

end C5b

#print axioms C5b.const_eq_atom
#print axioms C5b.bound_with_atom
