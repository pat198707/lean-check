import Mathlib
/-!
# B1: Laplace support lemma (camp 3, pure Mathlib)

A finite measure on ℝ carried by `[0, ∞)` whose Laplace transform decays like `K·e^{-m r}`
gives zero mass to `[0, m)` (atom at 0 included); `measure_Ioo_eq_zero` is the `(0, m)` form.
Proof: Chernoff-type bound `e^{-r a} μ([0, a]) ≤ K e^{-m r}` for `a < m`, then `r → ∞` and `a ↑ m`.
-/
open Filter Topology MeasureTheory Set

namespace B1

theorem integrable_exp_neg_mul {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0)
    {r : ℝ} (hr : 0 ≤ r) : Integrable (fun E => Real.exp (-(r * E))) μ := by
  have hae : ∀ᵐ E ∂μ, 0 ≤ E := by
    rw [ae_iff]
    refine measure_mono_null (fun E hE => ?_) h0
    exact not_le.mp hE
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (by fun_prop : Continuous fun E : ℝ => Real.exp (-(r * E))).aestronglyMeasurable ?_
  filter_upwards [hae] with E hE
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hE))

theorem measure_Icc_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → ∫ E, Real.exp (-(r * E)) ∂μ ≤ K * Real.exp (-(m * r)))
    {a : ℝ} (ha : a < m) : μ (Icc 0 a) = 0 := by
  set x := μ.real (Icc 0 a) with hx
  have key : ∀ r : ℝ, 0 ≤ r → Real.exp (-(r * a)) * x ≤ K * Real.exp (-(m * r)) := by
    intro r hr
    calc Real.exp (-(r * a)) * x ≤ ∫ E in Icc 0 a, Real.exp (-(r * E)) ∂μ :=
          setIntegral_ge_of_const_le_real measurableSet_Icc (measure_ne_top _ _)
            (fun E hE => Real.exp_le_exp.mpr (by
              have := mul_le_mul_of_nonneg_left hE.2 hr
              linarith))
            (integrable_exp_neg_mul h0 hr).integrableOn
      _ ≤ ∫ E, Real.exp (-(r * E)) ∂μ :=
          setIntegral_le_integral (integrable_exp_neg_mul h0 hr)
            (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      _ ≤ K * Real.exp (-(m * r)) := hK r hr
  have key' : ∀ r : ℝ, 0 ≤ r → x ≤ K * Real.exp (-((m - a) * r)) := by
    intro r hr
    have he : Real.exp (-(m * r)) = Real.exp (-((m - a) * r)) * Real.exp (-(r * a)) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-(r * a)) * x ≤ Real.exp (-(r * a)) * (K * Real.exp (-((m - a) * r))) :=
      calc Real.exp (-(r * a)) * x ≤ K * Real.exp (-(m * r)) := key r hr
        _ = Real.exp (-(r * a)) * (K * Real.exp (-((m - a) * r))) := by rw [he]; ring
    exact le_of_mul_le_mul_left h2 (Real.exp_pos _)
  have ht : Tendsto (fun r : ℝ => K * Real.exp (-((m - a) * r))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun r : ℝ => (m - a) * r) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul K
    simpa [Function.comp_def] using this
  have hx0 : x ≤ 0 := ge_of_tendsto ht (eventually_atTop.2 ⟨0, fun r hr => key' r hr⟩)
  have hxe : x = 0 := le_antisymm hx0 measureReal_nonneg
  exact (measureReal_eq_zero_iff).mp hxe

/-- **B1.** Laplace support lemma (strong form, atom at 0 included). -/
theorem measure_Ico_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → ∫ E, Real.exp (-(r * E)) ∂μ ≤ K * Real.exp (-(m * r))) :
    μ (Ico 0 m) = 0 := by
  have hU : Ico 0 m ⊆ ⋃ n : ℕ, Icc 0 (m - 1 / ((n : ℝ) + 1)) := by
    intro E hE
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (sub_pos.mpr hE.2)
    exact mem_iUnion.2 ⟨n, hE.1, by linarith⟩
  refine measure_mono_null hU (measure_iUnion_null fun n => ?_)
  refine measure_Icc_eq_zero h0 hK ?_
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  linarith

/-- The form used for the mass gap: no spectral mass in `(0, m)`. -/
theorem measure_Ioo_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → ∫ E, Real.exp (-(r * E)) ∂μ ≤ K * Real.exp (-(m * r))) :
    μ (Ioo 0 m) = 0 :=
  measure_mono_null Ioo_subset_Ico_self (measure_Ico_eq_zero h0 hK)

end B1

#print axioms B1.measure_Ico_eq_zero
#print axioms B1.measure_Ioo_eq_zero

open MeasureTheory Set Filter Complex
open scoped ContDiff Topology

namespace P4

/-- Laplace transform of a push-forward (warm-up). -/
theorem integral_exp_map {X : Type*} [MeasurableSpace X] (μ : Measure X) {t : X → ℝ} (ht : Measurable t)
    (r : ℝ) : ∫ E, Real.exp (-(r * E)) ∂(μ.map t) = ∫ x, Real.exp (-(r * t x)) ∂μ := by
  refine integral_map ht.aemeasurable ?_
  exact (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).aestronglyMeasurable

/-- Vacuum-atom version of the Laplace support lemma:
if the Laplace transform minus the atom
at `0` decays like `K e^{-m r}`, then `ν` gives no
mass to `(0, m)`. -/
theorem measure_Ioo_eq_zero_of_atom {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0}| ≤ K * Real.exp (-(m * r))) :
    ν (Ioo 0 m) = 0 := by
  let ν' : Measure ℝ := ν.restrict (Ioi 0)
  have hν'0 : ν' (Iio 0) = 0 := by
    simp [ν', Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi_of_le le_rfl]
  have hν'K : ∀ r : ℝ, 0 ≤ r → ∫ E, Real.exp (-(r * E)) ∂ν' ≤ K * Real.exp (-(m * r)) := by
    intro r hr
    have hint : Integrable (fun E : ℝ => Real.exp (-(r * E))) ν :=
      B1.integrable_exp_neg_mul h0 hr
    have h_iio : ∫ E in Iio (0 : ℝ), Real.exp (-(r * E)) ∂ν = 0 := by
      have hrz : ν.restrict (Iio (0 : ℝ)) = 0 := Measure.restrict_eq_zero.mpr h0
      rw [← integral_zero_measure]
      exact Measure.integral_congr_ae (by simp [hrz])
    have h_zero : ∫ E in ({0} : Set ℝ), Real.exp (-(r * E)) ∂ν = ν.real {0} := by
      have h_eq : ∫ E in ({0} : Set ℝ), Real.exp (-(r * E)) ∂ν =
          ∫ _E in ({0} : Set ℝ), Real.exp (-(r * (0 : ℝ))) ∂ν := by
        refine setIntegral_congr_fun measurableSet_singleton ?_
        intro x hx
        simp at hx
        subst hx
        rfl
      rw [h_eq, setIntegral_const]
      simp [smul_eq_mul]
    have h_disj1 : Disjoint (Iio (0 : ℝ)) {0} := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp at hx1 hx2
      exact lt_irrefl (0 : ℝ) (hx2 ▸ hx1)
    have h_iic : ∫ E in Iic (0 : ℝ), Real.exp (-(r * E)) ∂ν = ν.real {0} := by
      have h_union : Iio (0 : ℝ) ∪ {0} = Iic 0 := Iio_union_singleton
      rw [← h_union, setIntegral_union h_disj1 measurableSet_singleton hint.integrableOn
        hint.integrableOn, h_iio, h_zero, zero_add]
    have h_disj2 : Disjoint (Iic (0 : ℝ)) (Ioi 0) := disjoint_Iic_Ioi
    have h_univ : ∫ E, Real.exp (-(r * E)) ∂ν = ν.real {0} + ∫ E, Real.exp (-(r * E)) ∂ν' := by
      have h_u : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
      have h_int_u : ∫ E, Real.exp (-(r * E)) ∂ν =
          ∫ E in Iic (0 : ℝ) ∪ Ioi 0, Real.exp (-(r * E)) ∂ν := by
        rw [h_u, integral_univ]
      rw [h_int_u, setIntegral_union h_disj2 measurableSet_Ioi hint.integrableOn
        hint.integrableOn, h_iic]
      rfl
    have h_diff : ∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0} = ∫ E, Real.exp (-(r * E)) ∂ν' := by
      linarith
    have h_nonneg : 0 ≤ ∫ E, Real.exp (-(r * E)) ∂ν' := by
      exact integral_nonneg fun E => Real.exp_nonneg _
    rw [← h_diff, abs_of_nonneg (by linarith)]
    exact hK r hr
  have h_ioo' : ν' (Ioo 0 m) = 0 := B1.measure_Ioo_eq_zero hν'0 hν'K
  simpa [ν', Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self] using h_ioo'

end P4

#print axioms P4.integral_exp_map
#print axioms P4.measure_Ioo_eq_zero_of_atom
