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
theorem integral_exp_map {X : Type*} [MeasurableSpace X] (μ : Measure X) {t : X → ℝ}
    (ht : Measurable t) (r : ℝ) :
    ∫ E, Real.exp (-(r * E)) ∂(μ.map t) = ∫ x, Real.exp (-(r * t x)) ∂μ :=
  integral_map ht.aemeasurable
    ((by fun_prop : Measurable fun E => Real.exp (-(r * E)))).aestronglyMeasurable

/-- Vacuum-atom version of the Laplace support lemma:
if the Laplace transform minus the atom
at `0` decays like `K e^{-m r}`, then `ν` gives no
mass to `(0, m)`. -/
theorem measure_Ioo_eq_zero_of_atom {ν : Measure ℝ}
  [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {K m : ℝ}
      (hK : ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E))
      ∂ν - ν.real {0}| ≤ K * Real.exp (-(m * r))) :
      ν (Ioo 0 m) = 0 := by
  -- `ν` restricted to `(0, ∞)` is again a finite measure
  haveI hfin' : IsFiniteMeasure (ν.restrict (Ioi 0)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply measurableSet_univ, Set.univ_inter]
    exact lt_of_le_of_ne (measure_mono (subset_univ (Ioi 0))) (measure_ne_top ν univ)
  -- the restricted measure is carried by `[0, ∞)`
  have h0' : ν.restrict (Ioi 0) (Iio 0) = 0 := by
    rw [Measure.restrict_apply (measurableSet_Iio : MeasurableSet (Iio (0:ℝ))),
      show Iio (0:ℝ) ∩ Ioi 0 = (∅ : Set ℝ) by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_empty_iff_false]
        omega,
      measure_empty]
  -- the Laplace transform of `ν.restrict (Ioi 0)` obeys the same decay bound
  have hkey : ∀ r : ℝ, 0 ≤ r →
      ∫ E, Real.exp (-(r * E)) ∂(ν.restrict (Ioi 0)) ≤ K * Real.exp (-(m * r)) := by
    intro r hr
    have hint : Integrable (fun E => Real.exp (-(r * E))) ν :=
      B1.integrable_exp_neg_mul h0 hr
    -- the measure of the negative half-line part is zero
    have hr0 : ν.restrict (Iio (0:ℝ)) = 0 := by
      ext t ht
      rw [Measure.restrict_apply ht, measure_zero_apply]
      exact le_antisymm (le_trans (measure_mono Set.inter_subset_right) h0) (zero_le _)
    have hIio : ∫ x in Iio (0:ℝ), Real.exp (-(r * x)) ∂ν = 0 := by
      rw [hr0]
      exact integral_zero_measure _
    -- on `{0}` the integrand is `1`, so the integral there is `ν.real {0}`
    have h0int : ∫ x in ({0} : Set ℝ), Real.exp (-(r * x)) ∂ν = ν.real {0} := by
      have hf1 : ∀ x : ℝ, x ∈ {0} → Real.exp (-(r * x)) = (1 : ℝ) := by
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        simp
      rw [setIntegral_congr_ae (measurableSet_singleton 0) (Eventually.of_forall hf1),
        setIntegral_const, smul_eq_mul, mul_one]
    have hd1 : Disjoint (Iio (0:ℝ)) (Ici 0) :=
      disjoint_iff_forall_ne.mpr fun a ha hb =>
        ne_of_lt (lt_of_lt_of_le (Set.mem_Iio.mp ha) (Set.mem_Ici.mp hb))
    have hd2 : Disjoint ({0} : Set ℝ) (Ioi 0) :=
      disjoint_singleton_left.mpr fun h => lt_irrefl 0 (Set.mem_Ioi.mp h)
    have hIci : Ici (0:ℝ) = {0} ∪ Ioi 0 := by
      ext x
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
      omega
    -- split ℝ = `Iio 0` (null) ⊔ `{0}` (gives `ν.real {0}`) ⊔ `Ioi 0`
    have hdec : ∫ E, Real.exp (-(r * E)) ∂ν
        = ν.real {0} + ∫ x in Ioi (0:ℝ), Real.exp (-(r * x)) ∂ν :=
      calc ∫ E, Real.exp (-(r * E)) ∂ν
          = ∫ x in Iio (0:ℝ) ∪ Ici 0, Real.exp (-(r * x)) ∂ν := by
              rw [Set.Iio_union_Ici_of_le le_rfl, setIntegral_univ]
        _ = ∫ x in Iio (0:ℝ), Real.exp (-(r * x)) ∂ν
            + ∫ x in Ici 0, Real.exp (-(r * x)) ∂ν :=
              setIntegral_union hd1 measurableSet_Ici hint.integrableOn hint.integrableOn
        _ = 0 + ∫ x in Ici 0, Real.exp (-(r * x)) ∂ν := by rw [hIio]
        _ = ∫ x in Ici 0, Real.exp (-(r * x)) ∂ν := zero_add _
        _ = ∫ x in ({0} : Set ℝ) ∪ Ioi 0, Real.exp (-(r * x)) ∂ν := by rw [hIci]
        _ = ∫ x in ({0} : Set ℝ), Real.exp (-(r * x)) ∂ν
            + ∫ x in Ioi 0, Real.exp (-(r * x)) ∂ν :=
              setIntegral_union hd2 measurableSet_Ioi hint.integrableOn hint.integrableOn
        _ = ν.real {0} + ∫ x in Ioi (0:ℝ), Real.exp (-(r * x)) ∂ν := by rw [h0int]
    have h2 : ∫ x in Ioi (0:ℝ), Real.exp (-(r * x)) ∂ν ≤ K * Real.exp (-(m * r)) := by
      have h3 : ∫ x in Ioi (0:ℝ), Real.exp (-(r * x)) ∂ν
          = ∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0} := by
        rw [hdec]
        ring
      rw [h3]
      exact le_trans (le_abs_self _) (hK r hr)
    exact h2
  -- apply the B1 lemma to the restricted measure
  have hzero : ν.restrict (Ioi 0) (Ioo 0 m) = 0 := B1.measure_Ioo_eq_zero h0' hkey
  rw [Measure.restrict_apply (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) m))] at hzero
  -- `hzero : ν (Ioo 0 m ∩ Ioi 0) = 0`
  by_cases hm : 0 < m
  · rwa [Set.inter_eq_self_of_subset (fun x hx : x ∈ Ioo (0:ℝ) m => hx.1)] at hzero
  · exact measure_mono_null
      (fun x hx => Set.mem_Iio.mpr (lt_of_lt_of_le hx.2 (le_of_not_gt hm))) h0

end P4

#print axioms P4.integral_exp_map
#print axioms P4.measure_Ioo_eq_zero_of_atom
