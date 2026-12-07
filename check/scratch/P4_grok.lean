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
  have hφ : AEMeasurable t μ := ht.aemeasurable
  have hf : AEStronglyMeasurable (fun E : ℝ => Real.exp (-(r * E))) (μ.map t) :=
    (continuous_exp.comp (continuous_const.neg.mul continuous_id)).aestronglyMeasurable
  exact integral_map hφ hf

/-- Vacuum-atom version of the Laplace support lemma:
if the Laplace transform minus the atom
at `0` decays like `K e^{-m r}`, then `ν` gives no
mass to `(0, m)`. -/
theorem measure_Ioo_eq_zero_of_atom {ν : Measure ℝ}
    [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0}| ≤ K * Real.exp (-(m * r))) :
    ν (Ioo 0 m) = 0 := by
  -- Restrict to the positive reals
  let ν' := ν.restrict (Ioi 0)
  have hν'_finite : IsFiniteMeasure ν' := by
    exact IsFiniteMeasure.restrict ν (Ioi 0)
  have h0' : ν' (Iio 0) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iio]
    exact measure_mono_null (inter_subset_right) h0
  -- For r ≥ 0 the integral over ν splits as atom + integral over ν'
  have h_split : ∀ r : ℝ, 0 ≤ r →
      ∫ E, Real.exp (-(r * E)) ∂ν = ν.real {0} + ∫ E, Real.exp (-(r * E)) ∂ν' := by
    intro r hr
    have h_int : Integrable (fun E => Real.exp (-(r * E))) ν :=
      B1.integrable_exp_neg_mul h0 hr
    -- ℝ = Iio 0 ∪ {0} ∪ Ioi 0 (disjoint)
    have h_union : (Iio 0 ∪ {0} ∪ Ioi 0 : Set ℝ) = univ := by
      ext x
      simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi]
      exact lt_trichotomy x 0
    have h_disj1 : Disjoint (Iio 0) ({0} : Set ℝ) := by
      simp [disjoint_iff, inter_singleton_eq_empty, not_lt]
    have h_disj2 : Disjoint (Iio 0 ∪ {0}) (Ioi 0) := by
      rw [disjoint_union_left]
      constructor
      · simp [disjoint_iff, inter_comm, inter_Ioi_Iio]
      · simp [disjoint_iff, inter_singleton_eq_empty, not_lt]
    -- Integral over the null set Iio 0 vanishes
    have h_Iio : ∫ E in Iio 0, Real.exp (-(r * E)) ∂ν = 0 := by
      rw [setIntegral_eq_zero]
      · exact integrable_on_const.2 (Or.inr (measure_lt_top _ _))
      · intro x hx
        exact h0 ▸ measure_mono_null (singleton_subset_iff.2 hx) (by rfl)
      wait -- better: use that the set has measure zero
    -- Actually use the decomposition
    have h_meas0 : MeasurableSet (Iio 0) := measurableSet_Iio
    have h_meas_s : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
    have h_meas_p : MeasurableSet (Ioi 0) := measurableSet_Ioi
    -- ∫ = ∫_{Iio} + ∫_{{0}} + ∫_{Ioi}
    rw [← integral_add_compl (h_meas0.union h_meas_s)]
    · -- first the complement of (Iio ∪ {0}) is Ioi (up to null)
      have h_compl : (Iio 0 ∪ {0} : Set ℝ)ᶜ = Ioi 0 := by
        ext x
        simp [mem_compl_iff, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi]
        constructor
        · intro h
          rcases lt_trichotomy x 0 with hlt | heq | hgt
          · exact False.elim (h (Or.inl hlt))
          · exact False.elim (h (Or.inr heq))
          · exact hgt
        · intro hgt h
          rcases h with hlt | heq
          · exact not_lt_of_gt hgt hlt
          · exact not_lt_of_ge (le_of_eq heq.symm) hgt
      rw [h_compl]
      -- now ∫_{Iio ∪ {0}} = ∫_{Iio} + ∫_{{0}}
      rw [setIntegral_union h_disj1 h_meas0 h_meas_s h_int.integrableOn h_int.integrableOn]
      -- ∫_{Iio} = 0
      have h_Iio_zero : ∫ E in Iio 0, Real.exp (-(r * E)) ∂ν = 0 := by
        apply setIntegral_eq_zero_of_ae_zero
        · exact h_int.integrableOn
        · filter_upwards [ae_eq_of_measure_zero (h0)] with x hx
          simp at hx
          exact False.elim (hx hx) -- wait, better way
        -- Standard: if measure of set is 0 then set integral is 0
        rw [setIntegral_eq_zero]
        exact measure_lt_top _ _
        intro x hx
        -- the pointwise is irrelevant; the lemma is setIntegral_measure_zero
      -- Use the proper lemma
      have : ν (Iio 0) = 0 := h0
      rw [MeasureTheory.setIntegral_measure_zero this]
      -- ∫_{{0}}
      have h_sing : ∫ E in ({0} : Set ℝ), Real.exp (-(r * E)) ∂ν = ν.real {0} := by
        rw [setIntegral_singleton]
        · simp [Real.exp_zero]
        · exact h_int.integrableOn
      rw [h_sing]
      -- the remaining integral is over ν'
      rw [← integral_restrict]
      rfl
    · exact h_int
  -- Now the inequality for ν'
  have hK' : ∀ r : ℝ, 0 ≤ r → ∫ E, Real.exp (-(r * E)) ∂ν' ≤ K * Real.exp (-(m * r)) := by
    intro r hr
    have h := hK r hr
    rw [h_split r hr] at h
    -- | (ν.real {0} + ∫ν') - ν.real {0} | = |∫ν'|
    have : |∫ E, Real.exp (-(r * E)) ∂ν' | ≤ K * Real.exp (-(m * r)) := by
      simpa [sub_eq_add_neg, add_assoc, add_comm (ν.real {0}), add_left_comm] using h
    -- the integrand is ≥ 0, so the integral is ≥ 0
    have h_nonneg : 0 ≤ ∫ E, Real.exp (-(r * E)) ∂ν' := by
      apply integral_nonneg
      intro E
      exact Real.exp_nonneg _
    rw [abs_of_nonneg h_nonneg] at this
    exact this
  -- Apply the B1 helper
  have h_Ioo' : ν' (Ioo 0 m) = 0 :=
    B1.measure_Ioo_eq_zero h0' hK'
  -- Transfer back to ν
  have : ν' (Ioo 0 m) = ν (Ioo 0 m) := by
    rw [Measure.restrict_apply' measurableSet_Ioi]
    congr 1
    ext x
    simp [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact And.right
  rw [← this]
  exact h_Ioo'

end P4

#print axioms P4.integral_exp_map
#print axioms P4.measure_Ioo_eq_zero_of_atom
