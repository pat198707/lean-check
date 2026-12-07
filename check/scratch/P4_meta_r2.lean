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
  exact MeasureTheory.integral_map ht.aemeasurable
    ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).aestronglyMeasurable)

/-- Vacuum-atom version of the Laplace support lemma:
if the Laplace transform minus the atom at 0 decays
like K e^{-m r}, then ν gives no
mass to (0, m). -/
theorem measure_Ioo_eq_zero_of_atom {ν : Measure ℝ}
[IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E))
∂ν - ν.real {0}| ≤ K * Real.exp (-(m * r))) :
    ν (Ioo 0 m) = 0 := by
  -- The restricted measure ν.restrict (Ioi 0) is finite.
  haveI : IsFiniteMeasure (ν.restrict (Ioi 0)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply' (measurableSet_Ioi (0 : ℝ)), Set.univ_inter]
    exact measure_lt_top _ _
  -- It gives no mass to Iio 0, since it is dominated by ν there.
  have h0' : (ν.restrict (Ioi 0)) (Iio 0) = 0 := by
    rw [Measure.restrict_apply (measurableSet_Iio (0 : ℝ))]
    exact measure_mono_null Set.inter_subset_left h0
  -- The key estimate for the restricted measure.
  have hkey : ∀ r : ℝ, 0 ≤ r →
      ∫ E, Real.exp (-(r * E)) ∂(ν.restrict (Ioi 0)) ≤ K * Real.exp (-(m * r)) := by
    intro r hr
    -- Integrability for both measures.
    have hintν : Integrable (fun E => Real.exp (-(r * E))) ν :=
      B1.integrable_exp_neg_mul h0 hr
    -- Disjointness and the union decomposition of Iic 0.
    have hdisj : Disjoint (Iio (0 : ℝ)) ({0} : Set ℝ) := by
      rw [Set.disjoint_left]
      intro x hx hx0
      rw [Set.mem_singleton_iff] at hx0
      rw [hx0] at hx
      simp only [Set.mem_Iio] at hx
      exact lt_irrefl 0 hx
    have hunion : Iio (0 : ℝ) ∪ ({0} : Set ℝ) = Iic 0 := by
      ext x
      simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Iic]
      constructor
      · rintro (h | rfl)
        · exact le_of_lt h
        · exact le_refl 0
      · intro h
        rcases lt_or_eq_of_le h with h | h
        · exact Or.inl h
        · exact Or.inr h
    -- The integral over Iic 0 is exactly the atom.
    have hIic : ∫ E in Iic (0 : ℝ), Real.exp (-(r * E)) ∂ν = ν.real {0} := by
      rw [← hunion]
      rw [MeasureTheory.setIntegral_union hdisj (measurableSet_singleton (0 : ℝ))
        hintν.integrableOn hintν.integrableOn]
      rw [MeasureTheory.setIntegral_eq_zero_of_measure_zero h0, zero_add]
      rw [MeasureTheory.setIntegral_singleton hintν.integrableOn]
      simp [measureReal_def]
    -- Splitting off Ioi 0 from the whole integral.
    have hsplit : ∫ E, Real.exp (-(r * E)) ∂ν
        = ν.real {0} + ∫ E in Ioi (0 : ℝ), Real.exp (-(r * E)) ∂ν := by
      rw [MeasureTheory.integral_add_compl (measurableSet_Ioi (0 : ℝ)) hintν, compl_Ioi, hIic]
      exact add_comm _ _
    -- Hence the restricted integral is the difference, bounded by the hypothesis.
    have heq : ∫ E in Ioi (0 : ℝ), Real.exp (-(r * E)) ∂ν
        = ∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0} := by
      linarith [hsplit]
    calc ∫ E in Ioi (0 : ℝ), Real.exp (-(r * E)) ∂ν
        = ∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0} := heq
      _ ≤ |∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0}| := le_abs_self _
      _ ≤ K * Real.exp (-(m * r)) := hK r hr
  -- Apply the already-proved lemma to the restricted measure.
  have hvan : (ν.restrict (Ioi 0)) (Ioo 0 m) = 0 :=
    B1.measure_Ioo_eq_zero h0' hkey
  rw [Measure.restrict_apply' (measurableSet_Ioi (0 : ℝ))] at hvan
  rwa [Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self] at hvan

end P4

#print axioms P4.integral_exp_map
#print axioms P4.measure_Ioo_eq_zero_of_atom
