import Mathlib
open MeasureTheory Filter Set Complex Topology Metric
open scoped Interval

/-! R4, Meta step 1 (holomorphy part): the t-primitive
  F(w) = ∫ t in 0..1, f (w + t I) * φ t
is holomorphic on the upper half-plane when f is and φ is continuous. -/
namespace C4R4m1

theorem primitive_differentiableOn {f : ℂ → ℂ} {φ : ℝ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) (hφ : Continuous φ) :
    DifferentiableOn ℂ (fun w => ∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * φ t)
      {z : ℂ | 0 < z.im} := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hf' : ContinuousOn (deriv f) {z : ℂ | 0 < z.im} := (hf.deriv hU).continuousOn
  have him : ∀ (w : ℂ) (t : ℝ), (w + (t:ℂ) * I).im = w.im + t := by
    intro w t; simp
  intro x₀ hx₀
  have hx₀' : 0 < x₀.im := hx₀
  set ε := x₀.im / 2 with hε
  have εpos : 0 < ε := by positivity
  have hmem : ∀ w ∈ closedBall x₀ ε, ∀ t : ℝ, 0 ≤ t → w + (t:ℂ) * I ∈ {z : ℂ | 0 < z.im} := by
    intro w hw t ht
    have h1 : |(w - x₀).im| ≤ ‖w - x₀‖ := Complex.abs_im_le_norm _
    have h2 : ‖w - x₀‖ ≤ ε := by rw [← dist_eq_norm]; exact hw
    have h3 : (w - x₀).im = w.im - x₀.im := by simp
    rw [h3] at h1
    show 0 < (w + (t:ℂ) * I).im
    rw [him]
    have := (abs_le.mp (h1.trans h2)).1
    linarith
  -- compact set of shifted points
  set K : Set ℂ := (fun p : ℂ × ℝ => p.1 + (p.2:ℂ) * I) '' (closedBall x₀ ε ×ˢ Icc (0:ℝ) 1) with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall x₀ ε).prod isCompact_Icc).image (by fun_prop)
  have hKU : K ⊆ {z : ℂ | 0 < z.im} := by
    rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    exact hmem w hw t ht.1
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hf'.mono hKU)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hφ.continuousOn
  have hcontw : ∀ w ∈ closedBall x₀ ε,
      ContinuousOn (fun t : ℝ => f (w + (t:ℂ) * I) * φ t) (Icc (0:ℝ) 1) := by
    intro w hw
    refine ContinuousOn.mul ?_ hφ.continuousOn
    refine hf.continuousOn.comp (by fun_prop) ?_
    intro t ht; exact hmem w hw t ht.1
  have hsub : Ι (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0:ℝ)) (b := 1) (x₀ := x₀)
    (F := fun w t => f (w + (t:ℂ) * I) * φ t)
    (F' := fun w t => deriv f (w + (t:ℂ) * I) * φ t)
    (bound := fun _ => C * D) (closedBall_mem_nhds x₀ εpos) ?meas ?int ?meas' ?bd ?bint ?diff
  · exact (key.2.differentiableAt).differentiableWithinAt
  case meas =>
    filter_upwards [closedBall_mem_nhds x₀ εpos] with w hw
    exact ((hcontw w hw).mono hsub).aestronglyMeasurable measurableSet_uIoc
  case int =>
    exact (hcontw x₀ (mem_closedBall_self εpos.le)).intervalIntegrable_of_Icc zero_le_one
  case meas' =>
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine ContinuousOn.mul ?_ hφ.continuousOn
    refine hf'.comp (by fun_prop) ?_
    intro t ht; exact hmem x₀ (mem_closedBall_self εpos.le) t (hsub ht).1
  case bd =>
    refine Filter.Eventually.of_forall (fun t ht w hw => ?_)
    have hw' : w ∈ closedBall x₀ ε := hw
    have htI := hsub ht
    rw [norm_mul]
    have h1 : ‖deriv f (w + (t:ℂ) * I)‖ ≤ C := hC _ ⟨⟨w, t⟩, ⟨hw', htI⟩, rfl⟩
    have h2 : ‖φ t‖ ≤ D := hD t htI
    have hC0 : 0 ≤ C := (norm_nonneg _).trans h1
    exact mul_le_mul h1 h2 (norm_nonneg _) hC0
  case bint => exact intervalIntegrable_const
  case diff =>
    refine Filter.Eventually.of_forall (fun t ht w hw => ?_)
    have hw' : w ∈ closedBall x₀ ε := hw
    have hin := hmem w hw' t (hsub ht).1
    have hd : DifferentiableAt ℂ f (w + (t:ℂ) * I) := hf.differentiableAt (hU.mem_nhds hin)
    have h1 : HasDerivAt (fun x : ℂ => x + (t:ℂ) * I) 1 w := (hasDerivAt_id w).add_const _
    have h2 := hd.hasDerivAt.comp w h1
    simpa using h2.mul_const (φ t)

/-- Step 1 (measurability part): the t-primitive of the cut function is jointly strongly measurable. -/
theorem primitive_stronglyMeasurable {f : ℝ → ℂ → ℂ} {φ : ℝ → ℂ}
    (hfm : StronglyMeasurable (Function.uncurry fun a w => {w : ℂ | 0 < w.im}.indicator (f a) w))
    (hφ : Continuous φ) :
    StronglyMeasurable (Function.uncurry fun a w =>
      ∫ t in (0:ℝ)..1, {w : ℂ | 0 < w.im}.indicator (f a) (w + (t:ℂ) * I) * φ t) := by
  set g := Function.uncurry fun a w => {w : ℂ | 0 < w.im}.indicator (f a) w with hg
  have hm : Measurable (fun q : (ℝ × ℂ) × ℝ => (q.1.1, q.1.2 + (q.2:ℂ) * I)) := by fun_prop
  have h1 : StronglyMeasurable (fun q : (ℝ × ℂ) × ℝ => g (q.1.1, q.1.2 + (q.2:ℂ) * I) * φ q.2) :=
    (hfm.comp_measurable hm).mul (hφ.stronglyMeasurable.comp_measurable measurable_snd)
  have h2 := h1.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) 1))
  have h3 : (Function.uncurry fun a w =>
      ∫ t in (0:ℝ)..1, {w : ℂ | 0 < w.im}.indicator (f a) (w + (t:ℂ) * I) * φ t) =
      fun x : ℝ × ℂ => ∫ t in Ioc (0:ℝ) 1, g (x.1, x.2 + (t:ℂ) * I) * φ t := by
    funext x
    obtain ⟨a, w⟩ := x
    simp only [Function.uncurry_apply_pair, hg, intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  rw [h3]; exact h2

end C4R4m1

#print axioms C4R4m1.primitive_differentiableOn
#print axioms C4R4m1.primitive_stronglyMeasurable
