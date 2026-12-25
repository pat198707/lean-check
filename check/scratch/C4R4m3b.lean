import Mathlib
open MeasureTheory Filter Set Complex Topology Metric
open scoped Interval

/-! R4 Meta step 3b: R (the ρ-weighted primitive, ρ = 0 on Iic δ) extends holomorphically to Im w > -δ.
  primitive_hasDerivAt copied verbatim from C4R4m2b (ACCEPTED run 51793480394). -/
namespace C4R4m3b

theorem primitive_hasDerivAt {f : ℂ → ℂ} {φ : ℝ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) (hφ : Continuous φ) :
    ∀ x₀ : ℂ, 0 < x₀.im → HasDerivAt (fun w => ∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * φ t)
      (∫ t in (0:ℝ)..1, deriv f (x₀ + (t:ℂ) * I) * φ t) x₀ := by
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
  · exact key.2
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


/-- Shift identity (step 3a). -/

theorem shift_eq {f : ℂ → ℂ} {ρ : ℝ → ℂ} {δ : ℝ} (hf : ContinuousOn f {z : ℂ | 0 < z.im})
    (hρ : Continuous ρ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hρ0 : ∀ t ≤ δ, ρ t = 0) (hρ1 : ∀ t ≥ 1, ρ t = 0) {u : ℂ} (hu : 0 < u.im) :
    (∫ t in (0:ℝ)..1, f (u - (δ:ℂ) * I + (t:ℂ) * I) * ρ t) =
      ∫ s in (0:ℝ)..1, f (u + (s:ℂ) * I) * ρ (s + δ) := by
  set g : ℝ → ℂ := fun s => f (u + ((max s 0 : ℝ):ℂ) * I) * ρ (s + δ) with hg
  have hgc : Continuous g := by
    refine Continuous.mul ?_ (hρ.comp (continuous_add_right δ))
    refine hf.comp_continuous (by fun_prop) (fun s => ?_)
    show 0 < (u + ((max s 0 : ℝ):ℂ) * I).im
    have h1 : (u + ((max s 0 : ℝ):ℂ) * I).im = u.im + max s 0 := by simp
    rw [h1]; have := le_max_right s 0; linarith
  have hgeq : ∀ s : ℝ, f (u + (s:ℂ) * I) * ρ (s + δ) = g s := by
    intro s
    simp only [hg]
    rcases le_or_gt s 0 with h | h
    · rw [hρ0 (s + δ) (by linarith), mul_zero, mul_zero]
    · rw [max_eq_left h.le]
  have e1 : (∫ t in (0:ℝ)..1, f (u - (δ:ℂ) * I + (t:ℂ) * I) * ρ t) =
      ∫ t in (0:ℝ)..1, g (t - δ) := by
    apply intervalIntegral.integral_congr
    intro t _
    have : u - (δ:ℂ) * I + (t:ℂ) * I = u + ((t - δ : ℝ):ℂ) * I := by push_cast; ring
    show f (u - (δ:ℂ) * I + (t:ℂ) * I) * ρ t = g (t - δ)
    rw [this, ← hgeq (t - δ), sub_add_cancel]
  have e2 : (∫ s in (0:ℝ)..1, f (u + (s:ℂ) * I) * ρ (s + δ)) = ∫ s in (0:ℝ)..1, g s := by
    apply intervalIntegral.integral_congr
    intro s _
    exact hgeq s
  rw [e1, e2, intervalIntegral.integral_comp_sub_right g δ]
  have hz1 : (∫ s in (0:ℝ) - δ..0, g s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℂ)), intervalIntegral.integral_const, smul_zero]
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    simp [hg, hρ0 (s + δ) (by linarith [hs.2])]
  have hz2 : (∫ s in (1:ℝ) - δ..1, g s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℂ)), intervalIntegral.integral_const, smul_zero]
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    simp [hg, hρ1 (s + δ) (by linarith [hs.1])]
  have a1 := intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable (μ := volume) ((0:ℝ) - δ) 0)
    (hgc.intervalIntegrable (μ := volume) 0 (1 - δ))
  have a2 := intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable (μ := volume) (0:ℝ) (1 - δ))
    (hgc.intervalIntegrable (μ := volume) (1 - δ) 1)
  rw [hz1, zero_add] at a1
  rw [hz2, add_zero] at a2
  rw [← a1, a2]

theorem R_ext {f : ℂ → ℂ} {ρ : ℝ → ℂ} {δ : ℝ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hρ : Continuous ρ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hρ0 : ∀ t ≤ δ, ρ t = 0) (hρ1 : ∀ t ≥ 1, ρ t = 0) :
    DifferentiableOn ℂ (fun w => ∫ s in (0:ℝ)..1, f (w + (δ:ℂ) * I + (s:ℂ) * I) * ρ (s + δ))
        {z : ℂ | -δ < z.im} ∧
      ∀ w : ℂ, 0 < w.im → (∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * ρ t) =
        ∫ s in (0:ℝ)..1, f (w + (δ:ℂ) * I + (s:ℂ) * I) * ρ (s + δ) := by
  have him : ∀ w : ℂ, (w + (δ:ℂ) * I).im = w.im + δ := by intro w; simp
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hw' : -δ < w.im := hw
    have hu : 0 < (w + (δ:ℂ) * I).im := by rw [him]; linarith
    have h := primitive_hasDerivAt hf (hρ.comp (continuous_add_right δ)) (w + (δ:ℂ) * I) hu
    have hg : DifferentiableAt ℂ (fun x : ℂ => x + (δ:ℂ) * I) w := by fun_prop
    exact (h.differentiableAt.comp w hg).differentiableWithinAt
  · have hu : 0 < (w + (δ:ℂ) * I).im := by rw [him]; linarith
    have := shift_eq hf.continuousOn hρ hδ hδ1 hρ0 hρ1 hu
    simpa only [add_sub_cancel_right] using this

end C4R4m3b

#print axioms C4R4m3b.shift_eq
#print axioms C4R4m3b.R_ext
