import Mathlib

/-! # C4h: holomorphy of a parametric integral from a local integrable bound (camp 3, pure Mathlib)

If `z ↦ F z a` is complex differentiable on a disc `ball z₀ (2 r)` for almost every parameter `a`,
every `F z` is a.e. strongly measurable, and `‖F z a‖ ≤ bound a` on that disc with `bound` integrable,
then `z ↦ ∫ F z a ∂μ` is complex differentiable at `z₀`. No bound on the derivative is assumed:
Cauchy's estimate on discs of radius `r / 2` turns the bound on `F` into one on `∂F/∂z`, and the
derivative is a.e. strongly measurable as a pointwise limit of difference quotients.
This is the step used to show that a spatially smeared boundary-value continuation is holomorphic. -/

open MeasureTheory Metric Filter Topology

namespace C4h

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Cauchy estimate on a sub-disc: a bound on `‖f‖` over `ball z₀ (2 r)` bounds `‖f'‖` on `ball z₀ r`. -/
theorem norm_deriv_le_of_bound {f : ℂ → ℂ} {z₀ : ℂ} {r C : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball z₀ (2 * r))) (hC : ∀ z ∈ ball z₀ (2 * r), ‖f z‖ ≤ C)
    {x : ℂ} (hx : x ∈ ball z₀ r) : ‖deriv f x‖ ≤ C / (r / 2) := by
  have hρ : (0 : ℝ) < r / 2 := by positivity
  have hsub : closedBall x (r / 2) ⊆ ball z₀ (2 * r) := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball] at hx ⊢
    calc dist z z₀ ≤ dist z x + dist x z₀ := dist_triangle _ _ _
      _ < 2 * r := by linarith
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ (hf.diffContOnCl_ball hsub) ?_
  intro z hz
  exact hC z (hsub (sphere_subset_closedBall hz))

/-- The derivative of `z ↦ F z a` at `z₀` is a.e. strongly measurable in `a`. -/
theorem aestronglyMeasurable_deriv {F : ℂ → α → ℂ} {z₀ : ℂ}
    (hF_meas : ∀ z, AEStronglyMeasurable (F z) μ)
    (hdiff : ∀ᵐ a ∂μ, DifferentiableAt ℂ (F · a) z₀) :
    AEStronglyMeasurable (fun a => deriv (F · a) z₀) μ := by
  set h : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) with hh
  have hne : ∀ n, h n ≠ 0 := fun n => by
    simp only [hh, one_div, ne_eq, inv_eq_zero]
    exact_mod_cast Nat.succ_ne_zero n
  have hlim : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hne⟩
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun n a => (h n)⁻¹ • (F (z₀ + h n) a - F z₀ a)) (fun n => ?_) ?_
  · exact ((hF_meas _).sub (hF_meas _)).const_smul _
  · filter_upwards [hdiff] with a ha
    exact (hasDerivAt_iff_tendsto_slope_zero.1 ha.hasDerivAt).comp hlim

/-- **Main lemma.** Local integrable domination on a disc ⇒ the parametric integral is complex
differentiable at the centre. -/
theorem differentiableAt_integral {F : ℂ → α → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {bound : α → ℝ} (hF_meas : ∀ z, AEStronglyMeasurable (F z) μ)
    (hdiff : ∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) (ball z₀ (2 * r)))
    (hbound : ∀ᵐ a ∂μ, ∀ z ∈ ball z₀ (2 * r), ‖F z a‖ ≤ bound a)
    (hbint : Integrable bound μ) :
    DifferentiableAt ℂ (fun z => ∫ a, F z a ∂μ) z₀ := by
  have hr2 : r < 2 * r := by linarith
  have hz₀ : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hz₀' : z₀ ∈ ball z₀ (2 * r) := mem_ball_self (by linarith)
  have hF_int : Integrable (F z₀) μ :=
    hbint.mono' (hF_meas z₀) (hbound.mono fun a ha => ha z₀ hz₀')
  have hdiff0 : ∀ᵐ a ∂μ, DifferentiableAt ℂ (F · a) z₀ :=
    hdiff.mono fun a ha => ha.differentiableAt (isOpen_ball.mem_nhds hz₀')
  have hF'_meas := aestronglyMeasurable_deriv hF_meas hdiff0
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := fun x a => deriv (F · a) x) (x₀ := z₀) (s := ball z₀ r)
    (bound := fun a => bound a / (r / 2))
    (isOpen_ball.mem_nhds hz₀) (Eventually.of_forall fun z => hF_meas z) hF_int hF'_meas
    (by
      filter_upwards [hdiff, hbound] with a ha hb x hx
      exact norm_deriv_le_of_bound hr ha hb hx)
    (hbint.div_const _)
    (by
      filter_upwards [hdiff] with a ha x hx
      have hx' : x ∈ ball z₀ (2 * r) := ball_subset_ball hr2.le hx
      exact (ha.differentiableAt (isOpen_ball.mem_nhds hx')).hasDerivAt)
  exact key.2.differentiableAt

/-- Corollary on an open set: domination on a disc around every point ⇒ `DifferentiableOn`. -/
theorem differentiableOn_integral {F : ℂ → α → ℂ} {U : Set ℂ}
    (hF_meas : ∀ z, AEStronglyMeasurable (F z) μ)
    (hloc : ∀ z₀ ∈ U, ∃ r > 0, ∃ bound : α → ℝ, Integrable bound μ ∧
      (∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) (ball z₀ (2 * r))) ∧
      ∀ᵐ a ∂μ, ∀ z ∈ ball z₀ (2 * r), ‖F z a‖ ≤ bound a) :
    DifferentiableOn ℂ (fun z => ∫ a, F z a ∂μ) U := by
  intro z₀ hz₀
  obtain ⟨r, hr, bound, hbint, hdiff, hbound⟩ := hloc z₀ hz₀
  exact (differentiableAt_integral hr hF_meas hdiff hbound hbint).differentiableWithinAt

end C4h

#print axioms C4h.norm_deriv_le_of_bound
#print axioms C4h.aestronglyMeasurable_deriv
#print axioms C4h.differentiableAt_integral
#print axioms C4h.differentiableOn_integral
