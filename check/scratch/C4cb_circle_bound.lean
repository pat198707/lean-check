import Mathlib

/-!
# A pointwise Cauchy bound on a fixed circle, and its parametric (integrable) form

For `f` holomorphic on `closedBall c R`, `ρ < R` and `w ∈ ball c ρ`:
`‖f w‖ ≤ (2π)⁻¹ * (R/(R-ρ)) * ∫ θ in 0..2π, ‖f (circleMap c R θ)‖`.
The right side does not depend on `w`, so for a family `F z s` it gives a dominating
function `bound s` on `ball c ρ` that is integrable as soon as the circle slices
`s ↦ F (circleMap c R θ) s` have a uniform L¹ bound (Tonelli). Pure Mathlib.
-/

open Complex Metric Real MeasureTheory Set

namespace C4cb

theorem norm_le_circle_bound {f : ℂ → ℂ} {c w : ℂ} {R ρ : ℝ} (hR : 0 < R) (hρR : ρ < R)
    (hd : DifferentiableOn ℂ f (closedBall c R)) (hw : w ∈ ball c ρ) :
    ‖f w‖ ≤ (2 * π)⁻¹ * (R / (R - ρ)) * ∫ θ in (0:ℝ)..2 * π, ‖f (circleMap c R θ)‖ := by
  have hw' : w ∈ ball c R := ball_subset_ball hρR.le hw
  have hRρ : 0 < R - ρ := by linarith
  have hC := hd.circleIntegral_sub_inv_smul hw'
  have hpt : ∀ θ : ℝ, ‖deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ • f (circleMap c R θ))‖
      ≤ (R / (R - ρ)) * ‖f (circleMap c R θ)‖ := by
    intro θ
    have h1 : ‖deriv (circleMap c R) θ‖ = R := by
      rw [deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one, abs_of_pos hR]
    have h2 : R - ρ ≤ ‖circleMap c R θ - w‖ := by
      have e1 : ‖circleMap c R θ - c‖ = R := by
        rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]
      have e2 : ‖w - c‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hw
      have e4 := norm_sub_norm_le (circleMap c R θ - c) (w - c)
      have e3 : circleMap c R θ - c - (w - c) = circleMap c R θ - w := by ring
      rw [e3] at e4
      linarith
    have hpos : 0 < ‖circleMap c R θ - w‖ := by linarith
    rw [norm_smul, norm_smul, h1, norm_inv]
    calc R * (‖circleMap c R θ - w‖⁻¹ * ‖f (circleMap c R θ)‖)
        = (R / ‖circleMap c R θ - w‖) * ‖f (circleMap c R θ)‖ := by ring
      _ ≤ (R / (R - ρ)) * ‖f (circleMap c R θ)‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hR.le hRρ h2) (norm_nonneg _)
  have hint : IntervalIntegrable (fun θ => ‖f (circleMap c R θ)‖) volume 0 (2 * π) := by
    have hcont : Continuous fun θ => ‖f (circleMap c R θ)‖ := by
      have hs : ContinuousOn f (sphere c R) := hd.continuousOn.mono sphere_subset_closedBall
      exact (hs.comp_continuous (continuous_circleMap c R)
        (fun θ => circleMap_mem_sphere c hR.le θ)).norm
    exact hcont.intervalIntegrable _ _
  have hmain : ‖(2 * π * I : ℂ) • f w‖ ≤
      ∫ θ in (0:ℝ)..2 * π, (R / (R - ρ)) * ‖f (circleMap c R θ)‖ := by
    rw [← hC, circleIntegral]
    exact intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Filter.Eventually.of_forall fun θ _ => hpt θ) (hint.const_mul _)
  rw [intervalIntegral.integral_const_mul, norm_smul] at hmain
  have hn : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    first
    | (rw [norm_mul, norm_I, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos])
    | simp [abs_of_pos Real.pi_pos]
  rw [hn] at hmain
  have h2pi : 0 < 2 * π := Real.two_pi_pos
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ h2pi]
  first
  | (rw [mul_comm]; exact hmain)
  | linarith
  | nlinarith [hmain]

/-- Parametric form: the circle bound is a dominating function uniform on `ball c ρ`,
integrable in `s` given joint a.e.-measurability on the circle and a uniform L¹ bound. -/
theorem circle_bound_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {F : ℂ → α → ℂ} {c : ℂ} {R C : ℝ} (K : ℝ)
    (hmeas : AEStronglyMeasurable (fun p : ℝ × α => F (circleMap c R p.1) p.2)
      ((volume.restrict (Ioc (0:ℝ) (2 * π))).prod μ))
    (hbd : ∀ θ : ℝ, Integrable (F (circleMap c R θ)) μ ∧ ∫ s, ‖F (circleMap c R θ) s‖ ∂μ ≤ C) :
    Integrable (fun s => K * ∫ θ in (0:ℝ)..2 * π, ‖F (circleMap c R θ) s‖) μ := by
  have hprod : Integrable (fun p : ℝ × α => F (circleMap c R p.1) p.2)
      ((volume.restrict (Ioc (0:ℝ) (2 * π))).prod μ) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨Filter.Eventually.of_forall fun θ => (hbd θ).1, ?_⟩
    refine Integrable.mono' (integrable_const C) hmeas.norm.integral_prod_right' ?_
    refine Filter.Eventually.of_forall fun θ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
    exact (hbd θ).2
  have h2 := ((integrable_prod_iff' hmeas).1 hprod).2
  refine (h2.const_mul K).congr (Filter.Eventually.of_forall fun s => ?_)
  simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le] <;> rfl

end C4cb

namespace C4cl

open C4cb

theorem closedBall_subset_uhp {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    closedBall w₀ (3 / 4 * w₀.im) ⊆ {w : ℂ | 0 < w.im} := by
  intro w hw
  rw [mem_closedBall, Complex.dist_eq] at hw
  have h1 : |(w - w₀).im| ≤ ‖w - w₀‖ := Complex.abs_im_le_norm _
  rw [Complex.sub_im] at h1
  have h2 := (abs_le.1 (h1.trans hw)).1
  show 0 < w.im
  linarith

/-- **`hloc` of `C4sf.differentiableOn_smeared` (verbatim conclusion shape)** from joint
holomorphy on (lower, upper) half-planes and a uniform L¹ bound on the circle slices
`|w - w₀| = (3/4) Im w₀` (plus joint a.e.-measurability there). -/
theorem hloc_of_circle {S : Type*} [MeasurableSpace S] {μs : Measure S} [SFinite μs]
    {F : ℂ → ℂ → S → S → ℂ} {g0 g1 : S → ℂ}
    (hFd : ∀ s0 s1, DifferentiableOn ℂ (fun z : ℂ × ℂ => F z.1 z.2 s0 s1)
      {z : ℂ × ℂ | z.1.im < 0 ∧ 0 < z.2.im})
    (hcirc : ∀ (a : ℝ) (w₀ : ℂ), 0 < w₀.im →
      AEStronglyMeasurable (fun p : ℝ × (S × S) =>
          F ((a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) p.1) ((a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) p.1)
            p.2.1 p.2.2 * (g0 p.2.1 * g1 p.2.2))
        ((volume.restrict (Ioc (0:ℝ) (2 * π))).prod (μs.prod μs)) ∧
      ∃ C : ℝ, ∀ θ : ℝ,
        Integrable (fun s : S × S => F ((a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ)
          ((a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ) s.1 s.2 * (g0 s.1 * g1 s.2)) (μs.prod μs) ∧
        ∫ s : S × S, ‖F ((a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ)
          ((a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ) s.1 s.2 * (g0 s.1 * g1 s.2)‖ ∂(μs.prod μs) ≤ C) :
    ∀ (a : ℝ) (w₀ : ℂ), 0 < w₀.im → ∃ bound : S × S → ℝ, Integrable bound (μs.prod μs) ∧
      ∀ s : S × S, ∀ w ∈ ball w₀ (w₀.im / 2),
        ‖F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2)‖ ≤ bound s := by
  intro a w₀ hw₀
  obtain ⟨hm, C, hC⟩ := hcirc a w₀ hw₀
  have hR : 0 < 3 / 4 * w₀.im := by linarith
  have hρR : w₀.im / 2 < 3 / 4 * w₀.im := by linarith
  let G : ℂ → S × S → ℂ := fun w s => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2)
  refine ⟨fun s => (2 * π)⁻¹ * (3 / 4 * w₀.im / (3 / 4 * w₀.im - w₀.im / 2)) *
      ∫ θ in (0:ℝ)..2 * π, ‖G (circleMap w₀ (3 / 4 * w₀.im) θ) s‖, ?_, ?_⟩
  · exact circle_bound_integrable (F := G) _ hm hC
  · intro s w hw
    have hsh : DifferentiableOn ℂ (fun w : ℂ => ((a : ℂ) - w, (a : ℂ) + w)) {w : ℂ | 0 < w.im} :=
      (differentiableOn_id.const_sub (a : ℂ)).prodMk
        ((differentiableOn_const (a : ℂ)).add differentiableOn_id)
    have hmaps : MapsTo (fun w : ℂ => ((a : ℂ) - w, (a : ℂ) + w)) {w : ℂ | 0 < w.im}
        {z : ℂ × ℂ | z.1.im < 0 ∧ 0 < z.2.im} := by
      intro w hw
      have hw' : 0 < w.im := hw
      show ((a : ℂ) - w).im < 0 ∧ 0 < ((a : ℂ) + w).im
      refine ⟨?_, ?_⟩
      · rw [Complex.sub_im, Complex.ofReal_im]; linarith
      · rw [Complex.add_im, Complex.ofReal_im]; linarith
    have hd : DifferentiableOn ℂ (fun w => G w s) (closedBall w₀ (3 / 4 * w₀.im)) :=
      (((hFd s.1 s.2).comp hsh hmaps).mul_const _).mono (closedBall_subset_uhp hw₀)
    exact norm_le_circle_bound (f := fun w => G w s) hR hρR hd hw

end C4cl

#print axioms C4cb.norm_le_circle_bound
#print axioms C4cb.circle_bound_integrable
#print axioms C4cl.hloc_of_circle
