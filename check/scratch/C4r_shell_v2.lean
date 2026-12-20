import Mathlib
/-! # C4p: area sub-mean-value inequality for holomorphic functions (camp 3, pure Mathlib)

`‖f c‖` is at most the average of `‖f‖` over the disc `ball c r`, for `f` complex differentiable on the disc
and continuous on its closure. Mathlib (pin 0df444a) has the CIRCLE mean value property
(`DiffContOnCl.circleAverage`); the disc version below integrates it over radii in polar coordinates.
Used to turn an `L¹`-in-parameter bound on `∫ ‖F(z, s)‖ ds` into a pointwise-in-`w` bound `K(s) · (Im w)^(-α)`. -/

open MeasureTheory Set Real Metric
open scoped ENNReal

namespace C4p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Circle sub-mean-value: `‖f c‖ ≤ circleAverage ‖f‖ c ρ`. -/
theorem norm_le_circleAverage_norm {f : ℂ → E} {c : ℂ} {ρ : ℝ}
    (hf : DiffContOnCl ℂ f (ball c |ρ|)) :
    ‖f c‖ ≤ circleAverage (fun w => ‖f w‖) c ρ := by
  rw [← hf.circleAverage, circleAverage_def, circleAverage_def, norm_smul, smul_eq_mul]
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hinv : ‖(2 * π)⁻¹‖ = (2 * π)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hinv]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm h2π)
    (by positivity)

/-- The same on the symmetric angle interval: `2π ‖f c‖ ≤ ∫_{-π}^{π} ‖f (circleMap c ρ θ)‖ dθ`. -/
theorem two_pi_mul_norm_le {f : ℂ → E} {c : ℂ} {ρ : ℝ}
    (hf : DiffContOnCl ℂ f (ball c |ρ|)) :
    2 * π * ‖f c‖ ≤ ∫ θ in (-π)..π, ‖f (circleMap c ρ θ)‖ := by
  have hshift : ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap c ρ (θ + -π))‖
      = ∫ θ in (-π)..π, ‖f (circleMap c ρ θ)‖ := by
    calc ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap c ρ (θ + -π))‖
        = ∫ θ in (0 + -π)..(2 * π + -π), ‖f (circleMap c ρ θ)‖ :=
          intervalIntegral.integral_comp_add_right (fun θ => ‖f (circleMap c ρ θ)‖) (-π)
      _ = ∫ θ in (-π)..π, ‖f (circleMap c ρ θ)‖ := by congr 1 <;> ring
  have h : ‖f c‖ ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap c ρ (θ + -π))‖ := by
    have h0 := norm_le_circleAverage_norm hf
    rw [circleAverage_eq_integral_add (-π), smul_eq_mul] at h0
    exact h0
  rw [hshift] at h
  have hπ : (0 : ℝ) < 2 * π := by positivity
  calc 2 * π * ‖f c‖ ≤ 2 * π * ((2 * π)⁻¹ * ∫ θ in (-π)..π, ‖f (circleMap c ρ θ)‖) :=
        mul_le_mul_of_nonneg_left h hπ.le
    _ = ∫ θ in (-π)..π, ‖f (circleMap c ρ θ)‖ := by field_simp

/-- Polar coordinates centred at `c` agree with `circleMap`. -/
theorem add_polarCoord_symm (c : ℂ) (p : ℝ × ℝ) :
    c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  push_cast
  ring

/-- Area sub-mean-value inequality (lintegral form, no integrability side conditions):
`π r² ‖f c‖ ≤ ∫⁻_{ball c r} ‖f‖`. -/
theorem ofReal_mul_norm_le_lintegral {f : ℂ → E} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball c r)) :
    ENNReal.ofReal (π * r ^ 2 * ‖f c‖) ≤ ∫⁻ w in ball c r, ‖f w‖ₑ := by
  set g : ℂ → ℝ≥0∞ := (ball c r).indicator (fun w => ‖f w‖ₑ) with hg
  have hcont : ContinuousOn f (closedBall c r) := by
    simpa [closure_ball c hr.ne'] using hf.continuousOn
  -- 1. translate and pass to polar coordinates
  have step1 : ∫⁻ w in ball c r, ‖f w‖ₑ
      = ∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 • g (c + Complex.polarCoord.symm p) := by
    rw [← lintegral_indicator measurableSet_ball, ← hg]
    exact (lintegral_add_left_eq_self g c).symm.trans
      (Complex.lintegral_comp_polarCoord_symm (fun w => g (c + w))).symm
  -- 2. restrict to radii < r, where the indicator is the value
  have hsub : Ioo (0 : ℝ) r ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target := by
    intro p hp; exact ⟨hp.1.1, hp.2⟩
  have step2 : ∫⁻ p in Ioo (0 : ℝ) r ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * ‖f (circleMap c p.1 p.2)‖ₑ
      ≤ ∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 • g (c + Complex.polarCoord.symm p) := by
    calc _ = ∫⁻ p in Ioo (0 : ℝ) r ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 • g (c + Complex.polarCoord.symm p) := by
          refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) ?_
          intro p hp
          show ENNReal.ofReal p.1 * ‖f (circleMap c p.1 p.2)‖ₑ
            = ENNReal.ofReal p.1 • g (c + Complex.polarCoord.symm p)
          have hmem : c + Complex.polarCoord.symm p ∈ ball c r := by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
              abs_of_pos hp.1.1]
            exact hp.1.2
          rw [hg, indicator_of_mem hmem, add_polarCoord_symm, smul_eq_mul]
      _ ≤ _ := lintegral_mono_set hsub
  -- 3. the circle inequality for each radius
  have hcircρ : ∀ ρ ∈ Ioo (0 : ℝ) r, Continuous fun θ => f (circleMap c ρ θ) := by
    intro ρ hρ
    exact (hcont.mono (closedBall_subset_closedBall hρ.2.le)).comp_continuous
      (continuous_circleMap c ρ) (fun θ => circleMap_mem_closedBall c hρ.1.le θ)
  have hrad : ∀ ρ ∈ Ioo (0 : ℝ) r,
      ENNReal.ofReal (2 * π * ‖f c‖) ≤ ∫⁻ θ in Ioo (-π) π, ‖f (circleMap c ρ θ)‖ₑ := by
    intro ρ hρ
    have hfρ : DiffContOnCl ℂ f (ball c |ρ|) := by
      rw [abs_of_pos hρ.1]; exact hf.mono (ball_subset_ball hρ.2.le)
    have hc := (hcircρ ρ hρ).norm
    calc ENNReal.ofReal (2 * π * ‖f c‖)
        ≤ ENNReal.ofReal (∫ θ in (-π)..π, ‖f (circleMap c ρ θ)‖) :=
          ENNReal.ofReal_le_ofReal (two_pi_mul_norm_le hfρ)
      _ = ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal ‖f (circleMap c ρ θ)‖ := by
          rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
            ofReal_integral_eq_lintegral_ofReal
              (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (ae_of_all _ fun _ => norm_nonneg _)]
      _ = ∫⁻ θ in Ioo (-π) π, ‖f (circleMap c ρ θ)‖ₑ := by
          rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
          simp only [ofReal_norm_eq_enorm]
  -- 4. Tonelli on the rectangle of radii and angles
  have hjoint : ContinuousOn (fun p : ℝ × ℝ => f (circleMap c p.1 p.2))
      (Ioo (0 : ℝ) r ×ˢ Ioo (-π) π) := by
    have hcm : Continuous fun p : ℝ × ℝ => circleMap c p.1 p.2 := by
      unfold circleMap; fun_prop
    refine hcont.comp hcm.continuousOn ?_
    intro p hp
    exact closedBall_subset_closedBall hp.1.2.le (circleMap_mem_closedBall c hp.1.1.le p.2)
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * ‖f (circleMap c p.1 p.2)‖ₑ)
      (((volume : Measure ℝ).restrict (Ioo 0 r)).prod ((volume : Measure ℝ).restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    exact (measurable_fst.ennreal_ofReal.aemeasurable).mul
      (hjoint.enorm.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo))
  have hr2 : ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal ρ = ENNReal.ofReal (r ^ 2 / 2) := by
    have hint : IntegrableOn (fun ρ : ℝ => ρ) (Ioo (0 : ℝ) r) :=
      (continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := r)).mono_set Ioo_subset_Icc_self
    have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo (0 : ℝ) r)] fun ρ : ℝ => ρ :=
      (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => hx.1.le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, integral_id]
    congr 1; ring
  have step3 : ENNReal.ofReal (π * r ^ 2 * ‖f c‖)
      ≤ ∫⁻ p in Ioo (0 : ℝ) r ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * ‖f (circleMap c p.1 p.2)‖ₑ := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, lintegral_prod _ hmeas]
    calc ENNReal.ofReal (π * r ^ 2 * ‖f c‖)
        = (∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal ρ) * ENNReal.ofReal (2 * π * ‖f c‖) := by
          rw [hr2, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ = ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal ρ * ENNReal.ofReal (2 * π * ‖f c‖) :=
          (lintegral_mul_const _ measurable_id.ennreal_ofReal).symm
      _ ≤ ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-π) π, ‖f (circleMap c ρ θ)‖ₑ :=
          setLIntegral_mono' measurableSet_Ioo fun ρ hρ => mul_le_mul_right (hrad ρ hρ) _
      _ = ∫⁻ ρ in Ioo (0 : ℝ) r, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * ‖f (circleMap c ρ θ)‖ₑ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
          exact (lintegral_const_mul _ ((hcircρ ρ hρ).enorm.measurable)).symm
  exact step3.trans (step2.trans_eq step1.symm)

end C4p

#print axioms C4p.norm_le_circleAverage_norm
#print axioms C4p.two_pi_mul_norm_le
#print axioms C4p.ofReal_mul_norm_le_lintegral

/-! ## C4r: per-parameter shell bound (disc average ≤ band average), the `hshell` input of C4q.dyadic_domination -/

namespace C4r

open MeasureTheory Set Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A disc inside a closed coordinate box. -/
theorem ball_subset_box {w : ℂ} {ρ a b lo hi : ℝ} (ha : a ≤ w.re - ρ) (hb : w.re + ρ ≤ b)
    (hlo : lo ≤ w.im - ρ) (hhi : w.im + ρ ≤ hi) :
    ball w ρ ⊆ {w' : ℂ | a ≤ w'.re ∧ w'.re ≤ b ∧ lo ≤ w'.im ∧ w'.im ≤ hi} := by
  intro w' hw'
  rw [mem_ball, dist_eq_norm] at hw'
  have h1 := Complex.abs_re_le_norm (w' - w)
  have h2 := Complex.abs_im_le_norm (w' - w)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  obtain ⟨h1a, h1b⟩ := abs_lt.1 (h1.trans_lt hw')
  obtain ⟨h2a, h2b⟩ := abs_lt.1 (h2.trans_lt hw')
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Disc sub-mean-value, enlarged to any set containing the disc:
`‖f w‖ₑ ≤ (π ρ²)⁻¹ · ∫⁻_band ‖f‖ₑ`. -/
theorem enorm_le_band {f : ℂ → E} {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : DiffContOnCl ℂ f (ball w ρ))
    {band : Set ℂ} (hsub : ball w ρ ⊆ band) :
    ‖f w‖ₑ ≤ (ENNReal.ofReal (Real.pi * ρ ^ 2))⁻¹ * ∫⁻ w' in band, ‖f w'‖ₑ := by
  have hpos : 0 < Real.pi * ρ ^ 2 := by positivity
  have h0 : ENNReal.ofReal (Real.pi * ρ ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hpos
  have key : ENNReal.ofReal (Real.pi * ρ ^ 2) * ‖f w‖ₑ ≤ ∫⁻ w' in band, ‖f w'‖ₑ := by
    have h := C4p.ofReal_mul_norm_le_lintegral hρ hf
    rw [ENNReal.ofReal_mul hpos.le, ofReal_norm] at h
    exact h.trans (lintegral_mono_set hsub)
  calc ‖f w‖ₑ = (ENNReal.ofReal (Real.pi * ρ ^ 2))⁻¹ * (ENNReal.ofReal (Real.pi * ρ ^ 2) * ‖f w‖ₑ) :=
        (ENNReal.inv_mul_cancel_left h0 ENNReal.ofReal_ne_top).symm
    _ ≤ _ := mul_le_mul_right key _

/-- Shell form used by C4q: level `j` (`y_j = 2^-j`), radius `ρ_j = y_j/4`, band
`[a-1, b+1] × [y_j/4, 5 y_j/4]`. If `F(·,s)` is holomorphic on the upper half plane, then for every `w` with
`re w ∈ [a, b]` and `im w ∈ (y_j/2, y_j]`: `‖F w s‖ₑ ≤ (π ρ_j²)⁻¹ · ∫⁻_{band_j} ‖F(·,s)‖ₑ`. -/
theorem shell_bound {S : Type*} (F : ℂ → S → E)
    (hF : ∀ s, DifferentiableOn ℂ (fun w => F w s) {w : ℂ | 0 < w.im}) {a b : ℝ} (j : ℕ) (s : S)
    {w : ℂ} (hre1 : a ≤ w.re) (hre2 : w.re ≤ b)
    (him1 : (2 : ℝ)⁻¹ ^ (j + 1) < w.im) (him2 : w.im ≤ (2 : ℝ)⁻¹ ^ j) :
    ‖F w s‖ₑ ≤ (ENNReal.ofReal (Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2))⁻¹ *
      ∫⁻ w' in {w' : ℂ | a - 1 ≤ w'.re ∧ w'.re ≤ b + 1 ∧
        (2 : ℝ)⁻¹ ^ j / 4 ≤ w'.im ∧ w'.im ≤ 5 * (2 : ℝ)⁻¹ ^ j / 4}, ‖F w' s‖ₑ := by
  set y : ℝ := (2 : ℝ)⁻¹ ^ j with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hhalf : (2 : ℝ)⁻¹ ^ (j + 1) = y / 2 := by rw [pow_succ, hy]; ring
  rw [hhalf] at him1
  have hρ : 0 < y / 4 := by positivity
  have hsub : ball w (y / 4) ⊆ {w' : ℂ | a - 1 ≤ w'.re ∧ w'.re ≤ b + 1 ∧
      y / 4 ≤ w'.im ∧ w'.im ≤ 5 * y / 4} :=
    ball_subset_box (by linarith) (by linarith) (by linarith) (by linarith)
  have hupper : closedBall w (y / 4) ⊆ {w : ℂ | 0 < w.im} := by
    intro w' hw'
    rw [mem_closedBall, dist_eq_norm] at hw'
    have h2 := Complex.abs_im_le_norm (w' - w)
    rw [Complex.sub_im] at h2
    have := (abs_le.1 (h2.trans hw')).1
    show 0 < w'.im
    linarith
  have hd : DiffContOnCl ℂ (fun w => F w s) (ball w (y / 4)) :=
    (hF s).diffContOnCl_ball hupper
  exact enorm_le_band hρ hd hsub

end C4r

#print axioms C4r.shell_bound
