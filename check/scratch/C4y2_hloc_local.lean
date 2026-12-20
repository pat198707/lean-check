import Mathlib
/-! # C4t: pointwise-in-parameter bound K(s)·(Im w)^(-α) from an (A)-shaped L¹ bound (camp 3, pure Mathlib)

Assembly of C4q (dyadic domination), C4p/C4r (disc sub-mean-value, shell bound) and C4s (Tonelli hint),
all copied unchanged below. Result: if F(·,s) is holomorphic on the upper half plane and, on every dyadic band,
∫_{Sset} ‖F(w,s)‖ ≤ K0·ρ^j, then there is K with ∫⁻ K < ∞ and ‖F(w,s)‖ₑ ≤ (Im w)^(-α)·K(s) for
re w ∈ [a,b], 0 < Im w ≤ 1, whenever 2ρ < 2^α. -/
/-! # C4q: dyadic weighted sum turning an L¹-in-parameter bound into a pointwise bound (camp 3, pure Mathlib)

Gap: (A) bounds `∫_s ‖F(w,s)‖` for each fixed `w` (with `δ ≍ Im w`), while C4a6 needs
`‖F(w,s)‖ ≤ K(s) · (Im w)^(-α)` with ONE integrable `K` for all `w`. After the disc sub-mean-value (C4p) one has,
for each dyadic level `j`, a function `k j` with `∫⁻ k j ≤ C · r^j` (`r = 2^(N+1)` up to constants) and
`‖F(w,s)‖ ≤ k j s` whenever `Im w ∈ (2^-(j+1), 2^-j]`. This file proves the measure-theoretic bookkeeping:
`K := ∑' j, t^j * k j` is a.e.-measurable, has finite integral if `t * r < 1`, and dominates `t^j * k j`.
The real-number step `2^(α j) ≤ y^(-α)` for `y ≤ 2^-j` is `rpow_pow_le_rpow_neg`. No holomorphy here. -/

open MeasureTheory
open scoped ENNReal

namespace C4q

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- Weighted Tonelli bound. -/
theorem lintegral_weighted_tsum_le (k : ℕ → S → ℝ≥0∞) (hk : ∀ j, AEMeasurable (k j) μ)
    (w b : ℕ → ℝ≥0∞) (C : ℝ≥0∞) (hint : ∀ j, ∫⁻ s, k j s ∂μ ≤ C * b j) :
    ∫⁻ s, ∑' j, w j * k j s ∂μ ≤ C * ∑' j, w j * b j := by
  rw [lintegral_tsum (fun j => (hk j).const_mul (w j))]
  calc ∑' j, ∫⁻ s, w j * k j s ∂μ ≤ ∑' j, w j * (C * b j) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [lintegral_const_mul'' (w j) (hk j)]
        exact mul_le_mul_right (hint j) (w j)
    _ = C * ∑' j, w j * b j := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        ext j
        ring

/-- The dominating function is a.e.-measurable. -/
theorem aemeasurable_weighted_tsum (k : ℕ → S → ℝ≥0∞) (hk : ∀ j, AEMeasurable (k j) μ)
    (t : ℝ≥0∞) : AEMeasurable (fun s => ∑' j, t ^ j * k j s) μ :=
  AEMeasurable.ennreal_tsum fun j => (hk j).const_mul (t ^ j)

/-- Geometric case: finite integral when `t * r < 1`. -/
theorem lintegral_geom_tsum_lt_top (k : ℕ → S → ℝ≥0∞) (hk : ∀ j, AEMeasurable (k j) μ)
    {C r t : ℝ≥0∞} (hC : C ≠ ∞) (hint : ∀ j, ∫⁻ s, k j s ∂μ ≤ C * r ^ j) (htr : t * r < 1) :
    ∫⁻ s, ∑' j, t ^ j * k j s ∂μ < ∞ := by
  refine (lintegral_weighted_tsum_le k hk (fun j => t ^ j) (fun j => r ^ j) C hint).trans_lt ?_
  have e : (fun j : ℕ => t ^ j * r ^ j) = fun j => (t * r) ^ j := by
    ext j
    rw [mul_pow]
  show C * ∑' j, t ^ j * r ^ j < ∞
  rw [e, ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top hC.lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt htr))

/-- Pointwise domination at level `j`. -/
theorem le_weighted_tsum (k : ℕ → S → ℝ≥0∞) (t : ℝ≥0∞) (j : ℕ) (s : S) {g : ℝ≥0∞}
    (hg : g ≤ k j s) : t ^ j * g ≤ ∑' i, t ^ i * k i s :=
  (mul_le_mul_right hg (t ^ j)).trans (ENNReal.le_tsum (f := fun i => t ^ i * k i s) j)

/-- Every `y ∈ (0,1]` lies in a dyadic shell `(2^-(j+1), 2^-j]`. -/
theorem exists_dyadic_index {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∃ j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) < y ∧ y ≤ (2 : ℝ)⁻¹ ^ j := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near ((one_le_inv₀ hy0).2 hy1) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n, ?_, ?_⟩
  · rw [inv_pow]
    exact (inv_lt_comm₀ (by positivity) hy0).2 h2
  · rw [inv_pow]
    exact (le_inv_comm₀ hy0 (by positivity)).2 h1

/-- Real step: on the shell `y ≤ 2^-j`, the weight `(2^α)^j` is at most `y^(-α)`. -/
theorem rpow_pow_le_rpow_neg {y α : ℝ} (j : ℕ) (hy : 0 < y) (hα : 0 ≤ α)
    (h : y ≤ (2 : ℝ)⁻¹ ^ j) : ((2 : ℝ) ^ α) ^ j ≤ y ^ (-α) := by
  have h1 : (2 : ℝ) ^ j ≤ y⁻¹ := by
    rw [inv_pow] at h
    exact (le_inv_comm₀ hy (by positivity)).1 h
  have e : ((2 : ℝ) ^ α) ^ j = ((2 : ℝ) ^ j) ^ α := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ α) j, ← Real.rpow_natCast (2 : ℝ) j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  rw [e, Real.rpow_neg hy.le, ← Real.inv_rpow hy.le]
  exact Real.rpow_le_rpow (by positivity) h1 hα

/-- Assembly (abstract form of the K(s) lemma): if `‖F(w,s)‖ₑ ≤ k j s` whenever `im w` is in the `j`-th dyadic
shell, then `K s := ∑' j, t^j * k j s` satisfies `t^j * ‖F(w,s)‖ₑ ≤ K s` for every `w` with `0 < im w ≤ 1`,
for the shell index `j` of `im w`; and `∫⁻ K < ∞` when `t * r < 1`. -/
theorem dyadic_domination {E : Type*} [NormedAddCommGroup E] (F : ℂ → S → E)
    (k : ℕ → S → ℝ≥0∞) (hk : ∀ j, AEMeasurable (k j) μ) {C r t : ℝ≥0∞} (hC : C ≠ ∞)
    (hint : ∀ j, ∫⁻ s, k j s ∂μ ≤ C * r ^ j) (htr : t * r < 1)
    (hshell : ∀ j : ℕ, ∀ w : ℂ, (2 : ℝ)⁻¹ ^ (j + 1) < w.im → w.im ≤ (2 : ℝ)⁻¹ ^ j →
      ∀ s, ‖F w s‖ₑ ≤ k j s) :
    AEMeasurable (fun s => ∑' j, t ^ j * k j s) μ ∧
    ∫⁻ s, ∑' j, t ^ j * k j s ∂μ < ∞ ∧
    ∀ w : ℂ, 0 < w.im → w.im ≤ 1 → ∃ j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) < w.im ∧ w.im ≤ (2 : ℝ)⁻¹ ^ j ∧
      ∀ s, t ^ j * ‖F w s‖ₑ ≤ ∑' i, t ^ i * k i s := by
  refine ⟨aemeasurable_weighted_tsum k hk t, lintegral_geom_tsum_lt_top k hk hC hint htr, ?_⟩
  intro w h0 h1
  obtain ⟨j, hj1, hj2⟩ := exists_dyadic_index h0 h1
  exact ⟨j, hj1, hj2, fun s => le_weighted_tsum k t j s (hshell j w hj1 hj2 s)⟩

end C4q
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
/-! # C4s: the `hint` input of C4q from an (A)-shaped bound (camp 3, pure Mathlib)

(A) gives, for every `w'` in a band, `IntegrableOn (F w') Sset` and `∫ s in Sset, ‖F w' s‖ ≤ B`. With
`k s := c * ∫⁻ w' in band, ‖F w' s‖ₑ` (C4r's shell function, `c = (π ρ²)⁻¹`) Tonelli gives
`∫⁻ s in Sset, k s ≤ c * (ofReal B * volume band)`. -/

open MeasureTheory Set
open scoped ENNReal

namespace C4s

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] {μ : Measure S} [SFinite μ]

/-- Bochner bound ⇒ lintegral bound. -/
theorem lintegral_enorm_le_ofReal {f : S → E} {B : ℝ} (hf : Integrable f μ) (hB : ∫ s, ‖f s‖ ∂μ ≤ B) :
    ∫⁻ s, ‖f s‖ₑ ∂μ ≤ ENNReal.ofReal B := by
  rw [← ofReal_integral_norm_eq_lintegral_enorm hf]
  exact ENNReal.ofReal_le_ofReal hB

/-- Tonelli over the band. -/
theorem lintegral_band_le (F : ℂ → S → E) {band : Set ℂ} (hband : MeasurableSet band)
    (hmeas : AEMeasurable (fun p : S × ℂ => ‖F p.2 p.1‖ₑ) (μ.prod (volume.restrict band)))
    {B : ℝ≥0∞} (hB : ∀ w ∈ band, ∫⁻ s, ‖F w s‖ₑ ∂μ ≤ B) :
    ∫⁻ s, (∫⁻ w in band, ‖F w s‖ₑ) ∂μ ≤ B * volume band := by
  rw [lintegral_lintegral_swap (f := fun s w => ‖F w s‖ₑ) hmeas]
  calc ∫⁻ w in band, ∫⁻ s, ‖F w s‖ₑ ∂μ ≤ ∫⁻ _ in band, B := setLIntegral_mono' hband hB
    _ = B * volume band := setLIntegral_const band B

/-- The `hint` of C4q for one level, (A)-shaped hypotheses on the restricted parameter measure. -/
theorem shell_hint (F : ℂ → S → E) {band : Set ℂ} (hband : MeasurableSet band) {Sset : Set S}
    (hmeas : AEMeasurable (fun p : S × ℂ => ‖F p.2 p.1‖ₑ) ((μ.restrict Sset).prod (volume.restrict band)))
    {B : ℝ} (hint : ∀ w ∈ band, IntegrableOn (F w) Sset μ)
    (hbd : ∀ w ∈ band, ∫ s in Sset, ‖F w s‖ ∂μ ≤ B) (c : ℝ≥0∞) (hc : c ≠ ∞) :
    ∫⁻ s in Sset, c * (∫⁻ w in band, ‖F w s‖ₑ) ∂μ ≤ c * (ENNReal.ofReal B * volume band) := by
  rw [lintegral_const_mul' c _ hc]
  gcongr
  exact lintegral_band_le (μ := μ.restrict Sset) F hband hmeas
    (fun w hw => lintegral_enorm_le_ofReal (hint w hw) (hbd w hw))

end C4s

/-! ## C4t: assembly -/

namespace C4t

open MeasureTheory Set
open scoped ENNReal

/-- The `j`-th dyadic band `[a-1, b+1] × [y_j/4, 5 y_j/4]`, `y_j = 2^-j` (the set in C4r.shell_bound). -/
def band (a b : ℝ) (j : ℕ) : Set ℂ :=
  {w' : ℂ | a - 1 ≤ w'.re ∧ w'.re ≤ b + 1 ∧
    (2 : ℝ)⁻¹ ^ j / 4 ≤ w'.im ∧ w'.im ≤ 5 * (2 : ℝ)⁻¹ ^ j / 4}

theorem band_eq_preimage (a b : ℝ) (j : ℕ) :
    band a b j = Complex.measurableEquivRealProd ⁻¹'
      (Icc (a - 1) (b + 1) ×ˢ Icc ((2 : ℝ)⁻¹ ^ j / 4) (5 * (2 : ℝ)⁻¹ ^ j / 4)) := by
  ext w
  simp only [band, mem_setOf_eq, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Icc]
  tauto

theorem measurableSet_band (a b : ℝ) (j : ℕ) : MeasurableSet (band a b j) := by
  rw [band_eq_preimage]
  exact Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem volume_band (a b : ℝ) (j : ℕ) :
    volume (band a b j) = ENNReal.ofReal (b + 1 - (a - 1)) *
      ENNReal.ofReal (5 * (2 : ℝ)⁻¹ ^ j / 4 - (2 : ℝ)⁻¹ ^ j / 4) := by
  rw [band_eq_preimage, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

/-- The constant of one level: `c_j · (K0 ρ^j) · vol(band_j) = C · (2ρ)^j`, `C = 16 K0 (b-a+2)/π`. -/
theorem level_const {a b K0 ρ : ℝ} (hab : a ≤ b) (hK0 : 0 ≤ K0) (hρ : 0 < ρ) (j : ℕ) :
    (ENNReal.ofReal (Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2))⁻¹ *
      (ENNReal.ofReal (K0 * ρ ^ j) * volume (band a b j)) =
    ENNReal.ofReal (16 * K0 * (b - a + 2) / Real.pi) * ENNReal.ofReal (2 * ρ) ^ j := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hy0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
  have h2 : (2 : ℝ) ^ j = ((2 : ℝ)⁻¹ ^ j)⁻¹ := by rw [inv_pow, inv_inv]
  have hX : 0 < Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2 := by positivity
  have e1 : (ENNReal.ofReal (Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2))⁻¹ =
      ENNReal.ofReal (Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2)⁻¹ := (ENNReal.ofReal_inv_of_pos hX).symm
  have e2 : ENNReal.ofReal (2 * ρ) ^ j = ENNReal.ofReal ((2 * ρ) ^ j) :=
    (ENNReal.ofReal_pow (by positivity) j).symm
  have hL1 : (0 : ℝ) ≤ b + 1 - (a - 1) := by linarith
  have hKr : (0 : ℝ) ≤ K0 * ρ ^ j := by positivity
  have hXi : (0 : ℝ) ≤ (Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2)⁻¹ := (inv_pos.2 hX).le
  have hC : (0 : ℝ) ≤ 16 * K0 * (b - a + 2) / Real.pi := by
    have : (0 : ℝ) ≤ b - a + 2 := by linarith
    positivity
  rw [volume_band, e1, e2, ← ENNReal.ofReal_mul hL1, ← ENNReal.ofReal_mul hKr, ← ENNReal.ofReal_mul hXi,
    ← ENNReal.ofReal_mul hC]
  congr 1
  rw [mul_pow, h2]
  generalize (2 : ℝ)⁻¹ ^ j = y at hy0 ⊢
  have hy' : y ≠ 0 := hy0.ne'
  have hpi' : Real.pi ≠ 0 := hpi.ne'
  field_simp
  ring

/-- Main assembly. `Sset` = the local `s`-region of (A); `hmeas`, `hint`, `hbd` are (A)'s three inputs per band. -/
theorem pointwise_domination {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {μ : Measure S} [SFinite μ] (F : ℂ → S → E)
    (hF : ∀ s, DifferentiableOn ℂ (fun w => F w s) {w : ℂ | 0 < w.im})
    {a b : ℝ} (hab : a ≤ b) (Sset : Set S)
    (hmeas : ∀ j, AEMeasurable (fun p : S × ℂ => ‖F p.2 p.1‖ₑ)
      ((μ.restrict Sset).prod (volume.restrict (band a b j))))
    (hint : ∀ j, ∀ w ∈ band a b j, IntegrableOn (F w) Sset μ)
    {K0 ρ : ℝ} (hK0 : 0 ≤ K0) (hρ : 0 < ρ)
    (hbd : ∀ j, ∀ w ∈ band a b j, ∫ s in Sset, ‖F w s‖ ∂μ ≤ K0 * ρ ^ j)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * ρ < (2 : ℝ) ^ α) :
    ∃ K : S → ℝ≥0∞, AEMeasurable K (μ.restrict Sset) ∧ ∫⁻ s in Sset, K s ∂μ < ∞ ∧
      ∀ w : ℂ, a ≤ w.re → w.re ≤ b → 0 < w.im → w.im ≤ 1 →
        ∀ s, ‖F w s‖ₑ ≤ ENNReal.ofReal (w.im ^ (-α)) * K s := by
  classical
  set c : ℕ → ℝ≥0∞ := fun j => (ENNReal.ofReal (Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2))⁻¹ with hc
  set k : ℕ → S → ℝ≥0∞ := fun j s => c j * ∫⁻ w' in band a b j, ‖F w' s‖ₑ with hk
  set F' : ℂ → S → E := fun w s => if a ≤ w.re ∧ w.re ≤ b then F w s else 0 with hF'
  have hcfin : ∀ j, c j ≠ ∞ := fun j => by
    simp only [hc, ne_eq, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hkm : ∀ j, AEMeasurable (k j) (μ.restrict Sset) := fun j =>
    ((hmeas j).lintegral_prod_right').const_mul (c j)
  have hkint : ∀ j, ∫⁻ s in Sset, k j s ∂μ ≤
      ENNReal.ofReal (16 * K0 * (b - a + 2) / Real.pi) * ENNReal.ofReal (2 * ρ) ^ j := by
    intro j
    rw [← level_const hab hK0 hρ j]
    exact C4s.shell_hint F (measurableSet_band a b j) (hmeas j) (hint j) (hbd j) (c j) (hcfin j)
  have hshell : ∀ j : ℕ, ∀ w : ℂ, (2 : ℝ)⁻¹ ^ (j + 1) < w.im → w.im ≤ (2 : ℝ)⁻¹ ^ j →
      ∀ s, ‖F' w s‖ₑ ≤ k j s := by
    intro j w h1 h2 s
    by_cases hw : a ≤ w.re ∧ w.re ≤ b
    · simp only [hF', if_pos hw]
      exact C4r.shell_bound F hF j s hw.1 hw.2 h1 h2
    · simp only [hF', if_neg hw, enorm_zero]
      exact zero_le
  have h2α : 0 < (2 : ℝ) ^ α := by positivity
  have htr : ENNReal.ofReal ((2 : ℝ) ^ α)⁻¹ * ENNReal.ofReal (2 * ρ) < 1 := by
    rw [← ENNReal.ofReal_mul (p := ((2 : ℝ) ^ α)⁻¹) (by positivity), ENNReal.ofReal_lt_one, inv_mul_lt_iff₀ h2α, mul_one]
    exact hα
  obtain ⟨hKm, hKint, hdom⟩ := C4q.dyadic_domination (μ := μ.restrict Sset) F' k hkm
    ENNReal.ofReal_ne_top hkint htr hshell
  refine ⟨_, hKm, hKint, ?_⟩
  intro w hre1 hre2 him0 him1 s
  obtain ⟨j, hj1, hj2, hjs⟩ := hdom w him0 him1
  have hw : a ≤ w.re ∧ w.re ≤ b := ⟨hre1, hre2⟩
  have hjs' := hjs s
  simp only [hF', if_pos hw] at hjs'
  set q : ℝ := ((2 : ℝ) ^ α) ^ j with hq
  have hq0 : 0 < q := by positivity
  have ht : ENNReal.ofReal ((2 : ℝ) ^ α)⁻¹ ^ j = ENNReal.ofReal q⁻¹ := by
    rw [← ENNReal.ofReal_pow (p := ((2 : ℝ) ^ α)⁻¹) (by positivity), hq, inv_pow]
  rw [ht] at hjs'
  calc ‖F w s‖ₑ = ENNReal.ofReal q * (ENNReal.ofReal q⁻¹ * ‖F w s‖ₑ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hq0.le, mul_inv_cancel₀ hq0.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal q * ∑' i, ENNReal.ofReal ((2 : ℝ) ^ α)⁻¹ ^ i * k i s := by gcongr
    _ ≤ ENNReal.ofReal (w.im ^ (-α)) * ∑' i, ENNReal.ofReal ((2 : ℝ) ^ α)⁻¹ ^ i * k i s := by
        gcongr ?_ * _
        exact ENNReal.ofReal_le_ofReal (C4q.rpow_pow_le_rpow_neg j him0 hα0 hj2)

end C4t


/-! ## C4y2: LOCAL (A)-type integrated bound ⇒ the local weight family `hloc`, via C4t.pointwise_domination
Same as an earlier draft, but the hypothesis `hA` is only asked on bounded windows
`-(n+1) ≤ re w ≤ n+1, 0 < im w ≤ 2` (with the constant allowed to depend on `n` and `T`).
This is the form the temperate-growth hypothesis (A) actually gives: its constant depends on a bound `R`
for the complex arguments, and it only covers imaginary separations up to 1 (larger separations are handled
by using separation parameter 1, at the cost of a constant). C4t only evaluates the bound on dyadic bands
`band (-n) n j ⊆ [-(n+1), n+1] × (0, 5/4]`, so nothing outside that window is needed.
Instance: S = ℝ (the parameter p), μ = volume, Sset = [-T,T], F w s := f s w, a = -n, b = n, ρ = 2^N, K0' = K0·4^N.
C4t needs holomorphy of each `f p` on the whole upper half-plane. -/

namespace C4y2

open MeasureTheory Set Complex
open scoped ENNReal

theorem inv_pow_le {N j : ℕ} {t : ℝ} (ht : (2 : ℝ)⁻¹ ^ j / 4 ≤ t) :
    (t ^ N)⁻¹ ≤ 4 ^ N * ((2 : ℝ) ^ N) ^ j := by
  have h0 : 0 < (2 : ℝ)⁻¹ ^ j / 4 := by positivity
  have h1 : (((2 : ℝ)⁻¹ ^ j / 4) ^ N)⁻¹ = 4 ^ N * ((2 : ℝ) ^ N) ^ j := by
    have : (2 : ℝ)⁻¹ ^ j / 4 = ((2 : ℝ) ^ j * 4)⁻¹ := by rw [inv_pow, mul_inv, div_eq_mul_inv]
    rw [this, inv_pow, inv_inv]
    ring
  calc (t ^ N)⁻¹ ≤ (((2 : ℝ)⁻¹ ^ j / 4) ^ N)⁻¹ := by gcongr
    _ = 4 ^ N * ((2 : ℝ) ^ N) ^ j := h1

theorem two_mul_lt {N : ℕ} {α : ℝ} (hα : (N : ℝ) + 1 < α) : 2 * (2 : ℝ) ^ N < (2 : ℝ) ^ α := by
  have h : (2 : ℝ) * 2 ^ N = (2 : ℝ) ^ ((N : ℝ) + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one, mul_comm]
  rw [h]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα

/-- The top of every dyadic band lies below imaginary part 2. -/
theorem band_top_le_two (j : ℕ) : 5 * (2 : ℝ)⁻¹ ^ j / 4 ≤ 2 := by
  have h : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- Membership in a dyadic band of `[-n, n]` puts `w` in the window `[-(n+1), n+1] × (0, 2]`. -/
theorem mem_window_of_mem_band {n : ℝ} {j : ℕ} {w : ℂ} (hw : w ∈ C4t.band (-n) n j) :
    -(n + 1) ≤ w.re ∧ w.re ≤ n + 1 ∧ 0 < w.im ∧ w.im ≤ 2 ∧ (2 : ℝ)⁻¹ ^ j / 4 ≤ w.im := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hpos : 0 < (2 : ℝ)⁻¹ ^ j / 4 := by positivity
  refine ⟨by linarith, h2, lt_of_lt_of_le hpos h3, le_trans h4 (band_top_le_two j), h3⟩

/-- Local (A)-type bound (only on bounded windows) ⇒ local weights with finite integral on `[-T,T]`. -/
theorem hloc_of_A_local {c₀ α₀ : ℝ} {f : ℝ → ℂ → ℂ} (hc₀ : c₀ ≤ 1)
    (hfm : StronglyMeasurable (Function.uncurry f))
    (hF : ∀ p, DifferentiableOn ℂ (f p) {w : ℂ | 0 < w.im})
    {N : ℕ} (hα : (N : ℝ) + 1 < α₀)
    (hA : ∀ n T : ℕ, ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ w : ℂ, -((n : ℝ) + 1) ≤ w.re → w.re ≤ (n : ℝ) + 1 →
      0 < w.im → w.im ≤ 2 →
      IntegrableOn (fun s => f s w) (Icc (-(T : ℝ)) T) ∧
      ∫ s in Icc (-(T : ℝ)) T, ‖f s w‖ ≤ K0 * (w.im ^ N)⁻¹) :
    ∀ n T : ℕ, ∃ K : ℝ → ℝ≥0∞, (∫⁻ p in Icc (-(T : ℝ)) T, K p ≠ ∞) ∧
      ∀ p ∈ Icc (-(T : ℝ)) T, ∀ w ∈ Ioo (-(n : ℝ)) n ×ℂ Ioo 0 c₀,
        ‖f p w‖ₑ ≤ ENNReal.ofReal (w.im ^ (-α₀)) * K p := by
  intro n T
  obtain ⟨K0, hK0, hAw⟩ := hA n T
  have hα0 : 0 ≤ α₀ := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hwin : ∀ j, ∀ w ∈ C4t.band (-(n : ℝ)) n j,
      IntegrableOn (fun s => f s w) (Icc (-(T : ℝ)) T) ∧
      ∫ s in Icc (-(T : ℝ)) T, ‖f s w‖ ≤ K0 * (w.im ^ N)⁻¹ := by
    intro j w hw
    obtain ⟨h1, h2, h3, h4, -⟩ := mem_window_of_mem_band hw
    exact hAw w h1 h2 h3 h4
  have hbd : ∀ j, ∀ w ∈ C4t.band (-(n : ℝ)) n j,
      ∫ s in Icc (-(T : ℝ)) T, ‖f s w‖ ≤ K0 * 4 ^ N * ((2 : ℝ) ^ N) ^ j := by
    intro j w hw
    have hl := (mem_window_of_mem_band hw).2.2.2.2
    calc ∫ s in Icc (-(T : ℝ)) T, ‖f s w‖ ≤ K0 * (w.im ^ N)⁻¹ := (hwin j w hw).2
      _ ≤ K0 * (4 ^ N * ((2 : ℝ) ^ N) ^ j) := by gcongr; exact inv_pow_le hl
      _ = K0 * 4 ^ N * ((2 : ℝ) ^ N) ^ j := by ring
  obtain ⟨K, -, hKint, hKb⟩ := C4t.pointwise_domination (S := ℝ) (E := ℂ) (μ := volume)
    (fun w s => f s w) (fun s => hF s) (a := -(n : ℝ)) (b := n) (by linarith)
    (Icc (-(T : ℝ)) T)
    (fun _ => (hfm.measurable.enorm).aemeasurable)
    (fun j w hw => (hwin j w hw).1)
    (K0 := K0 * 4 ^ N) (ρ := 2 ^ N) (by positivity) (by positivity)
    hbd hα0 (two_mul_lt hα)
  refine ⟨K, hKint.ne, fun p _ w hw => ?_⟩
  exact hKb w (by linarith [hw.1.1]) (by linarith [hw.1.2]) hw.2.1 (by linarith [hw.2.2]) p

end C4y2

#print axioms C4t.pointwise_domination
#print axioms C4y2.hloc_of_A_local
