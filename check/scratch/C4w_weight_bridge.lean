import Mathlib
/-! # C4w: ℝ≥0∞ weight bound (C4t/C4u shape) ⇒ C4e36's `hbK` after a null-set cut (pure Mathlib)

Session 106 (20 Dec 2026). C4t produces weights `K : ℝ → ℝ≥0∞` that are only a.e. finite. C4e36.ae_eq_zero_of_limits
needs, for every `R`, ONE real weight `K_R ≥ 0`, locally integrable on ℝ, with the bound for EVERY parameter `p`.
Fix: choose the weights for `R = n : ℕ`, let `B = ⋃ n, {K_n = ∞}` (measurable, null), and replace `f p` by `0` for
`p ∈ B`. The cut family `g` equals `f` a.e. in `p`, stays jointly strongly measurable and holomorphic, and satisfies
`hbK` with `K_R := (K_n ·).toReal`, `n ≥ R`. `hS2` and the conclusion transfer between `f` and `g` (a.e. equality). -/

open MeasureTheory Set Complex Filter
open scoped ENNReal Topology

namespace C4w

theorem cut_family {c₀ α₀ : ℝ} {f : ℝ → ℂ → ℂ}
    (hfm : StronglyMeasurable (Function.uncurry f))
    (hf : ∀ p, ∀ R : ℝ, DifferentiableOn ℂ (f p) (Ioo (-R) R ×ℂ Ioo 0 c₀))
    (hA : ∀ n : ℕ, ∃ K : ℝ → ℝ≥0∞, Measurable K ∧
      (∀ T : ℕ, ∫⁻ p in Icc (-(T : ℝ)) T, K p ≠ ∞) ∧
      ∀ p, ∀ w ∈ Ioo (-(n : ℝ)) n ×ℂ Ioo 0 c₀, ‖f p w‖ₑ ≤ ENNReal.ofReal (w.im ^ (-α₀)) * K p) :
    ∃ g : ℝ → ℂ → ℂ, (∀ᵐ p ∂(volume : Measure ℝ), g p = f p) ∧
      StronglyMeasurable (Function.uncurry g) ∧
      (∀ p, ∀ R : ℝ, DifferentiableOn ℂ (g p) (Ioo (-R) R ×ℂ Ioo 0 c₀)) ∧
      (∀ R : ℝ, ∃ K : ℝ → ℝ, (∀ p, 0 ≤ K p) ∧ LocallyIntegrable K ∧
        ∀ p, ∀ w ∈ Ioo (-R) R ×ℂ Ioo 0 c₀, ‖g p w‖ ≤ K p * w.im ^ (-α₀)) := by
  classical
  choose K hKm hKint hKb using hA
  set B : Set ℝ := ⋃ n, {p | K n p = ∞} with hB
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun n => hKm n (measurableSet_singleton ∞)
  have hnull_n : ∀ n, (volume : Measure ℝ) {p | K n p = ∞} = 0 := by
    intro n
    have hT : ∀ T : ℕ, (volume : Measure ℝ) ({p | K n p = ∞} ∩ Icc (-(T : ℝ)) T) = 0 := by
      intro T
      have h1 := ae_lt_top (μ := (volume : Measure ℝ).restrict (Icc (-(T : ℝ)) T)) (hKm n) (hKint n T)
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc] at h1
      have hset : {a | ¬K n a < ∞} = {p | K n p = ∞} := by
        ext a; simp only [mem_setOf_eq, not_lt, top_le_iff]
      rw [hset] at h1
      exact h1
    refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null hT)
    obtain ⟨T, hT'⟩ := exists_nat_ge |p|
    exact mem_iUnion.2 ⟨T, hp, (abs_le.1 hT').1, (abs_le.1 hT').2⟩
  have hBnull : (volume : Measure ℝ) B = 0 := measure_iUnion_null hnull_n
  have hnotB : ∀ᵐ p ∂(volume : Measure ℝ), p ∉ B := by
    rw [ae_iff]
    have hset : {a | ¬a ∉ B} = B := by ext a; simp only [mem_setOf_eq, not_not]
    rw [hset]
    exact hBnull
  let g : ℝ → ℂ → ℂ := fun p w => if p ∈ B then 0 else f p w
  have hg_in : ∀ p, p ∈ B → g p = fun _ => 0 := by
    intro p hp; funext w; simp only [g, if_pos hp]
  have hg_out : ∀ p, p ∉ B → g p = f p := by
    intro p hp; funext w; simp only [g, if_neg hp]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hnotB] with p hp
    exact hg_out p hp
  · show StronglyMeasurable (fun q : ℝ × ℂ => if q.1 ∈ B then (0 : ℂ) else f q.1 q.2)
    exact StronglyMeasurable.ite (measurable_fst hBm) stronglyMeasurable_const hfm
  · intro p R
    by_cases hp : p ∈ B
    · rw [hg_in p hp]; exact differentiableOn_const 0
    · rw [hg_out p hp]; exact hf p R
  · intro R
    obtain ⟨n, hn⟩ := exists_nat_ge R
    refine ⟨fun p => (K n p).toReal, fun p => ENNReal.toReal_nonneg, ?_, ?_⟩
    · rw [locallyIntegrable_iff]
      intro k hk
      obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hk.isBounded
      obtain ⟨T, hT⟩ := exists_nat_ge r
      have hsub : k ⊆ Icc (-(T : ℝ)) T := by
        intro x hx
        have hx' := hr hx
        rw [Real.closedBall_eq_Icc] at hx'
        exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      refine IntegrableOn.mono_set ?_ hsub
      exact integrable_toReal_of_lintegral_ne_top (hKm n).aemeasurable (hKint n T)
    · intro p w hw
      have hw' : w ∈ Ioo (-(n : ℝ)) n ×ℂ Ioo 0 c₀ :=
        ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hw.2⟩
      have him : 0 < w.im := hw.2.1
      have hpos : 0 ≤ w.im ^ (-α₀) := Real.rpow_nonneg him.le _
      by_cases hp : p ∈ B
      · simp only [hg_in p hp, norm_zero]
        exact mul_nonneg ENNReal.toReal_nonneg hpos
      · have hKp : K n p ≠ ∞ := fun h => hp (mem_iUnion.2 ⟨n, h⟩)
        rw [hg_out p hp]
        have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKp) (hKb n p w hw')
        rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos] at h2
        rw [mul_comm]
        exact h2

/-- `hS2`-type limits are the same for `f` and an a.e.-equal family `g`. -/
theorem pairing_congr {f g : ℝ → ℂ → ℂ} (hfg : ∀ᵐ p ∂(volume : Measure ℝ), g p = f p)
    (s : Set ℝ) (Φ : ℝ → ℝ → ℝ) :
    (fun y : ℝ => ∫ p in s, (∫ x : ℝ, g p (x + y * I) * (Φ p x : ℂ))) =
      (fun y : ℝ => ∫ p in s, (∫ x : ℝ, f p (x + y * I) * (Φ p x : ℂ))) := by
  funext y
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hfg] with p hp
  rw [hp]

/-- Strip vanishing transfers back from `g` to `f`. -/
theorem ae_vanish_congr {f g : ℝ → ℂ → ℂ} {h : ℝ} (hfg : ∀ᵐ p ∂(volume : Measure ℝ), g p = f p)
    (hg : ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h → g p w = 0) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h → f p w = 0 := by
  filter_upwards [hfg, hg] with p hp hgp
  rw [← hp]
  exact hgp

end C4w

#print axioms C4w.cut_family
#print axioms C4w.pairing_congr
#print axioms C4w.ae_vanish_congr
