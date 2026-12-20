import Mathlib
/-! # C4u: from C4t's ℝ≥0∞ domination to the real bound `‖f a w‖ ≤ K a * w.im ^ (-α₀)` of C4a6 (pure Mathlib)

Hypothesis = the conclusion shape of `C4t.pointwise_domination`. Output: `K s ≠ ∞` for a.e. `s`, `s ↦ (K s).toReal`
integrable, and on every box `Ioo A₀ B₀ ×ℂ Ioo 0 c₀` with `[A₀,B₀] ⊆ [a,b]`, `c₀ ≤ 1` the real bound of
`C4a6.iterPrim_edge_bound` (`hb`, `hK`) for every `s` with `K s ≠ ∞`. -/

open MeasureTheory Set
open scoped ENNReal

namespace C4u

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] {μ : Measure S}

theorem ae_ne_top {K : S → ℝ≥0∞} (hKm : AEMeasurable K μ) (hKint : ∫⁻ s, K s ∂μ < ∞) :
    ∀ᵐ s ∂μ, K s ≠ ∞ :=
  (ae_lt_top' hKm hKint.ne).mono fun _ hs => hs.ne

theorem integrable_toReal {K : S → ℝ≥0∞} (hKm : AEMeasurable K μ) (hKint : ∫⁻ s, K s ∂μ < ∞) :
    Integrable (fun s => (K s).toReal) μ :=
  integrable_toReal_of_lintegral_ne_top hKm hKint.ne

theorem real_point (F : ℂ → S → E) (K : S → ℝ≥0∞) {a b α : ℝ}
    (hdom : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → 0 < w.im → w.im ≤ 1 →
      ∀ s, ‖F w s‖ₑ ≤ ENNReal.ofReal (w.im ^ (-α)) * K s)
    {s : S} (hs : K s ≠ ∞) {w : ℂ} (h1 : a ≤ w.re) (h2 : w.re ≤ b) (h3 : 0 < w.im) (h4 : w.im ≤ 1) :
    ‖F w s‖ ≤ (K s).toReal * w.im ^ (-α) := by
  have hy : 0 ≤ w.im ^ (-α) := Real.rpow_nonneg h3.le _
  have hfin : ENNReal.ofReal (w.im ^ (-α)) * K s ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs
  have h := ENNReal.toReal_mono hfin (hdom w h1 h2 h3 h4 s)
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hy] at h
  rw [mul_comm]
  exact h

/-- The `hb`/`hK` inputs of `C4a6.iterPrim_edge_bound` with `K := fun s => (K s).toReal`. -/
theorem box_bound (F : ℂ → S → E) (K : S → ℝ≥0∞) {a b α A₀ B₀ c₀ : ℝ}
    (hdom : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → 0 < w.im → w.im ≤ 1 →
      ∀ s, ‖F w s‖ₑ ≤ ENNReal.ofReal (w.im ^ (-α)) * K s)
    (hA : a ≤ A₀) (hB : B₀ ≤ b) (hc : c₀ ≤ 1) {s : S} (hs : K s ≠ ∞) :
    0 ≤ (K s).toReal ∧
    ∀ w ∈ Ioo A₀ B₀ ×ℂ Ioo 0 c₀, ‖F w s‖ ≤ (K s).toReal * w.im ^ (-α) := by
  refine ⟨ENNReal.toReal_nonneg, fun w hw => ?_⟩
  rw [Complex.mem_reProdIm] at hw
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hw
  exact real_point F K hdom hs (by linarith) (by linarith) h3 (by linarith)

end C4u

#print axioms C4u.box_bound
#print axioms C4u.integrable_toReal
