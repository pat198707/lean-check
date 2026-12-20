import Mathlib
/-! # C4v: null-set surgery so that C4am's `∀ p` hypotheses hold (pure Mathlib)

C4u gives the real bound only for parameters `p` with `K p ≠ ∞` (a.e.). C4am.tendsto_iterPrim_ibp needs `hK`, `hf`, `hb`
for EVERY `p`. Set `f' p := if K p = ∞ then 0 else f p`: same integrals (equal a.e. in `p`), still jointly strongly
measurable (if `K` is measurable), still holomorphic in `w` for each `p`, and the bound holds for every `p`. -/

open MeasureTheory Set
open scoped ENNReal

namespace C4v

variable {X : Type*} [MeasurableSpace X]

/-- The modified family. -/
noncomputable def cut (K : X → ℝ≥0∞) (f : X → ℂ → ℂ) : X → ℂ → ℂ :=
  fun p w => if K p = ∞ then 0 else f p w

theorem cut_ae_eq {μ : Measure X} (K : X → ℝ≥0∞) (f : X → ℂ → ℂ) (hae : ∀ᵐ p ∂μ, K p ≠ ∞) :
    ∀ᵐ p ∂μ, cut K f p = f p :=
  hae.mono fun p hp => by
    funext w
    simp only [cut, if_neg hp]

theorem stronglyMeasurable_cut {K : X → ℝ≥0∞} (hK : Measurable K) {f : X → ℂ → ℂ}
    (hf : StronglyMeasurable (Function.uncurry f)) : StronglyMeasurable (Function.uncurry (cut K f)) := by
  classical
  have hs : MeasurableSet {q : X × ℂ | K q.1 = ∞} :=
    (hK.comp measurable_fst) (measurableSet_singleton ∞)
  show StronglyMeasurable (fun q : X × ℂ => if K q.1 = ∞ then (0 : ℂ) else f q.1 q.2)
  exact StronglyMeasurable.ite hs stronglyMeasurable_const hf

theorem differentiableOn_cut (K : X → ℝ≥0∞) {f : X → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ p, DifferentiableOn ℂ (f p) U) (p : X) : DifferentiableOn ℂ (cut K f p) U := by
  by_cases hp : K p = ∞
  · have : cut K f p = fun _ => 0 := by funext w; simp only [cut, if_pos hp]
    rw [this]
    exact differentiableOn_const 0
  · have : cut K f p = f p := by funext w; simp only [cut, if_neg hp]
    rw [this]
    exact hf p

theorem bound_cut (K : X → ℝ≥0∞) {f : X → ℂ → ℂ} {U : Set ℂ} {g : ℂ → ℝ} (hg : ∀ w ∈ U, 0 ≤ g w)
    (hb : ∀ p, K p ≠ ∞ → ∀ w ∈ U, ‖f p w‖ ≤ (K p).toReal * g w) :
    ∀ p, ∀ w ∈ U, ‖cut K f p w‖ ≤ (K p).toReal * g w := by
  intro p w hw
  by_cases hp : K p = ∞
  · simp only [cut, if_pos hp, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (hg w hw)
  · simp only [cut, if_neg hp]
    exact hb p hp w hw

end C4v

#print axioms C4v.stronglyMeasurable_cut
#print axioms C4v.bound_cut
