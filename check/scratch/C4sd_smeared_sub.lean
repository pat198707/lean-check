import Mathlib

/-!
# C4sd: smeared integral of a difference of two continuations (camp 3, pure Mathlib)

Step 2 of the C4pv plan (C4sg's `hlim` for `f := smeared (F_T - F_T')`).
`smeared` is a verbatim copy of `C4zf.smeared` / `C4sf.smeared` (same body, `rfl`-equal when merged).
* `integrable_of_box`: if `F(a-w)(a+w)` is integrable on a measurable box `Bx` in `S × S`, and the product test
  `g0 ⊗ g1` is a.e.-strongly measurable, bounded and vanishes off `Bx`, then the smeared integrand is integrable.
  (This is the shape `C4sh.hPhi_of_A` delivers, with `Bx = finTwoArrow.symm ⁻¹' box`.)
* `smeared_sub`: under integrability of both integrands, `smeared (F - F') = smeared F - smeared F'`.
* `smeared_sub_of_box`: both combined.
-/

namespace C4sd

open MeasureTheory Set

variable {S : Type*} [MeasurableSpace S]

/-- Verbatim copy of `C4zf.smeared`. -/
noncomputable def smeared (μs : Measure S) (F : ℂ → ℂ → S → S → ℂ) (g0 g1 : S → ℂ) (a : ℝ) (w : ℂ) : ℂ :=
  ∫ s : S × S, F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2) ∂(μs.prod μs)

/-- The smeared integrand is integrable when `F` is integrable on a measurable box carrying the test. -/
theorem integrable_of_box (μs : Measure S) (F : ℂ → ℂ → S → S → ℂ) (g0 g1 : S → ℂ) (a : ℝ) (w : ℂ)
    {Bx : Set (S × S)} (hB : MeasurableSet Bx)
    (hF : IntegrableOn (fun s : S × S => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2) Bx (μs.prod μs))
    (hG : AEStronglyMeasurable (fun s : S × S => g0 s.1 * g1 s.2) (μs.prod μs))
    {C : ℝ} (hC : ∀ s : S × S, ‖g0 s.1 * g1 s.2‖ ≤ C)
    (hsupp : ∀ s : S × S, s ∉ Bx → g0 s.1 * g1 s.2 = 0) :
    Integrable (fun s : S × S => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2))
      (μs.prod μs) := by
  have h1 : Integrable (Bx.indicator fun s : S × S => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2)
      (μs.prod μs) := (integrable_indicator_iff hB).2 hF
  have h2 := h1.bdd_mul hG (Filter.Eventually.of_forall hC)
  refine h2.congr (Filter.Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ Bx
  · simp only [indicator_of_mem hs]
    ring
  · simp only [indicator_of_notMem hs, hsupp s hs, mul_zero, zero_mul]

/-- Smeared of a difference is the difference of the smeared integrals. -/
theorem smeared_sub (μs : Measure S) (F F' : ℂ → ℂ → S → S → ℂ) (g0 g1 : S → ℂ) (a : ℝ) (w : ℂ)
    (hF : Integrable (fun s : S × S => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2))
      (μs.prod μs))
    (hF' : Integrable (fun s : S × S => F' ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2))
      (μs.prod μs)) :
    smeared μs (fun z0 z1 s0 s1 => F z0 z1 s0 s1 - F' z0 z1 s0 s1) g0 g1 a w
      = smeared μs F g0 g1 a w - smeared μs F' g0 g1 a w := by
  unfold smeared
  rw [← integral_sub hF hF']
  congr 1
  funext s
  ring

/-- Both combined: the box form `C4sh.hPhi_of_A` supplies for each of the two continuations. -/
theorem smeared_sub_of_box (μs : Measure S) (F F' : ℂ → ℂ → S → S → ℂ) (g0 g1 : S → ℂ) (a : ℝ) (w : ℂ)
    {Bx : Set (S × S)} (hB : MeasurableSet Bx)
    (hF : IntegrableOn (fun s : S × S => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2) Bx (μs.prod μs))
    (hF' : IntegrableOn (fun s : S × S => F' ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2) Bx (μs.prod μs))
    (hG : AEStronglyMeasurable (fun s : S × S => g0 s.1 * g1 s.2) (μs.prod μs))
    {C : ℝ} (hC : ∀ s : S × S, ‖g0 s.1 * g1 s.2‖ ≤ C)
    (hsupp : ∀ s : S × S, s ∉ Bx → g0 s.1 * g1 s.2 = 0) :
    smeared μs (fun z0 z1 s0 s1 => F z0 z1 s0 s1 - F' z0 z1 s0 s1) g0 g1 a w
      = smeared μs F g0 g1 a w - smeared μs F' g0 g1 a w :=
  smeared_sub μs F F' g0 g1 a w (integrable_of_box μs F g0 g1 a w hB hF hG hC hsupp)
    (integrable_of_box μs F' g0 g1 a w hB hF' hG hC hsupp)

/-- Real-valued time tests as complex factors: `((t0 τ0 * t1 τ1 : ℝ) : ℂ) = (t0 τ0 : ℂ) * (t1 τ1 : ℂ)`. -/
theorem ofReal_test_mul (t0 t1 : ℝ → ℝ) (q : ℝ × ℝ) :
    (((t0 q.1 * t1 q.2 : ℝ)) : ℂ) = (t0 q.1 : ℂ) * (t1 q.2 : ℂ) := by
  push_cast
  rfl

end C4sd

#print axioms C4sd.integrable_of_box
#print axioms C4sd.smeared_sub
#print axioms C4sd.smeared_sub_of_box
#print axioms C4sd.ofReal_test_mul
