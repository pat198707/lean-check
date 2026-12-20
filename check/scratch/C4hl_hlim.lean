import Mathlib

/-!
# C4hl (with C4sd copied verbatim): C4sg `hlim` from the c4px difference limit (camp 3, pure Mathlib)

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

/-!
# C4hl: C4sg's `hlim` from the c4px-shaped difference limit (camp 3, pure Mathlib)

Turns the conclusion shape of `c4px_smeared_diff_tendsto` (time-ordered difference of the two spatially smeared
continuations, complex time tests `↑t0 τ0 * ↑t1 τ1`, heights `τ0 - r I`, `τ1 + r I`) into the `hlim` hypothesis
shape of `C4sg.ae_strip_zero_of_tensor_cut` for `f := C4sd.smeared μs (F - F') g0 g1` (centre/relative
coordinates, real tests cast to `ℂ`). Integrability is needed only where `t0 τ0 * t1 τ1 ≠ 0`.
-/

namespace C4hl

open MeasureTheory Set Filter Topology Complex

variable {S : Type*} [MeasurableSpace S]

lemma coord_sub (q : ℝ × ℝ) (y : ℝ) :
    ((((q.1 + q.2) / 2 : ℝ)) : ℂ) - ((((q.2 - q.1) / 2 : ℝ) : ℂ) + (y : ℂ) * I) = (q.1 : ℂ) - (y : ℂ) * I := by
  push_cast; ring

lemma coord_add (q : ℝ × ℝ) (y : ℝ) :
    ((((q.1 + q.2) / 2 : ℝ)) : ℂ) + ((((q.2 - q.1) / 2 : ℝ) : ℂ) + (y : ℂ) * I) = (q.2 : ℂ) + (y : ℂ) * I := by
  push_cast; ring

theorem hlim_of_diff (μs : Measure S) (F F' : ℂ → ℂ → S → S → ℂ) (g0 g1 : S → ℂ) (t0 t1 : ℝ → ℝ)
    (hI : ∀ y : ℝ, 0 < y → ∀ q : ℝ × ℝ, t0 q.1 * t1 q.2 ≠ 0 →
      Integrable (fun s : S × S => F ((q.1 : ℂ) - (y : ℂ) * I) ((q.2 : ℂ) + (y : ℂ) * I) s.1 s.2
        * (g0 s.1 * g1 s.2)) (μs.prod μs))
    (hI' : ∀ y : ℝ, 0 < y → ∀ q : ℝ × ℝ, t0 q.1 * t1 q.2 ≠ 0 →
      Integrable (fun s : S × S => F' ((q.1 : ℂ) - (y : ℂ) * I) ((q.2 : ℂ) + (y : ℂ) * I) s.1 s.2
        * (g0 s.1 * g1 s.2)) (μs.prod μs))
    (hdiff : Tendsto (fun r : ℝ => ∫ q : ℝ × ℝ,
        ((∫ s : S × S, F ((q.1 : ℂ) - (r : ℂ) * I) ((q.2 : ℂ) + (r : ℂ) * I) s.1 s.2 * (g0 s.1 * g1 s.2)
            ∂(μs.prod μs)) -
          ∫ s : S × S, F' ((q.1 : ℂ) - (r : ℂ) * I) ((q.2 : ℂ) + (r : ℂ) * I) s.1 s.2 * (g0 s.1 * g1 s.2)
            ∂(μs.prod μs)) * ((t0 q.1 : ℂ) * (t1 q.2 : ℂ))
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ,
        C4sd.smeared μs (fun z0 z1 s0 s1 => F z0 z1 s0 s1 - F' z0 z1 s0 s1) g0 g1
          ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I) * ((t0 q.1 * t1 q.2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  refine hdiff.congr' (eventually_nhdsWithin_of_forall fun y hy => ?_)
  have hy' : (0 : ℝ) < y := hy
  first
    | (show _ = ∫ q : ℝ × ℝ, _ ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
       exact integral_congr_ae (Eventually.of_forall fun q => by
        by_cases ht : t0 q.1 * t1 q.2 = 0
        · simp only
          rw [← Complex.ofReal_mul, ht, Complex.ofReal_zero, mul_zero, mul_zero]
        · simp only
          rw [C4sd.smeared_sub μs F F' g0 g1 _ _
              (by rw [coord_sub, coord_add]; exact hI y hy' q ht)
              (by rw [coord_sub, coord_add]; exact hI' y hy' q ht)]
          unfold C4sd.smeared
          rw [coord_sub, coord_add, Complex.ofReal_mul]))
    | (congr 1
       funext q
       by_cases ht : t0 q.1 * t1 q.2 = 0
       · rw [← Complex.ofReal_mul, ht, Complex.ofReal_zero, mul_zero, mul_zero]
       · rw [C4sd.smeared_sub μs F F' g0 g1 _ _
              (by rw [coord_sub, coord_add]; exact hI y hy' q ht)
              (by rw [coord_sub, coord_add]; exact hI' y hy' q ht)]
         unfold C4sd.smeared
         rw [coord_sub, coord_add, Complex.ofReal_mul])

end C4hl

#print axioms C4sd.smeared_sub
#print axioms C4hl.hlim_of_diff
