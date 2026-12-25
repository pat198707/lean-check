import Mathlib
open MeasureTheory Filter Set Complex Topology Metric
open scoped Interval

/-! R4, Meta step 3a: shift identity. If ρ = 0 on Iic δ and on Ici 1 (0 < δ < 1), then
  R(u - δI) = ∫₀¹ f(u + (t-δ)I) ρ(t) dt = ∫₀¹ f(u + sI)·ρ(s+δ) ds  (no continuity of f needed below 0,
  the integrands agree pointwise after the substitution). -/
namespace C4R4m3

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

end C4R4m3

#print axioms C4R4m3.shift_eq
