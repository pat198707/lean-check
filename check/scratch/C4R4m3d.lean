import Mathlib
/-! c4.M3 piece (Session 2 of c4.M3): L^1_a Minkowski/Tonelli bound for vertical averages
  (the shape of R(a,w) = ∫_{(0,1]} f(a, w+δI+sI) ρ(s+δ) ds). Pure Mathlib. -/
open MeasureTheory Set
open scoped ENNReal

namespace C4R4m3d

theorem l1_vertical_avg {S : Set ℝ} {g : ℝ → ℝ → ℂ} {B : ℝ≥0∞}
    (hg : AEMeasurable (Function.uncurry g) ((volume.restrict S).prod (volume.restrict (Ioc (0:ℝ) 1))))
    (hB : ∀ s ∈ Ioc (0:ℝ) 1, ∫⁻ a in S, ‖g a s‖ₑ ≤ B) :
    ∫⁻ a in S, ‖∫ s in Ioc (0:ℝ) 1, g a s‖ₑ ≤ B := by
  calc ∫⁻ a in S, ‖∫ s in Ioc (0:ℝ) 1, g a s‖ₑ
      ≤ ∫⁻ a in S, ∫⁻ s in Ioc (0:ℝ) 1, ‖g a s‖ₑ :=
        lintegral_mono fun a => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ s in Ioc (0:ℝ) 1, ∫⁻ a in S, ‖g a s‖ₑ :=
        lintegral_lintegral_swap (f := fun a s => ‖g a s‖ₑ) hg.enorm
    _ ≤ ∫⁻ _ in Ioc (0:ℝ) 1, B := setLIntegral_mono' measurableSet_Ioc hB
    _ = B := by simp [Real.volume_Ioc]

/-- Weighted form: |ρ| ≤ Cρ on (0,1] and a slice bound B for f at every height used. -/
theorem l1_vertical_avg_weighted {S : Set ℝ} {F : ℝ → ℝ → ℂ} {ρ : ℝ → ℂ} {B Cρ : ℝ≥0∞}
    (hF : AEMeasurable (Function.uncurry F) ((volume.restrict S).prod (volume.restrict (Ioc (0:ℝ) 1))))
    (hρm : Measurable ρ)
    (hρ : ∀ s ∈ Ioc (0:ℝ) 1, ‖ρ s‖ₑ ≤ Cρ)
    (hB : ∀ s ∈ Ioc (0:ℝ) 1, ∫⁻ a in S, ‖F a s‖ₑ ≤ B) :
    ∫⁻ a in S, ‖∫ s in Ioc (0:ℝ) 1, F a s * ρ s‖ₑ ≤ B * Cρ := by
  apply l1_vertical_avg
  · exact hF.mul ((hρm.comp measurable_snd).aemeasurable)
  · intro s hs
    calc ∫⁻ a in S, ‖F a s * ρ s‖ₑ = ∫⁻ a in S, ‖F a s‖ₑ * ‖ρ s‖ₑ := by simp [enorm_mul]
      _ = (∫⁻ a in S, ‖F a s‖ₑ) * ‖ρ s‖ₑ := lintegral_mul_const' _ _ enorm_ne_top
      _ ≤ B * Cρ := mul_le_mul' (hB s hs) (hρ s hs)

end C4R4m3d

#print axioms C4R4m3d.l1_vertical_avg_weighted
-- rerun after infra fault (run 51846218784)
