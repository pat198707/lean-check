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


namespace C4R4m3e
open MeasureTheory Set Complex
open scoped ENNReal

/-- hA (stuck-pack form) gives the lintegral slice bound. -/
theorem lint_of_hA {g : ℝ → ℂ} {S : Set ℝ} {B : ℝ} (hi : IntegrableOn g S)
    (hb : ∫ s in S, ‖g s‖ ≤ B) : ∫⁻ s in S, ‖g s‖ₑ ≤ ENNReal.ofReal B := by
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
  exact ENNReal.ofReal_le_ofReal hb

/-- L^1_a bound of R(a,w) = ∫_{(0,1]} f(a, w+(δ+s)I) ρ(s+δ) ds on the window
  |Re w| ≤ n+1, -δ/2 ≤ Im w ≤ 1, from the per-window slice bound at heights in [δ/2, 2]. -/
theorem R_l1_bound {f : ℝ → ℂ → ℂ} {ρ : ℝ → ℂ} {S : Set ℝ} {δ Cρ K0 n : ℝ} {M : ℕ} {w : ℂ}
    (hfm : StronglyMeasurable (Function.uncurry fun a w => {w : ℂ | 0 < w.im}.indicator (f a) w))
    (hδ0 : 0 < δ) (hρm : Measurable ρ) (hρ : ∀ t, ‖ρ t‖ ≤ Cρ) (hρ1 : ∀ t, 1 ≤ t → ρ t = 0)
    (hK0 : 0 ≤ K0)
    (hA : ∀ z : ℂ, -(n + 1) ≤ z.re → z.re ≤ n + 1 → 0 < z.im → z.im ≤ 2 →
      ∫⁻ a in S, ‖f a z‖ₑ ≤ ENNReal.ofReal (K0 * (z.im ^ M)⁻¹))
    (hw1 : -(n + 1) ≤ w.re) (hw2 : w.re ≤ n + 1) (hw3 : -(δ / 2) ≤ w.im) (hw4 : w.im ≤ 1) :
    ∫⁻ a in S, ‖∫ s in Ioc (0:ℝ) 1, f a (w + ((δ + s : ℝ) : ℂ) * I) * ρ (s + δ)‖ₑ
      ≤ ENNReal.ofReal (K0 * ((δ / 2) ^ M)⁻¹ * Cρ) := by
  set cut : ℝ → ℂ → ℂ := fun a w => {w : ℂ | 0 < w.im}.indicator (f a) w with hcut
  have him : ∀ s : ℝ, (w + ((δ + s : ℝ) : ℂ) * I).im = w.im + (δ + s) := by intro s; simp
  have hpos : ∀ s ∈ Ioc (0:ℝ) 1, 0 < (w + ((δ + s : ℝ) : ℂ) * I).im := by
    intro s hs; rw [him]; linarith [hs.1]
  have hcf : ∀ a, ∀ s ∈ Ioc (0:ℝ) 1,
      cut a (w + ((δ + s : ℝ) : ℂ) * I) = f a (w + ((δ + s : ℝ) : ℂ) * I) := by
    intro a s hs
    simp only [hcut]
    exact indicator_of_mem (show (w + ((δ + s : ℝ) : ℂ) * I) ∈ {w : ℂ | 0 < w.im} from hpos s hs) _
  have heq : ∀ a, ∫ s in Ioc (0:ℝ) 1, f a (w + ((δ + s : ℝ) : ℂ) * I) * ρ (s + δ)
      = ∫ s in Ioc (0:ℝ) 1, cut a (w + ((δ + s : ℝ) : ℂ) * I) * ρ (s + δ) := by
    intro a
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    simp only [hcf a s hs]
  simp_rw [heq]
  apply C4R4m3d.l1_vertical_avg
  · have hmap : Measurable (fun p : ℝ × ℝ => (p.1, w + ((δ + p.2 : ℝ) : ℂ) * I)) := by fun_prop
    exact ((hfm.measurable.comp hmap).mul (hρm.comp (measurable_snd.add_const δ))).aemeasurable
  · intro s hs
    by_cases hs1 : s + δ < 1
    · have hz := hpos s hs
      have hzle : (w + ((δ + s : ℝ) : ℂ) * I).im ≤ 2 := by rw [him]; linarith
      have hzlo : δ / 2 ≤ (w + ((δ + s : ℝ) : ℂ) * I).im := by rw [him]; linarith [hs.1]
      have hre : (w + ((δ + s : ℝ) : ℂ) * I).re = w.re := by simp
      calc ∫⁻ a in S, ‖cut a (w + ((δ + s : ℝ) : ℂ) * I) * ρ (s + δ)‖ₑ
          = ∫⁻ a in S, ‖f a (w + ((δ + s : ℝ) : ℂ) * I)‖ₑ * ‖ρ (s + δ)‖ₑ := by
            simp only [hcf _ s hs, enorm_mul]
        _ = (∫⁻ a in S, ‖f a (w + ((δ + s : ℝ) : ℂ) * I)‖ₑ) * ‖ρ (s + δ)‖ₑ :=
            lintegral_mul_const' _ _ enorm_ne_top
        _ ≤ ENNReal.ofReal (K0 * ((w + ((δ + s : ℝ) : ℂ) * I).im ^ M)⁻¹) * ENNReal.ofReal Cρ := by
            gcongr
            · exact hA _ (by rw [hre]; exact hw1) (by rw [hre]; exact hw2) hz hzle
            · rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hρ _)
        _ ≤ ENNReal.ofReal (K0 * ((δ / 2) ^ M)⁻¹) * ENNReal.ofReal Cρ := by
            gcongr
        _ = ENNReal.ofReal (K0 * ((δ / 2) ^ M)⁻¹ * Cρ) := by
            rw [ENNReal.ofReal_mul (mul_nonneg hK0 (inv_nonneg.mpr (pow_nonneg (by linarith) M)))]
    · have h0 : ρ (s + δ) = 0 := hρ1 _ (not_lt.mp hs1)
      simp [h0]

end C4R4m3e


namespace C4R4m3f
open MeasureTheory Set Complex
open scoped ENNReal Interval

/-- Minkowski/Tonelli over an oriented segment α..β (building block for the wedge-integral
  primitive H = wedgeIntegral c w R: one horizontal and one vertical segment). -/
theorem l1_segment {S : Set ℝ} {g : ℝ → ℝ → ℂ} {B : ℝ≥0∞} {α β : ℝ}
    (hg : AEMeasurable (Function.uncurry g) ((volume.restrict S).prod (volume.restrict (Ι α β))))
    (hB : ∀ x ∈ Ι α β, ∫⁻ a in S, ‖g a x‖ₑ ≤ B) :
    ∫⁻ a in S, ‖∫ x in α..β, g a x‖ₑ ≤ B * volume (Ι α β) := by
  calc ∫⁻ a in S, ‖∫ x in α..β, g a x‖ₑ
      ≤ ∫⁻ a in S, ∫⁻ x in Ι α β, ‖g a x‖ₑ := by
        refine lintegral_mono fun a => ?_
        rw [← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc, ofReal_norm]
        exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ x in Ι α β, ∫⁻ a in S, ‖g a x‖ₑ :=
        lintegral_lintegral_swap (f := fun a x => ‖g a x‖ₑ) hg.enorm
    _ ≤ ∫⁻ _ in Ι α β, B := setLIntegral_mono' measurableSet_uIoc hB
    _ = B * volume (Ι α β) := setLIntegral_const _ _

end C4R4m3f

#print axioms C4R4m3f.l1_segment
