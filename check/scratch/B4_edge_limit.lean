import Mathlib

/-! # B4 step 2: edge limit of a horizontal line integral (camp 3, pure Mathlib)

If `F` is continuous on the closed rectangle `[a, b] × [0, c]` (as a subset of `ℂ`) and `ψ` is
continuous, then `∫_a^b F (x + iy) ψ(x) dx` tends to `∫_a^b F x ψ(x) dx` as `y → 0+`.
This is the limit step of one-variable boundary-value uniqueness, applied to the top primitive
after it has been extended continuously to the real edge. -/

open Complex Set MeasureTheory Filter Topology

namespace B4

/-- **Edge limit of a line integral.** -/
theorem tendsto_line_integral {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Icc a b ×ℂ Icc 0 c)) {ψ : ℝ → ℂ} (hψ : Continuous ψ) :
    Tendsto (fun y : ℝ => ∫ x in a..b, F (x + y * I) * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x in a..b, F (x + (0:ℝ) * I) * ψ x)) := by
  have hclid : ∀ p q t : ℝ, t ∈ Icc p q → max p (min q t) = t := fun p q t ht => by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hmem : ∀ p : ℝ × ℝ,
      ((max a (min b p.2) : ℝ) : ℂ) + ((max 0 (min c p.1) : ℝ) : ℂ) * I ∈ Icc a b ×ℂ Icc 0 c := by
    intro p
    rw [mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    exact ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hc.le (min_le_left _ _)⟩⟩
  have hin : Continuous (fun p : ℝ × ℝ =>
      ((max a (min b p.2) : ℝ) : ℂ) + ((max 0 (min c p.1) : ℝ) : ℂ) * I) := by fun_prop
  have hFc : Continuous (fun p : ℝ × ℝ =>
      F (((max a (min b p.2) : ℝ) : ℂ) + ((max 0 (min c p.1) : ℝ) : ℂ) * I)) :=
    hF.comp_continuous hin hmem
  have hHc : Continuous (Function.uncurry (fun (y x : ℝ) =>
      F (((max a (min b x) : ℝ) : ℂ) + ((max 0 (min c y) : ℝ) : ℂ) * I) * ψ x)) := by
    show Continuous (fun p : ℝ × ℝ =>
      F (((max a (min b p.2) : ℝ) : ℂ) + ((max 0 (min c p.1) : ℝ) : ℂ) * I) * ψ p.2)
    exact hFc.mul (hψ.comp continuous_snd)
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hHc a b
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have heq : ∀ y ∈ Icc 0 c,
      ∫ x in a..b, F (((max a (min b x) : ℝ) : ℂ) + ((max 0 (min c y) : ℝ) : ℂ) * I) * ψ x =
        ∫ x in a..b, F (x + y * I) * ψ x := by
    intro y hy
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp only [hclid _ _ _ hx, hclid _ _ _ hy]
  rw [← heq 0 ⟨le_rfl, hc.le⟩]
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsGT hc] with y hy
  exact heq y ⟨hy.1.le, hy.2.le⟩

end B4

#print axioms B4.tendsto_line_integral
