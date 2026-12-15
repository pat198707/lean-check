import Mathlib

/-! # C4e2: parametric identity theorem (camp 3, pure Mathlib)

If, for almost every parameter `p`, a function holomorphic on a connected open set `U` vanishes on a nonempty
open subset `V ⊆ U` (for instance a thin strip above a real segment), then for almost every `p` it vanishes on
all of `U`. The entire-function version turns "zero on a strip for a.e. parameter" into "zero everywhere for
a.e. parameter", which is the conclusion the Fubini step for two-point functions needs. -/

open Complex Set MeasureTheory Filter Topology

namespace C4e2

/-- **Identity theorem, almost everywhere in a parameter.** Each `F p` is holomorphic on the open
preconnected set `U`; if for a.e. `p` it vanishes on a nonempty open `V ⊆ U`, then for a.e. `p` it vanishes
on `U`. -/
theorem ae_eqOn_zero_of_ae_eqOn_open {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U V : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) (hVo : IsOpen V) (hVU : V ⊆ U)
    (hV : V.Nonempty) {F : X → ℂ → ℂ} (hF : ∀ p, DifferentiableOn ℂ (F p) U)
    (h : ∀ᵐ p ∂μ, ∀ w ∈ V, F p w = 0) :
    ∀ᵐ p ∂μ, ∀ w ∈ U, F p w = 0 := by
  obtain ⟨w₀, hw₀⟩ := hV
  filter_upwards [h] with p hp
  have ha : AnalyticOnNhd ℂ (F p) U := (hF p).analyticOnNhd hU
  have hev : F p =ᶠ[𝓝 w₀] 0 :=
    Filter.eventually_of_mem (hVo.mem_nhds hw₀) (fun w hw => by simpa using hp w hw)
  intro w hw
  simpa using ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc (hVU hw₀) hev hw

/-- **Entire version.** If `z ↦ G z s` is entire for every `s` and, for a.e. `s`, vanishes on a nonempty open
set `V`, then for a.e. `s` it vanishes identically. -/
theorem ae_forall_zero_of_entire {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {V : Set ℂ} (hVo : IsOpen V) (hV : V.Nonempty)
    (G : ℂ → S → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (h : ∀ᵐ s ∂μ, ∀ z ∈ V, G z s = 0) :
    ∀ᵐ s ∂μ, ∀ z, G z s = 0 := by
  have := ae_eqOn_zero_of_ae_eqOn_open (μ := μ) (F := fun s z => G z s) isOpen_univ isPreconnected_univ
    hVo (subset_univ V) hV (fun s => (hG s).differentiableOn) h
  filter_upwards [this] with s hs z
  exact hs z (mem_univ z)

/-- **Strip version.** A nonempty open strip `(A, B) × (0, h)` inside `U`: zero on the strip for a.e. `p`
implies zero on `U` for a.e. `p`. -/
theorem ae_eqOn_zero_of_ae_strip {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {A B h : ℝ} (hAB : A < B) (hh : 0 < h)
    (hsU : Ioo A B ×ℂ Ioo 0 h ⊆ U) {F : X → ℂ → ℂ} (hF : ∀ p, DifferentiableOn ℂ (F p) U)
    (hz : ∀ᵐ p ∂μ, ∀ w ∈ Ioo A B ×ℂ Ioo 0 h, F p w = 0) :
    ∀ᵐ p ∂μ, ∀ w ∈ U, F p w = 0 := by
  have hne : (Ioo A B ×ℂ Ioo 0 h).Nonempty := by
    refine ⟨((A + B) / 2 : ℝ) + ((h / 2 : ℝ) : ℂ) * I, ?_⟩
    simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact ae_eqOn_zero_of_ae_eqOn_open hU hUc (isOpen_Ioo.reProdIm isOpen_Ioo) hsU hne hF hz

end C4e2

#print axioms C4e2.ae_eqOn_zero_of_ae_eqOn_open
#print axioms C4e2.ae_forall_zero_of_entire
#print axioms C4e2.ae_eqOn_zero_of_ae_strip
