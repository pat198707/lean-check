import Mathlib
/-! # C4e20: iterated summation by parts in `u` on `ℝ × ℝ` for a locally integrable kernel

Standalone, pure Mathlib. For `E : ℝ × ℝ → ℂ` locally integrable and `Ψ : ℝ × ℝ → ℝ` continuous with compact
support, with `w = (0, h)`:
  `∫ E · (Δ_w^m Ψ) = ∫ (D_{-w}^m E) · Ψ`,
where `Δ_w Ψ q = Ψ (q + w) - Ψ q` and `D_{-w} F q = F (q - w) - F q`.
Integrability of every intermediate product is derived (class `Good`: integrable against every continuous
compactly supported test; closed under `D_{-w}`), so no local integrability of shifted kernels is needed. -/

open MeasureTheory

namespace C4e20

/-- Forward difference in the second variable, step `h`. -/
def fwdU (h : ℝ) (Ψ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q => Ψ (q + ((0 : ℝ), h)) - Ψ q

/-- Backward difference of the kernel in the second variable, step `h`. -/
def bshift (h : ℝ) (F : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := fun q => F (q + ((0 : ℝ), -h)) - F q

/-- `F` is integrable against every continuous compactly supported real test. -/
def Good (F : ℝ × ℝ → ℂ) : Prop :=
  ∀ Ψ : ℝ × ℝ → ℝ, Continuous Ψ → HasCompactSupport Ψ →
    Integrable (fun q : ℝ × ℝ => F q * ((Ψ q : ℝ) : ℂ))

theorem fwdU_apply (h : ℝ) (Ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    fwdU h Ψ q = Ψ (q.1, q.2 + h) - Ψ q := by
  simp only [fwdU]
  congr 2
  ext <;> simp

theorem good_of_locallyIntegrable {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) : Good E := by
  intro Ψ hc hcs
  have hc' : Continuous (fun q : ℝ × ℝ => ((Ψ q : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hc
  have hcs' : HasCompactSupport (fun q : ℝ × ℝ => ((Ψ q : ℝ) : ℂ)) :=
    hcs.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  have := hE.integrable_smul_right_of_hasCompactSupport hc' hcs'
  simpa only [smul_eq_mul] using this

theorem continuous_shift {Ψ : ℝ × ℝ → ℝ} (hc : Continuous Ψ) (v : ℝ × ℝ) :
    Continuous (fun q => Ψ (q + v)) := hc.comp (continuous_add_const v)

theorem hasCompactSupport_shift {Ψ : ℝ × ℝ → ℝ} (hcs : HasCompactSupport Ψ) (v : ℝ × ℝ) :
    HasCompactSupport (fun q => Ψ (q + v)) :=
  hcs.comp_homeomorph (Homeomorph.addRight v)

theorem continuous_fwdU {Ψ : ℝ × ℝ → ℝ} (hc : Continuous Ψ) (h : ℝ) : Continuous (fwdU h Ψ) :=
  (continuous_shift hc _).sub hc

theorem hasCompactSupport_fwdU {Ψ : ℝ × ℝ → ℝ} (hcs : HasCompactSupport Ψ) (h : ℝ) :
    HasCompactSupport (fwdU h Ψ) := by
  have := (hasCompactSupport_shift hcs ((0 : ℝ), h)).sub hcs
  have e : fwdU h Ψ = (fun q => Ψ (q + ((0 : ℝ), h))) - Ψ := rfl
  rw [e]
  exact this

/-- The shifted kernel `F (q - w)` is integrable against tests, given `Good F`. -/
theorem integrable_shifted {F : ℝ × ℝ → ℂ} (hF : Good F) (h : ℝ) {Ψ : ℝ × ℝ → ℝ}
    (hc : Continuous Ψ) (hcs : HasCompactSupport Ψ) :
    Integrable (fun q : ℝ × ℝ => F (q + ((0 : ℝ), -h)) * ((Ψ q : ℝ) : ℂ)) := by
  have h1 := hF _ (continuous_shift hc ((0 : ℝ), h)) (hasCompactSupport_shift hcs ((0 : ℝ), h))
  have h2 := h1.comp_add_right ((0 : ℝ), -h)
  have e : ∀ q : ℝ × ℝ, q + ((0 : ℝ), -h) + ((0 : ℝ), h) = q := by
    intro q; ext <;> simp
  simpa only [e] using h2

theorem good_bshift {F : ℝ × ℝ → ℂ} (hF : Good F) (h : ℝ) : Good (bshift h F) := by
  intro Ψ hc hcs
  have := (integrable_shifted hF h hc hcs).sub (hF Ψ hc hcs)
  refine this.congr (ae_of_all _ fun q => ?_)
  simp only [bshift, Pi.sub_apply]
  ring

theorem good_iter {F : ℝ × ℝ → ℂ} (hF : Good F) (h : ℝ) (m : ℕ) : Good ((bshift h)^[m] F) := by
  induction m with
  | zero => simpa using hF
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact good_bshift ih h

/-- One step of summation by parts. -/
theorem integral_mul_fwdU {F : ℝ × ℝ → ℂ} (hF : Good F) (h : ℝ) {Ψ : ℝ × ℝ → ℝ}
    (hc : Continuous Ψ) (hcs : HasCompactSupport Ψ) :
    ∫ q : ℝ × ℝ, F q * ((fwdU h Ψ q : ℝ) : ℂ) = ∫ q : ℝ × ℝ, bshift h F q * ((Ψ q : ℝ) : ℂ) := by
  have i1 := hF _ (continuous_shift hc ((0 : ℝ), h)) (hasCompactSupport_shift hcs ((0 : ℝ), h))
  have i2 := hF Ψ hc hcs
  have i3 := integrable_shifted hF h hc hcs
  have shift : ∫ q : ℝ × ℝ, F q * ((Ψ (q + ((0 : ℝ), h)) : ℝ) : ℂ)
      = ∫ q : ℝ × ℝ, F (q + ((0 : ℝ), -h)) * ((Ψ q : ℝ) : ℂ) := by
    rw [← integral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ)))
      (fun q : ℝ × ℝ => F q * ((Ψ (q + ((0 : ℝ), h)) : ℝ) : ℂ)) ((0 : ℝ), -h)]
    have e : ∀ q : ℝ × ℝ, q + ((0 : ℝ), -h) + ((0 : ℝ), h) = q := by
      intro q; ext <;> simp
    simp only [e]
  calc ∫ q : ℝ × ℝ, F q * ((fwdU h Ψ q : ℝ) : ℂ)
      = ∫ q : ℝ × ℝ, (F q * ((Ψ (q + ((0 : ℝ), h)) : ℝ) : ℂ) - F q * ((Ψ q : ℝ) : ℂ)) := by
        congr 1; funext q; simp only [fwdU]; push_cast; ring
    _ = (∫ q : ℝ × ℝ, F q * ((Ψ (q + ((0 : ℝ), h)) : ℝ) : ℂ)) - ∫ q : ℝ × ℝ, F q * ((Ψ q : ℝ) : ℂ) :=
        integral_sub i1 i2
    _ = (∫ q : ℝ × ℝ, F (q + ((0 : ℝ), -h)) * ((Ψ q : ℝ) : ℂ)) - ∫ q : ℝ × ℝ, F q * ((Ψ q : ℝ) : ℂ) := by
        rw [shift]
    _ = ∫ q : ℝ × ℝ, bshift h F q * ((Ψ q : ℝ) : ℂ) := by
        rw [← integral_sub i3 i2]
        congr 1; funext q; simp only [bshift]; ring

/-- Iterated summation by parts, for any `Good` kernel. -/
theorem integral_mul_iter_fwdU (h : ℝ) (m : ℕ) :
    ∀ (F : ℝ × ℝ → ℂ) (Ψ : ℝ × ℝ → ℝ), Good F → Continuous Ψ → HasCompactSupport Ψ →
      ∫ q : ℝ × ℝ, F q * (((fwdU h)^[m] Ψ q : ℝ) : ℂ)
        = ∫ q : ℝ × ℝ, (bshift h)^[m] F q * ((Ψ q : ℝ) : ℂ) := by
  induction m with
  | zero => intro F Ψ _ _ _; simp
  | succ m ih =>
    intro F Ψ hF hc hcs
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      ih F (fwdU h Ψ) hF (continuous_fwdU hc h) (hasCompactSupport_fwdU hcs h)]
    exact integral_mul_fwdU (good_iter hF h m) h hc hcs

/-- Main statement: locally integrable kernel. -/
theorem integral_mul_iter_fwdU_of_locallyIntegrable {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E)
    (h : ℝ) (m : ℕ) {Ψ : ℝ × ℝ → ℝ} (hc : Continuous Ψ) (hcs : HasCompactSupport Ψ) :
    ∫ q : ℝ × ℝ, E q * (((fwdU h)^[m] Ψ q : ℝ) : ℂ)
      = ∫ q : ℝ × ℝ, (bshift h)^[m] E q * ((Ψ q : ℝ) : ℂ) :=
  integral_mul_iter_fwdU h m E Ψ (good_of_locallyIntegrable hE) hc hcs

/-- Corollary: if the left side vanishes for every test, `D_{-w}^m E` pairs to zero with every test. -/
theorem pairing_iter_bshift_eq_zero {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (h : ℝ) (m : ℕ)
    (hzero : ∀ Ψ : ℝ × ℝ → ℝ, Continuous Ψ → HasCompactSupport Ψ →
      ∫ q : ℝ × ℝ, E q * (((fwdU h)^[m] Ψ q : ℝ) : ℂ) = 0)
    {Ψ : ℝ × ℝ → ℝ} (hc : Continuous Ψ) (hcs : HasCompactSupport Ψ) :
    ∫ q : ℝ × ℝ, (bshift h)^[m] E q * ((Ψ q : ℝ) : ℂ) = 0 := by
  rw [← integral_mul_iter_fwdU_of_locallyIntegrable hE h m hc hcs]
  exact hzero Ψ hc hcs

end C4e20

#print axioms C4e20.good_iter
#print axioms C4e20.integral_mul_fwdU
#print axioms C4e20.integral_mul_iter_fwdU
#print axioms C4e20.integral_mul_iter_fwdU_of_locallyIntegrable
#print axioms C4e20.pairing_iter_bshift_eq_zero
