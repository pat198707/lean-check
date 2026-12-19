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


/-! ## Section C4e21: shifted and differenced kernels stay locally integrable; vanishing pairing ⇒ `D^m E = 0` a.e. -/

namespace C4e21
open C4e20

theorem locallyIntegrable_shift {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (v : ℝ × ℝ) :
    LocallyIntegrable (fun q => E (q + v)) := by
  rw [locallyIntegrable_iff] at hE ⊢
  intro K hK
  have himg : (fun x : ℝ × ℝ => x + -v) ⁻¹' K = (fun x : ℝ × ℝ => x + v) '' K := by
    ext x
    constructor
    · intro hx
      exact ⟨x + -v, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  have hK' : IsCompact ((fun x : ℝ × ℝ => x + -v) ⁻¹' K) := by
    rw [himg]
    exact hK.image (continuous_add_const v)
  have hint := hE _ hK'
  have e := (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) v).integrableOn_comp_preimage
    (measurableEmbedding_addRight v) (f := E) (s := (fun x : ℝ × ℝ => x + -v) ⁻¹' K)
  have hpre : (fun x : ℝ × ℝ => x + v) ⁻¹' ((fun x : ℝ × ℝ => x + -v) ⁻¹' K) = K := by
    ext x
    simp
  rw [hpre] at e
  exact e.2 hint

theorem locallyIntegrable_bshift {F : ℝ × ℝ → ℂ} (hF : LocallyIntegrable F) (h : ℝ) :
    LocallyIntegrable (bshift h F) := by
  have := (locallyIntegrable_shift hF ((0 : ℝ), -h)).sub hF
  have e : bshift h F = (fun q => F (q + ((0 : ℝ), -h))) - F := rfl
  rw [e]
  exact this

theorem locallyIntegrable_iter {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (h : ℝ) (m : ℕ) :
    LocallyIntegrable ((bshift h)^[m] E) := by
  induction m with
  | zero => simpa using hE
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact locallyIntegrable_bshift ih h

/-- Plan step 4: if `E` pairs to zero with `Δ_w^m Ψ` for every continuous compactly supported `Ψ`,
then `D_{-w}^m E = 0` almost everywhere. -/
theorem iter_bshift_ae_eq_zero {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (h : ℝ) (m : ℕ)
    (hzero : ∀ Ψ : ℝ × ℝ → ℝ, Continuous Ψ → HasCompactSupport Ψ →
      ∫ q : ℝ × ℝ, E q * (((fwdU h)^[m] Ψ q : ℝ) : ℂ) = 0) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), (bshift h)^[m] E q = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (locallyIntegrable_iter hE h m) ?_
  intro g hg hgs
  have := pairing_iter_bshift_eq_zero hE h m hzero hg.continuous hgs
  rw [← this]
  congr 1
  funext q
  rw [Complex.real_smul, mul_comm]

end C4e21

#print axioms C4e20.integral_mul_iter_fwdU_of_locallyIntegrable
#print axioms C4e20.pairing_iter_bshift_eq_zero
#print axioms C4e21.locallyIntegrable_shift
#print axioms C4e21.locallyIntegrable_iter
#print axioms C4e21.iter_bshift_ae_eq_zero

/-! ## Section C4e22: bridge to the curried form `(C4c2.fwdDiff h)^[m] (Φ q.1) q.2` used by C4e16 -/

namespace C4c2
/-- Forward difference with step `h` (copied unchanged from C4c2). -/
def fwdDiff (h : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := φ (x + h) - φ x
end C4c2

namespace C4e22
open C4e20

theorem fwdU_uncurry (h : ℝ) (Φ : ℝ → ℝ → ℝ) :
    fwdU h (Function.uncurry Φ) = Function.uncurry (fun a => C4c2.fwdDiff h (Φ a)) := by
  funext q
  rw [fwdU_apply]
  rfl

theorem iter_fwdU_uncurry (h : ℝ) (m : ℕ) :
    ∀ (Φ : ℝ → ℝ → ℝ) (q : ℝ × ℝ),
      (fwdU h)^[m] (Function.uncurry Φ) q = (C4c2.fwdDiff h)^[m] (Φ q.1) q.2 := by
  induction m with
  | zero => intro Φ q; rfl
  | succ m ih =>
    intro Φ q
    rw [Function.iterate_succ_apply, fwdU_uncurry, ih, Function.iterate_succ_apply]

/-- C4e16's conclusion form, moved onto the kernel: for `E` locally integrable and `Φ` with continuous,
compactly supported uncurried form, `∫ E · Δ_h^m Φ = ∫ (D_{-h}^m E) · Φ`. -/
theorem integral_iter_fwdDiff_eq {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (h : ℝ) (m : ℕ)
    {Φ : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry Φ))
    (hcs : HasCompactSupport (Function.uncurry Φ)) :
    ∫ q : ℝ × ℝ, E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ)
      = ∫ q : ℝ × ℝ, (bshift h)^[m] E q * ((Φ q.1 q.2 : ℝ) : ℂ) := by
  have := integral_mul_iter_fwdU_of_locallyIntegrable hE h m hc hcs
  simp only [iter_fwdU_uncurry] at this
  exact this

end C4e22

#print axioms C4e22.iter_fwdU_uncurry
#print axioms C4e22.integral_iter_fwdDiff_eq
