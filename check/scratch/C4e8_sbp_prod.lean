import Mathlib
/-! # C4e8: summation by parts under a parameter integral (camp 3, pure Mathlib)

For a parameter family on `X × ℝ` (product measure `μ × Lebesgue`): if `E (p, ·)` is continuous and each test
`Φ p` is continuous with compact support, then
`∫ E · Δ_h^m Φ = ∫ Φ · Δ_{-h}^m E` (differences in the real variable), given integrability of both integrands.
The C4c part 3b file is repeated unchanged below. -/
/-! # C4c part 3b: summation by parts against a complex-valued continuous function (camp 3, pure Mathlib)

Section `C4c3b` (after the unchanged C4c parts 1-3): for continuous `e : ℝ → ℂ` and a real continuous compactly
supported `ρ`, `∫ (Δ_h^m ρ) · e = ∫ ρ · Δ_{-h}^m e` (`C4c3b.integral_iterate_fwdDiff_mul`), in the shape used by
the du Bois-Reymond lemma for complex edge values.

Original part 3 header:

Section `C4c3` (after the unchanged C4c parts 1 and 2): for continuous `e` and continuous compactly supported `ρ`,
`∫ e · Δ_h^m ρ = ∫ (Δ_{-h}^m e) · ρ` (`C4c3.integral_mul_iterate_fwdDiff`). With part 2 this turns the edge
identity against `(I_h^m ρ)^(m)` into a statement about the m-th finite differences of `e`.

Original part 2 header:

The C4c part 1 building blocks are copied unchanged below (namespace `C4c1`), followed by section `C4c2`:
* `C4c2.iteratedDeriv_iterShift`: for a smooth `φ`, the m-th derivative of the m-fold shift integral of `φ`
  is the m-th forward difference of `φ` with step `h`.
* `C4c2.contDiff_iterShift`, `C4c2.iterShift_eq_zero_of_notMem`: the m-fold shift integral is smooth and, for
  `0 ≤ h`, vanishes outside `[a - m h, b]` when `φ` vanishes outside `[a, b]`.

Original part 1 header:

Two building blocks for passing from "for every test, for a.e. parameter" to "for a.e. parameter, for every
test in a countable family":
* `C4c1.ae_forall_of_integral_smul_eq_zero`: if each member of a countable family of locally integrable
  functions on a finite-dimensional space integrates to zero against all smooth compactly supported weights,
  then a.e. all members vanish simultaneously.
* `C4c1.hasDerivAt_shiftIntegral`: the shift integral `Φ x = ∫_0^h φ (x + t) dt` of a continuous `φ` has
  derivative `φ (x + h) - φ x`, so a finite difference of a test is the derivative of another test
  (`C4c1.contDiff_shiftIntegral`, `C4c1.shiftIntegral_eq_zero_of_notMem`). -/

open MeasureTheory Set Filter
open scoped ContDiff

namespace C4c1

/-- Countable swap of "for all tests" and "almost everywhere". -/
theorem ae_forall_of_integral_smul_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsLocallyFiniteMeasure μ] {ι : Type*} [Countable ι] {g : ι → E → ℂ}
    (hg : ∀ i, LocallyIntegrable (g i) μ)
    (h : ∀ i, ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ p, ψ p • g i p ∂μ = 0) :
    ∀ᵐ p ∂μ, ∀ i, g i p = 0 :=
  ae_all_iff.2 fun i => ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg i) (h i)

/-- The shift integral `∫_0^h φ (x + t) dt`. -/
noncomputable def shiftIntegral (h : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..h, φ (x + t)

lemma shiftIntegral_eq (h : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (x : ℝ) :
    shiftIntegral h φ x = (∫ u in (0:ℝ)..(x + h), φ u) - ∫ u in (0:ℝ)..x, φ u := by
  unfold shiftIntegral
  rw [intervalIntegral.integral_comp_add_left (fun u => φ u) x, add_zero,
    intervalIntegral.integral_interval_sub_left (hφ.intervalIntegrable _ _)
      (hφ.intervalIntegrable _ _)]

/-- **A finite difference is a derivative.** -/
theorem hasDerivAt_shiftIntegral (h : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (x : ℝ) :
    HasDerivAt (shiftIntegral h φ) (φ (x + h) - φ x) x := by
  have e : shiftIntegral h φ = fun y => (∫ u in (0:ℝ)..(y + h), φ u) - ∫ u in (0:ℝ)..y, φ u :=
    funext (shiftIntegral_eq h hφ)
  rw [e]
  have h1 : HasDerivAt (fun y => ∫ u in (0:ℝ)..(y + h), φ u) (φ (x + h)) x := by
    have := (hφ.integral_hasStrictDerivAt 0 (x + h)).hasDerivAt
    simpa using this.comp_add_const x h
  exact h1.sub (hφ.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma deriv_shiftIntegral (h : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    deriv (shiftIntegral h φ) = fun x => φ (x + h) - φ x :=
  funext fun x => (hasDerivAt_shiftIntegral h hφ x).deriv

/-- The shift integral of a smooth function is smooth. -/
theorem contDiff_shiftIntegral (h : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (shiftIntegral h φ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_shiftIntegral h hφ.continuous x).differentiableAt, ?_⟩
  rw [deriv_shiftIntegral h hφ.continuous]
  exact (hφ.comp (contDiff_id.add contDiff_const)).sub hφ

/-- Support of the shift integral: if `φ` vanishes outside `[a, b]` and `0 ≤ h`, the shift integral
vanishes outside `[a - h, b]`. -/
theorem shiftIntegral_eq_zero_of_notMem {h a b : ℝ} (hh : 0 ≤ h) {φ : ℝ → ℝ}
    (hφ : ∀ u, u ∉ Icc a b → φ u = 0) {x : ℝ} (hx : x ∉ Icc (a - h) b) :
    shiftIntegral h φ x = 0 := by
  unfold shiftIntegral
  have hz : ∀ t ∈ uIcc (0:ℝ) h, φ (x + t) = 0 := by
    intro t ht
    rw [uIcc_of_le hh] at ht
    refine hφ _ fun hm => hx ⟨?_, ?_⟩
    · linarith [hm.1, ht.2]
    · linarith [hm.2, ht.1]
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) hz]
  simp

end C4c1


namespace C4c2
open C4c1

/-- Forward difference with step `h`: `x ↦ φ (x + h) - φ x`. -/
def fwdDiff (h : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := φ (x + h) - φ x

/-- The `m`-fold shift integral. -/
noncomputable def iterShift (h : ℝ) (m : ℕ) (φ : ℝ → ℝ) : ℝ → ℝ := (shiftIntegral h)^[m] φ

lemma iterShift_succ (h : ℝ) (m : ℕ) (φ : ℝ → ℝ) :
    iterShift h (m + 1) φ = shiftIntegral h (iterShift h m φ) := by
  unfold iterShift; rw [Function.iterate_succ_apply']

/-- The `m`-fold shift integral of a smooth function is smooth. -/
theorem contDiff_iterShift (h : ℝ) (m : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (iterShift h m φ) := by
  induction m with
  | zero => simpa [iterShift] using hφ
  | succ k ih => rw [iterShift_succ]; exact contDiff_shiftIntegral h ih

/-- Support of the `m`-fold shift integral: inside `[a - m h, b]`. -/
theorem iterShift_eq_zero_of_notMem {h a b : ℝ} (hh : 0 ≤ h) {φ : ℝ → ℝ}
    (hφ : ∀ u, u ∉ Icc a b → φ u = 0) (m : ℕ) {x : ℝ} (hx : x ∉ Icc (a - m * h) b) :
    iterShift h m φ x = 0 := by
  induction m generalizing x with
  | zero => simp only [iterShift, Function.iterate_zero, id]; exact hφ x (by simpa using hx)
  | succ k ih =>
    rw [iterShift_succ]
    refine shiftIntegral_eq_zero_of_notMem hh (a := a - k * h) (b := b) (fun u hu => ih hu) ?_
    intro hm; apply hx; push_cast
    exact ⟨by linarith [hm.1], hm.2⟩

/-- The derivative of a forward difference is the forward difference of the derivative. -/
lemma deriv_fwdDiff {g : ℝ → ℝ} (hg : Differentiable ℝ g) (h : ℝ) :
    deriv (fwdDiff h g) = fwdDiff h (deriv g) := by
  funext x
  have h1 : HasDerivAt (fun y => g (y + h)) (deriv g (x + h)) x :=
    (hg (x + h)).hasDerivAt.comp_add_const x h
  exact (h1.sub (hg x).hasDerivAt).deriv

/-- Iterated derivatives commute with forward differences (smooth case). -/
lemma iteratedDeriv_fwdDiff {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h : ℝ) (k : ℕ) :
    iteratedDeriv k (fwdDiff h ψ) = fwdDiff h (iteratedDeriv k ψ) := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    exact deriv_fwdDiff (hψ.differentiable_iteratedDeriv k (by exact_mod_cast ENat.coe_lt_top k)) h

/-- **The m-th derivative of the m-fold shift integral is the m-th forward difference.** For smooth `φ`
and any step `h`, `(d/dx)^m (I_h^m φ) = Δ_h^m φ`. -/
theorem iteratedDeriv_iterShift (h : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (m : ℕ) :
    iteratedDeriv m (iterShift h m φ) = (fwdDiff h)^[m] φ := by
  induction m with
  | zero => simp [iterShift]
  | succ k ih =>
    rw [iterShift_succ, iteratedDeriv_succ', deriv_shiftIntegral h (contDiff_iterShift h k hφ).continuous,
      Function.iterate_succ_apply', ← ih]
    exact iteratedDeriv_fwdDiff (contDiff_iterShift h k hφ) h k

end C4c2


namespace C4c3
open C4c2

lemma continuous_fwdDiff (h : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) : Continuous (C4c2.fwdDiff h φ) :=
  (hφ.comp (continuous_add_const h)).sub hφ

lemma continuous_iterate_fwdDiff (h : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (m : ℕ) :
    Continuous ((C4c2.fwdDiff h)^[m] φ) := by
  induction m with
  | zero => simpa using hφ
  | succ k ih => rw [Function.iterate_succ_apply']; exact continuous_fwdDiff h ih

lemma hasCompactSupport_fwdDiff (h : ℝ) {φ : ℝ → ℝ} (hs : HasCompactSupport φ) :
    HasCompactSupport (C4c2.fwdDiff h φ) :=
  (hs.comp_homeomorph (Homeomorph.addRight h)).sub hs

/-- **One summation by parts.** `∫ e · Δ_h ρ = ∫ (Δ_{-h} e) · ρ`. -/
theorem integral_mul_fwdDiff {e ρ : ℝ → ℝ} (he : Continuous e) (hρ : Continuous ρ)
    (hs : HasCompactSupport ρ) (h : ℝ) :
    ∫ x, e x * C4c2.fwdDiff h ρ x = ∫ x, C4c2.fwdDiff (-h) e x * ρ x := by
  have i1 : Integrable (fun x => e x * ρ (x + h)) :=
    (he.mul (hρ.comp (continuous_add_const h))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hs.comp_homeomorph (Homeomorph.addRight h)))
  have i2 : Integrable (fun x => e x * ρ x) :=
    (he.mul hρ).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hs)
  have i3 : Integrable (fun x => e (x + -h) * ρ x) :=
    ((he.comp (continuous_add_const (-h))).mul hρ).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hs)
  have shift : ∫ x, e x * ρ (x + h) = ∫ x, e (x + -h) * ρ x := by
    have := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun y => e (y + -h) * ρ y) h
    simpa [add_neg_cancel_right] using this
  simp only [C4c2.fwdDiff, mul_sub, sub_mul]
  rw [integral_sub i1 i2, integral_sub i3 i2, shift]

/-- **m summations by parts.** `∫ e · Δ_h^m ρ = ∫ (Δ_{-h}^m e) · ρ`. -/
theorem integral_mul_iterate_fwdDiff {e ρ : ℝ → ℝ} (he : Continuous e) (hρ : Continuous ρ)
    (hs : HasCompactSupport ρ) (h : ℝ) (m : ℕ) :
    ∫ x, e x * (C4c2.fwdDiff h)^[m] ρ x = ∫ x, (C4c2.fwdDiff (-h))^[m] e x * ρ x := by
  induction m generalizing ρ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (continuous_fwdDiff h hρ) (hasCompactSupport_fwdDiff h hs),
      integral_mul_fwdDiff (continuous_iterate_fwdDiff (-h) he k) hρ hs h,
      Function.iterate_succ_apply']

end C4c3


namespace C4c3b
open C4c2

/-- Forward difference of a complex-valued function. -/
def fwdDiffC (h : ℝ) (e : ℝ → ℂ) (x : ℝ) : ℂ := e (x + h) - e x

lemma continuous_fwdDiffC (h : ℝ) {e : ℝ → ℂ} (he : Continuous e) : Continuous (fwdDiffC h e) :=
  (he.comp (continuous_add_const h)).sub he

lemma continuous_iterate_fwdDiffC (h : ℝ) {e : ℝ → ℂ} (he : Continuous e) (m : ℕ) :
    Continuous ((fwdDiffC h)^[m] e) := by
  induction m with
  | zero => simpa using he
  | succ k ih => rw [Function.iterate_succ_apply']; exact continuous_fwdDiffC h ih

/-- **One summation by parts, complex edge function** (in the form used by du Bois-Reymond, B4a):
`∫ (Δ_h ρ) · e = ∫ ρ · Δ_{-h} e`. -/
theorem integral_fwdDiff_mul {e : ℝ → ℂ} {ρ : ℝ → ℝ} (he : Continuous e) (hρ : Continuous ρ)
    (hs : HasCompactSupport ρ) (h : ℝ) :
    ∫ x, ((C4c2.fwdDiff h ρ x : ℝ) : ℂ) * e x = ∫ x, ((ρ x : ℝ) : ℂ) * fwdDiffC (-h) e x := by
  have hρc : Continuous fun x => ((ρ x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hρ
  have hsc : HasCompactSupport fun x => ((ρ x : ℝ) : ℂ) := hs.comp_left Complex.ofReal_zero
  have i1 : Integrable (fun x => ((ρ (x + h) : ℝ) : ℂ) * e x) :=
    ((hρc.comp (continuous_add_const h)).mul he).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (hsc.comp_homeomorph (Homeomorph.addRight h)))
  have i2 : Integrable (fun x => ((ρ x : ℝ) : ℂ) * e x) :=
    (hρc.mul he).integrable_of_hasCompactSupport (HasCompactSupport.mul_right hsc)
  have i3 : Integrable (fun x => ((ρ x : ℝ) : ℂ) * e (x + -h)) :=
    (hρc.mul (he.comp (continuous_add_const (-h)))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right hsc)
  have shift : ∫ x, ((ρ (x + h) : ℝ) : ℂ) * e x = ∫ x, ((ρ x : ℝ) : ℂ) * e (x + -h) := by
    have := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun y => ((ρ y : ℝ) : ℂ) * e (y + -h)) h
    simpa [add_neg_cancel_right] using this
  simp only [C4c2.fwdDiff, fwdDiffC, Complex.ofReal_sub, mul_sub, sub_mul]
  rw [integral_sub i1 i2, integral_sub i3 i2, shift]

/-- **m summations by parts, complex edge function.** `∫ (Δ_h^m ρ) · e = ∫ ρ · Δ_{-h}^m e`. -/
theorem integral_iterate_fwdDiff_mul {e : ℝ → ℂ} {ρ : ℝ → ℝ} (he : Continuous e) (hρ : Continuous ρ)
    (hs : HasCompactSupport ρ) (h : ℝ) (m : ℕ) :
    ∫ x, (((C4c2.fwdDiff h)^[m] ρ x : ℝ) : ℂ) * e x = ∫ x, ((ρ x : ℝ) : ℂ) * (fwdDiffC (-h))^[m] e x := by
  induction m generalizing ρ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (C4c3.continuous_fwdDiff h hρ) (C4c3.hasCompactSupport_fwdDiff h hs),
      integral_fwdDiff_mul (continuous_iterate_fwdDiffC (-h) he k) hρ hs h, Function.iterate_succ_apply']

end C4c3b


section C4e8part
open Set MeasureTheory

namespace C4e8
open C4c2 C4c3b

/-- **Summation by parts in the real variable, under a parameter integral.** -/
theorem integral_prod_iterate_fwdDiff {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {E : X × ℝ → ℂ} {Φ : X → ℝ → ℝ} (hE : ∀ p, Continuous fun u => E (p, u))
    (hΦ : ∀ p, Continuous (Φ p)) (hs : ∀ p, HasCompactSupport (Φ p)) (h : ℝ) (m : ℕ)
    (hint1 : Integrable (fun q : X × ℝ => E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ))
      (μ.prod volume))
    (hint2 : Integrable (fun q : X × ℝ =>
      ((Φ q.1 q.2 : ℝ) : ℂ) * (fwdDiffC (-h))^[m] (fun u => E (q.1, u)) q.2) (μ.prod volume)) :
    ∫ q, E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ) ∂(μ.prod volume) =
      ∫ q, ((Φ q.1 q.2 : ℝ) : ℂ) * (fwdDiffC (-h))^[m] (fun u => E (q.1, u)) q.2 ∂(μ.prod volume) := by
  rw [integral_prod _ hint1, integral_prod _ hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have e1 : (∫ u, E (p, u) * (((C4c2.fwdDiff h)^[m] (Φ p) u : ℝ) : ℂ)) =
      ∫ u, (((C4c2.fwdDiff h)^[m] (Φ p) u : ℝ) : ℂ) * E (p, u) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact mul_comm _ _
  exact e1.trans (integral_iterate_fwdDiff_mul (hE p) (hΦ p) (hs p) h m)

end C4e8
end C4e8part

#print axioms C4e8.integral_prod_iterate_fwdDiff
