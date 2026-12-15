import Mathlib
import Mathlib
/-! # C4c part 6: vanishing finite differences give the du Bois-Reymond hypothesis (camp 3, pure Mathlib)

Section `C4c6` (after the unchanged C4c parts 1-5): if a continuous `e : ℝ → ℂ` satisfies `Δ_{-h}^m e = 0` for
every step `h = 1/(k+1)`, then `∫ ψ^(m) · e = 0` for every smooth compactly supported real `ψ`
(`C4c6.integral_iteratedDeriv_mul_eq_zero`). This is exactly the hypothesis of the du Bois-Reymond lemma (B4a),
which then makes `e` a polynomial of degree `< m`.

Original part 5 header:

# C4c part 5: iterated shift integrals approximate h^m g uniformly (camp 3, pure Mathlib)

Section `C4c5` (after the unchanged C4c parts 1-4): for continuous compactly supported `g`, for every `ε > 0`
there is `δ > 0` with `|I_h^m g x - h^m g x| ≤ ε h^m` for all `0 ≤ h < δ` and all `x`
(`C4c5.iterShift_approx`). With part 4 (`Δ_h^m ψ = I_h^m ψ^(m)`) this gives `Δ_h^m ψ / h^m → ψ^(m)` uniformly.

Original part 4 header:

# C4c part 4: the m-th forward difference of a smooth function is an m-fold shift integral (camp 3, pure Mathlib)

Section `C4c4` (after the unchanged C4c parts 1-3b): for smooth `ψ` and any step `h`,
`Δ_h^m ψ = I_h^m (ψ^(m))` (`C4c4.iterate_fwdDiff_eq_iterShift`), where `I_h g x = ∫_0^h g (x + t) dt`.
Dividing by `h^m` and letting `h → 0` this is the route from vanishing finite differences of an edge value
to the du Bois-Reymond hypothesis `∫ e · ψ^(m) = 0`.

Original part 3b header:

# C4c part 3b: summation by parts against a complex-valued continuous function (camp 3, pure Mathlib)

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


namespace C4c4

/-- One forward difference of a smooth function is the shift integral of its derivative. -/
lemma fwdDiff_eq_shiftIntegral_deriv (h : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    C4c2.fwdDiff h ψ = C4c1.shiftIntegral h (deriv ψ) := by
  obtain ⟨hd, hc⟩ := contDiff_infty_iff_deriv.mp hψ
  funext x
  simp only [C4c2.fwdDiff, C4c1.shiftIntegral]
  rw [intervalIntegral.integral_comp_add_left (fun u => deriv ψ u) x,
    intervalIntegral.integral_deriv_eq_sub (fun y _ => hd y) (hc.continuous.intervalIntegrable _ _)]
  simp

/-- Forward differences commute with the shift integral. -/
lemma fwdDiff_shiftIntegral (h : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    C4c2.fwdDiff h (C4c1.shiftIntegral h g) = C4c1.shiftIntegral h (C4c2.fwdDiff h g) := by
  funext x
  simp only [C4c2.fwdDiff, C4c1.shiftIntegral]
  have hA : IntervalIntegrable (fun t => g (x + h + t)) MeasureTheory.volume 0 h :=
    (hg.comp (continuous_add_left (x + h))).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun t => g (x + t)) MeasureTheory.volume 0 h :=
    (hg.comp (continuous_add_left x)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hA hB]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  show g (x + h + t) - g (x + t) = g (x + t + h) - g (x + t)
  rw [add_right_comm]

lemma iterate_fwdDiff_shiftIntegral (h : ℝ) (m : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    (C4c2.fwdDiff h)^[m] (C4c1.shiftIntegral h g) =
      C4c1.shiftIntegral h ((C4c2.fwdDiff h)^[m] g) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, fwdDiff_shiftIntegral h hg,
      ih (C4c3.continuous_fwdDiff h hg)]

/-- **Finite differences as shift integrals.** For smooth `ψ` and any step `h`,
`Δ_h^m ψ = I_h^m (ψ^(m))`. -/
theorem iterate_fwdDiff_eq_iterShift (h : ℝ) (m : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    (C4c2.fwdDiff h)^[m] ψ = C4c2.iterShift h m (iteratedDeriv m ψ) := by
  induction m generalizing ψ with
  | zero => simp [C4c2.iterShift]
  | succ m ih =>
    obtain ⟨_, hc⟩ := contDiff_infty_iff_deriv.mp hψ
    rw [Function.iterate_succ_apply, fwdDiff_eq_shiftIntegral_deriv h hψ,
      iterate_fwdDiff_shiftIntegral h m hc.continuous, ih hc, iteratedDeriv_succ',
      C4c2.iterShift_succ]

end C4c4

namespace C4c5
open C4c1

lemma continuous_shiftIntegral (h : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (shiftIntegral h f) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_shiftIntegral h hf x).continuousAt

lemma continuous_iterShift (h : ℝ) (m : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (C4c2.iterShift h m f) := by
  induction m with
  | zero => simpa [C4c2.iterShift] using hf
  | succ k ih => rw [C4c2.iterShift_succ]; exact continuous_shiftIntegral h ih

/-- A shift integral over `[0, h]` of a function bounded by `M` is bounded by `M h`. -/
lemma abs_shiftIntegral_le {h M : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ M) (x : ℝ) :
    |shiftIntegral h f x| ≤ M * h := by
  have hb : ∀ t ∈ Set.uIoc (0:ℝ) h, ‖f (x + t)‖ ≤ M := fun t _ => by
    rw [Real.norm_eq_abs]; exact hf (x + t)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa [shiftIntegral, Real.norm_eq_abs, abs_of_nonneg hh] using this

lemma shiftIntegral_sub_mul (h : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    shiftIntegral h g x - h * g x = ∫ t in (0:ℝ)..h, (g (x + t) - g x) := by
  unfold shiftIntegral
  have hA : IntervalIntegrable (fun t => g (x + t)) MeasureTheory.volume 0 h :=
    (hg.comp (continuous_const_add x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hA intervalIntegrable_const]
  simp

/-- One shift integral of a uniformly continuous function is `h g(x)` up to `ε h`, uniformly in `x`. -/
lemma shiftIntegral_approx {g : ℝ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ h, 0 ≤ h → h < δ → ∀ x, |shiftIntegral h g x - h * g x| ≤ ε * h := by
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuous_iff.mp (hs.uniformContinuous_of_continuous hg) ε hε
  refine ⟨δ, hδ, fun h hh hhδ x => ?_⟩
  rw [shiftIntegral_sub_mul h hg x]
  have hb : ∀ t ∈ Set.uIoc (0:ℝ) h, ‖g (x + t) - g x‖ ≤ ε := by
    intro t ht
    rw [Set.uIoc_of_le hh] at ht
    have hd : dist (x + t) x < δ := by
      rw [Real.dist_eq]; simp [abs_of_pos ht.1]; linarith [ht.2]
    rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (hU hd).le
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa [Real.norm_eq_abs, abs_of_nonneg hh] using this

/-- **Uniform approximation by iterated shift integrals.** For continuous compactly supported `g`,
`I_h^m g = h^m g + o(h^m)` uniformly in `x` as `h → 0⁺`. -/
theorem iterShift_approx {g : ℝ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ h, 0 ≤ h → h < δ → ∀ x,
      |C4c2.iterShift h m g x - h ^ m * g x| ≤ ε * h ^ m := by
  induction m generalizing ε with
  | zero => exact ⟨1, one_pos, fun h _ _ x => by simp [C4c2.iterShift, hε.le]⟩
  | succ m ih =>
    obtain ⟨δ1, hδ1, h1⟩ := ih (half_pos hε)
    obtain ⟨δ2, hδ2, h2⟩ := shiftIntegral_approx hg hs (half_pos hε)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun h hh hhδ x => ?_⟩
    have hc : Continuous (C4c2.iterShift h m g) := continuous_iterShift h m hg
    have key : C4c2.iterShift h (m + 1) g x - h ^ (m + 1) * g x =
        shiftIntegral h (fun y => C4c2.iterShift h m g y - h ^ m * g y) x
          + h ^ m * (shiftIntegral h g x - h * g x) := by
      rw [C4c2.iterShift_succ]
      unfold shiftIntegral
      beta_reduce
      have hA : IntervalIntegrable (fun t => C4c2.iterShift h m g (x + t)) MeasureTheory.volume 0 h :=
        (hc.comp (continuous_const_add x)).intervalIntegrable _ _
      have hB : IntervalIntegrable (fun t => h ^ m * g (x + t)) MeasureTheory.volume 0 h :=
        (continuous_const.mul (hg.comp (continuous_const_add x))).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hA hB, intervalIntegral.integral_const_mul]
      ring
    rw [key]
    have hpow : 0 ≤ h ^ m := pow_nonneg hh m
    have b1 := abs_shiftIntegral_le hh
      (fun y => h1 h hh (lt_of_lt_of_le hhδ (min_le_left _ _)) y) x
    have b2 := h2 h hh (lt_of_lt_of_le hhδ (min_le_right _ _)) x
    calc |shiftIntegral h (fun y => C4c2.iterShift h m g y - h ^ m * g y) x
            + h ^ m * (shiftIntegral h g x - h * g x)|
        ≤ |shiftIntegral h (fun y => C4c2.iterShift h m g y - h ^ m * g y) x|
            + |h ^ m * (shiftIntegral h g x - h * g x)| := abs_add_le _ _
      _ ≤ ε / 2 * h ^ m * h + h ^ m * (ε / 2 * h) := by
          rw [abs_mul, abs_of_nonneg hpow]
          exact add_le_add b1 (mul_le_mul_of_nonneg_left b2 hpow)
      _ = ε * h ^ (m + 1) := by ring

end C4c5

namespace C4c6

lemma hasCompactSupport_iteratedDeriv {ψ : ℝ → ℝ} (hs : HasCompactSupport ψ) (m : ℕ) :
    HasCompactSupport (iteratedDeriv m ψ) := by
  induction m with
  | zero => simpa using hs
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma exists_Icc_of_hasCompactSupport {g : ℝ → ℝ} (hs : HasCompactSupport g) :
    ∃ a b : ℝ, ∀ u, u ∉ Set.Icc a b → g u = 0 := by
  obtain ⟨a, ha⟩ := hs.isCompact.bddBelow
  obtain ⟨b, hb⟩ := hs.isCompact.bddAbove
  exact ⟨a, b, fun u hu => image_eq_zero_of_notMem_tsupport fun hu' => hu ⟨ha hu', hb hu'⟩⟩

/-- **Vanishing finite differences give the du Bois-Reymond hypothesis.** If a continuous `e : ℝ → ℂ` has
`Δ_{-h}^m e = 0` for every step `h = 1/(k+1)`, then `∫ ψ^(m) · e = 0` for every smooth compactly supported
real `ψ`. -/
theorem integral_iteratedDeriv_mul_eq_zero {e : ℝ → ℂ} (he : Continuous e) (m : ℕ)
    (hΔ : ∀ k : ℕ, (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] e = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∫ x, ((iteratedDeriv m ψ x : ℝ) : ℂ) * e x = 0 := by
  have hg : Continuous (iteratedDeriv m ψ) :=
    hψ.continuous_iteratedDeriv m (by exact_mod_cast le_of_lt (ENat.coe_lt_top m))
  have hgs : HasCompactSupport (iteratedDeriv m ψ) := hasCompactSupport_iteratedDeriv hs m
  obtain ⟨a, b, hab⟩ := exists_Icc_of_hasCompactSupport hgs
  set g := iteratedDeriv m ψ with hgdef
  set I := ∫ x, ((g x : ℝ) : ℂ) * e x with hIdef
  have hzero : ∀ k : ℕ, ∫ x, ((C4c2.iterShift (1 / ((k : ℝ) + 1)) m g x : ℝ) : ℂ) * e x = 0 := by
    intro k
    rw [hgdef, ← C4c4.iterate_fwdDiff_eq_iterShift _ m hψ,
      C4c3b.integral_iterate_fwdDiff_mul he hψ.continuous hs, hΔ k]
    simp
  have hC : 0 ≤ ∫ x in Set.Icc (a - m) b, ‖e x‖ :=
    setIntegral_nonneg measurableSet_Icc (fun _ _ => norm_nonneg _)
  have main : ∀ ε > 0, ‖I‖ ≤ ε * ∫ x in Set.Icc (a - m) b, ‖e x‖ := by
    intro ε hε
    obtain ⟨δ, hδ, happ⟩ := C4c5.iterShift_approx hg hgs m hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) (lt_min hδ one_pos)
    set h : ℝ := 1 / ((k : ℝ) + 1) with hhdef
    have hh0 : 0 < h := by rw [hhdef]; positivity
    have hpos : 0 < h ^ m := pow_pos hh0 m
    have hle1 : h ≤ 1 := (lt_of_lt_of_le hk (min_le_right _ _)).le
    have hlt : h < δ := lt_of_lt_of_le hk (min_le_left _ _)
    have hz := hzero k
    try rw [← hhdef] at hz
    have hsupp : ∀ x, x ∉ Set.Icc (a - m) b → C4c2.iterShift h m g x = 0 := by
      intro x hx
      refine C4c2.iterShift_eq_zero_of_notMem hh0.le hab m (fun hx' => hx ⟨?_, hx'.2⟩)
      have : (m : ℝ) * h ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) hle1
      linarith [hx'.1]
    have hgsupp : ∀ x, x ∉ Set.Icc (a - m) b → g x = 0 := by
      intro x hx
      refine hab x (fun hx' => hx ⟨?_, hx'.2⟩)
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [hx'.1]
    have hcI : Continuous (C4c2.iterShift h m g) := C4c5.continuous_iterShift h m hg
    have i1 : Integrable (fun x => ((g x : ℝ) : ℂ) * e x) :=
      ((Complex.continuous_ofReal.comp hg).mul he).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_right (hgs.comp_left Complex.ofReal_zero))
    have i2 : Integrable (fun x => ((C4c2.iterShift h m g x / h ^ m : ℝ) : ℂ) * e x) := by
      refine ((Complex.continuous_ofReal.comp (hcI.div_const _)).mul he).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_Icc (a := a - m) (b := b))
          (fun x (hx : x ∉ Set.Icc (a - m) b) => ?_))
      simp [hsupp x hx]
    have eq : I = ∫ x, (((g x - C4c2.iterShift h m g x / h ^ m : ℝ)) : ℂ) * e x := by
      have h3 : ∫ x, ((C4c2.iterShift h m g x / h ^ m : ℝ) : ℂ) * e x
          = ((h ^ m)⁻¹ : ℂ) * ∫ x, ((C4c2.iterShift h m g x : ℝ) : ℂ) * e x := by
        rw [← integral_const_mul]; congr 1; funext x; push_cast; ring
      simp only [Complex.ofReal_sub, sub_mul]
      rw [integral_sub i1 i2, h3, hz, mul_zero, sub_zero]
    have hon : IntegrableOn (fun x => ε * ‖e x‖) (Set.Icc (a - m) b) :=
      (continuous_const.mul he.norm).integrableOn_Icc
    have hint : Integrable (Set.indicator (Set.Icc (a - m) b) (fun x => ε * ‖e x‖)) :=
      hon.integrable_indicator measurableSet_Icc
    have hbound : ∀ x, ‖(((g x - C4c2.iterShift h m g x / h ^ m : ℝ)) : ℂ) * e x‖
        ≤ Set.indicator (Set.Icc (a - m) b) (fun x => ε * ‖e x‖) x := by
      intro x
      by_cases hx : x ∈ Set.Icc (a - m) b
      · rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hx1 := happ h hh0.le hlt x
        rw [show g x - C4c2.iterShift h m g x / h ^ m
            = -(C4c2.iterShift h m g x - h ^ m * g x) / h ^ m by field_simp <;> ring,
          abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
        exact hx1
      · rw [Set.indicator_of_notMem hx, hsupp x hx, hgsupp x hx]; simp
    calc ‖I‖ = ‖∫ x, (((g x - C4c2.iterShift h m g x / h ^ m : ℝ)) : ℂ) * e x‖ := by rw [eq]
      _ ≤ ∫ x, Set.indicator (Set.Icc (a - m) b) (fun x => ε * ‖e x‖) x :=
          norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hbound)
      _ = ε * ∫ x in Set.Icc (a - m) b, ‖e x‖ := by
          rw [integral_indicator measurableSet_Icc]; exact integral_const_mul ε _
  have hnp : ‖I‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set C := ∫ x in Set.Icc (a - m) b, ‖e x‖
    have hC1 : (0 : ℝ) < 2 * (C + 1) := by linarith
    have h1 := main (‖I‖ / (2 * (C + 1))) (div_pos hpos hC1)
    have h2 : ‖I‖ / (2 * (C + 1)) * C < ‖I‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hC1]
      nlinarith [mul_pos hpos (by linarith : (0 : ℝ) < C + 2)]
    linarith
  exact norm_le_zero_iff.mp hnp

end C4c6

#print axioms C4c6.integral_iteratedDeriv_mul_eq_zero
