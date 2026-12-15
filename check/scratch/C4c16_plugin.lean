import Mathlib
/-! # C4c part 16: interval edge pairing ⇒ a.e. polynomial edge value (gap (c') abstract plug-in; camp 3, pure Mathlib)

Contents: the C4c15 accepted file unchanged (minus import/`#print`), the C4c14 accepted section unchanged (minus
import/`#print`), then section C4c16:
* `C4c16.ae_exists_poly_of_interval_pairing`: edge values `e0 p` continuous on `[A, B]`, jointly strongly measurable
  on `E × ℝ`, bounded by a locally integrable `M p` on `[A, B]`, whose INTERVAL pairings (C4am's shape) vanish against
  all `f(p) φ^(m)(x)` ⇒ for a.e. `p`, `e0 p` is a polynomial of degree `< m` on `Ioo A B`. -/
/-! # C4c part 15: local integrability of the finite differences on the product (gap (b); camp 3, pure Mathlib)

Contents: the C4c13 accepted file unchanged (minus import/`#print`), then section C4c15:
* `C4c15.iterate_fwdDiffC_meas_bound`: `(p,u) ↦ e p u` strongly measurable and `‖e p u‖ ≤ M p` ⇒ the same for
  `Δ_c^m e` with bound `2^m M p`.
* `C4c15.locallyIntegrable_of_bound`: strongly measurable `F` on `E × ℝ` with `‖F q‖ ≤ M q.1`, `M` locally integrable
  ⇒ `F` locally integrable on `μ.prod volume`.
* `C4c15.locallyIntegrable_iterate_fwdDiffC`: the `hint` hypothesis of C4c12/C4c13 from a measurable, `M`-bounded `e`. -/
/-! # C4c part 13: from the edge pairing identity to C4c12's local tensor tests (camp 3, pure Mathlib)

Contents: the C4c12 file unchanged (minus import/`#print`), then section C4c13:
* `C4c13.integral_mul_iterate_fwdDiffC_eq`: summation by parts, `∫ g · Δ_{-h}^m e = ∫ (I_h^m g)^(m) · e`.
* `C4c13.tsupport_iterShift_subset`: `tsupport g ⊆ Ioo (A + m h) B`, `h ≥ 0` ⇒ `tsupport (I_h^m g) ⊆ Ioo A B`.
* `C4c13.htest_of_pairing`: if `∫ f(p) ∫ φ^(m) e_p = 0` for all smooth c.s. `f` and all smooth `φ` with
  `tsupport φ ⊆ Ioo A B`, then C4c12's hypothesis `htest` holds (Fubini on the local-integrable product).
* `C4c13.ae_exists_poly_of_pairing`: combined with C4c12: for a.e. parameter, `e p` is a polynomial on `Ioo A B`. -/
/-! # C4c part 12: local tensor tests ⇒ a.e. polynomial on an interval (camp 3, pure Mathlib)

Contents: the C4c10 file unchanged (minus import/`#print`), the C4c11 section unchanged, then section C4c12:
* `C4c12.ae_exists_poly_of_local_tensor`: if for each step `h = 1/(k+1)` the difference `Δ_{-h}^m e_p(u)` is locally
  integrable on (parameter, u) and pairs to zero with all tensor tests `f(p) g(u)`, `tsupport g ⊆ Ioo (A + m h) B`,
  then for a.e. parameter `e p` is a polynomial of degree `< m` on `Ioo A B`. -/
/-! # C4c part 10: local a.e. swap + local polynomial step (camp 3, pure Mathlib)

Contents: the C4c9 accepted file unchanged (minus its import/`#print` lines), then section C4c10:
* `C4c10.exists_poly_of_local_fwdDiff`: if for every step `h = 1/(k+1)` the backward difference
  `Δ_{-h}^m e` vanishes on `Ioo (A + m h) B` (the points where it only uses values inside `Ioo A B`),
  then `e` is a polynomial of degree `< m` on `Ioo A B` (C4c9 + B4a; no information outside the interval).
* `C4c10.ae_forall_local_of_ae_prod`: local a.e. swap: a.e. on (parameter, u) with `u` in the shrunken
  interval ⇒ for a.e. parameter, for all steps, everywhere on the shrunken interval (continuity).
* `C4c10.ae_exists_poly_local_of_ae_prod`: combination: for a.e. parameter, `e p` is a polynomial on `Ioo A B`.
Not yet here: deriving the a.e.-on-product hypothesis from LOCAL tensor tests (B3c+ on an open subset). -/
/-! # C4c part 9: the du Bois-Reymond step from finite differences that vanish only LOCALLY (camp 3, pure Mathlib)

Contents: the C4c8 accepted file unchanged (minus its import/`#print` lines), then section C4c9:
* `C4c9.integral_iteratedDeriv_mul_eq_zero_of_frequently`: as `C4c6.integral_iteratedDeriv_mul_eq_zero`, but the
  difference `Δ_{-1/(k+1)}^m e` only has to pair to zero with `ψ` itself, and only for infinitely many `k`.
* `C4c9.integral_iteratedDeriv_mul_eq_zero_of_tsupport`: enough that `Δ_{-1/(k+1)}^m e = 0` on `tsupport ψ` for
  infinitely many `k` (the shape an interval-local edge identity gives). -/
/-! # C4c part 8: the a.e. swap of step (iv) (camp 3, pure Mathlib)

Contents: the C4c7 accepted file unchanged (minus its import/`#print` lines), the B3c+ accepted file unchanged
(minus its import/`#print` lines), then section C4c8:
* `C4c8.ae_forall_iterate_fwdDiffC_eq_zero_of_ae_prod`: if for each step `h = 1/(k+1)` the `m`-th difference
  of the parametrised function `e p` vanishes a.e. on (parameter, u), then for a.e. parameter it vanishes
  identically for every step (countable intersection, `Measure.ae_ae_of_ae_prod`, continuity in `u`).
* `C4c8.ae_forall_iterate_fwdDiffC_eq_zero_of_tensor`: the same from tensor tests (B3c+).
* `C4c8.ae_exists_poly_of_tensor`: then for a.e. parameter, `e p` is a polynomial of degree `< m` on every
  open interval (C4c7).
Local integrability of the differences on the product is still a HYPOTHESIS here. -/
/-! # C4c part 7: vanishing finite differences force a polynomial (camp 3, pure Mathlib)

Section `C4c7` (after the unchanged C4c parts 1-6 and the unchanged du Bois-Reymond file B4a): a continuous
`e : ℝ → ℂ` with `Δ_{-h}^m e = 0` for every `h = 1/(k+1)` is, on every open interval, a polynomial of degree
`< m` (`C4c7.exists_poly_of_iterate_fwdDiff_eq_zero`).

Original part 6 header:

# C4c part 6: vanishing finite differences give the du Bois-Reymond hypothesis (camp 3, pure Mathlib)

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

-- The du Bois-Reymond lemma (B4a), copied unchanged.

open MeasureTheory Set
open scoped ContDiff

theorem ContDiff.iteratedDeriv {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv m h

theorem Continuous.ofReal {α : Type*} [TopologicalSpace α] {f : α → ℝ} (h : Continuous f) :
    Continuous (fun x => (f x : ℂ)) :=
  Complex.continuous_ofReal.comp h

theorem ContinuousAt.ofReal {α : Type*} [TopologicalSpace α] {f : α → ℝ} {x : α}
    (h : ContinuousAt f x) : ContinuousAt (fun x => (f x : ℂ)) x :=
  Complex.continuous_ofReal.continuousAt.comp h

theorem HasCompactSupport.ofReal {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (h : HasCompactSupport f) : HasCompactSupport (fun x => (f x : ℂ)) :=
  h.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero

namespace B4a

private lemma cd_at {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    ContDiffAt ℝ n f x :=
  (contDiff_infty.mp h n).contDiffAt

private lemma tsupp_iter {f : ℝ → ℝ} :
    ∀ m : ℕ, tsupport (iteratedDeriv m f) ⊆ tsupport f
  | 0 => by simp
  | m + 1 => by
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans (tsupp_iter m)

private lemma zero_of_not_tsupport {f : ℝ → ℝ} {x : ℝ} (h : x ∉ tsupport f) : f x = 0 := by
  by_contra hne
  exact h (subset_closure hne)

private lemma tsupport_sub {f g : ℝ → ℝ} : tsupport (f - g) ⊆ tsupport f ∪ tsupport g := by
  refine closure_minimal ?_ ((isClosed_tsupport f).union (isClosed_tsupport g))
  intro x hx
  by_contra h
  simp only [Set.mem_union, not_or] at h
  exact hx (by simp [Pi.sub_apply, zero_of_not_tsupport h.1, zero_of_not_tsupport h.2])

private lemma hcs_sub {f g : ℝ → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (f - g) :=
  (hf.isCompact.union hg.isCompact).of_isClosed_subset (isClosed_tsupport _) tsupport_sub

private lemma hcs_iter {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∀ m : ℕ, HasCompactSupport (iteratedDeriv m f)
  | 0 => by simpa using hf
  | m + 1 => by
    rw [iteratedDeriv_succ]
    exact (hcs_iter hf m).deriv

private lemma exists_bump_in_ioo {A B : ℝ} (hAB : A < B) :
    ∃ χ₀ : ℝ → ℝ, ContDiff ℝ ∞ χ₀ ∧ HasCompactSupport χ₀ ∧
      tsupport χ₀ ⊆ Ioo A B ∧ ∫ x, χ₀ x = 1 := by
  let b : ContDiffBump ((A + B) / 2) :=
    ⟨(B - A) / 6, (B - A) / 3, by linarith, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.integral_normed⟩
  have hr : b.rOut = (B - A) / 3 := rfl
  rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc]
  intro x hx
  rcases hx with ⟨h1, h2⟩
  exact ⟨by linarith [hr], by linarith [hr]⟩

private lemma exists_antideriv_of_zero_integral {A B : ℝ}
    {θ : ℝ → ℝ} (hθ_diff : ContDiff ℝ ∞ θ) (hθ_supp : HasCompactSupport θ)
    (hθ_sub : tsupport θ ⊆ Ioo A B) (hθ_int : ∫ x, θ x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo A B ∧ ∀ x, HasDerivAt ψ (θ x) x := by
  by_cases hne : (tsupport θ).Nonempty
  · have hcomp : IsCompact (tsupport θ) := hθ_supp.isCompact
    let a : ℝ := sInf (tsupport θ)
    let b : ℝ := sSup (tsupport θ)
    have ha_mem : a ∈ tsupport θ := hcomp.sInf_mem hne
    have hb_mem : b ∈ tsupport θ := hcomp.sSup_mem hne
    have h_ab : a ≤ b := csInf_le hcomp.bddBelow hb_mem
    have hA_lt_a : A < a := (hθ_sub ha_mem).1
    have hb_lt_B : b < B := (hθ_sub hb_mem).2
    have h_supp_ab : tsupport θ ⊆ Icc a b :=
      fun x hx => ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩
    have h_zero_of_not_mem : ∀ x ∉ Icc a b, θ x = 0 := by
      intro x hx
      by_contra hθx
      exact hx (h_supp_ab (subset_closure hθx))
    let ψ : ℝ → ℝ := fun x => ∫ t in (A - 1)..x, θ t
    have h_deriv_at : ∀ x, HasDerivAt ψ (θ x) x := fun x =>
      (hθ_diff.continuous.integral_hasStrictDerivAt (A - 1) x).hasDerivAt
    have h_diff : Differentiable ℝ ψ := fun x => (h_deriv_at x).differentiableAt
    have h_smooth : ContDiff ℝ ∞ ψ := by
      rw [contDiff_infty_iff_deriv]
      refine ⟨h_diff, ?_⟩
      have h_eq : deriv ψ = θ := funext fun x => (h_deriv_at x).deriv
      simpa [h_eq] using hθ_diff
    have h_psi_support : Function.support ψ ⊆ Icc a b := by
      intro x hx
      by_contra hx_icc
      simp only [Set.mem_Icc, not_and_or, not_le] at hx_icc
      rcases hx_icc with hx_lt_a | hx_gt_b
      · have h_psi_zero : ψ x = 0 := by
          dsimp [ψ]
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
          · simp
          intro t ht
          rw [Set.mem_uIcc] at ht
          apply h_zero_of_not_mem
          rintro ⟨ht1, _⟩
          rcases ht with ht | ht <;> linarith [ht.1, ht.2]
        exact hx h_psi_zero
      · have h_split : ψ x = (∫ t in (A - 1)..b, θ t) + (∫ t in b..x, θ t) := by
          dsimp [ψ]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hθ_diff.continuous.intervalIntegrable (A - 1) b)
            (hθ_diff.continuous.intervalIntegrable b x)).symm
        have h_left_zero : ∫ t in (A - 1)..b, θ t = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith),
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
              h_zero_of_not_mem t (fun h' => ht (Set.mem_Ioc.mpr ⟨by linarith [h'.1], h'.2⟩))), hθ_int]
        have h_right_zero : ∫ t in b..x, θ t = 0 := by
          rw [intervalIntegral.integral_of_le hx_gt_b.le]
          exact setIntegral_eq_zero_of_forall_eq_zero (fun t ht =>
            h_zero_of_not_mem t (fun h' => by linarith [h'.2, ht.1]))
        have h_psi_zero : ψ x = 0 := by linarith
        exact hx h_psi_zero
    have h_tsup : tsupport ψ ⊆ Ioo A B := by
      intro x hx
      have hx_icc : x ∈ Icc a b := closure_minimal h_psi_support isClosed_Icc hx
      exact ⟨by linarith [hx_icc.1], by linarith [hx_icc.2]⟩
    have h_csupp : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc h_psi_support
    exact ⟨ψ, h_smooth, h_csupp, h_tsup, h_deriv_at⟩
  · refine ⟨fun _ => 0, contDiff_const,
    HasCompactSupport.of_support_subset_isCompact isCompact_empty (fun x hx => hx rfl), ?_, fun x => ?_⟩
    · simp [tsupport]
    · have hθx : θ x = 0 := by
        by_contra hne_x
        exact hne ⟨x, subset_closure hne_x⟩
      simpa [hθx] using hasDerivAt_const x (0 : ℝ)

private lemma eqOn_zero_of_integral_contDiff_mul_eq_zero {A B : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, (φ x : ℂ) * u x = 0) :
    ∀ x ∈ Ioo A B, u x = 0 := by
  have hae : ∀ᵐ x ∂volume, x ∈ Ioo A B → u x = 0 := by
    refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
      (hu.locallyIntegrableOn measurableSet_Ioo) ?_
    intro g hg hcg hsub
    simpa [Complex.real_smul] using h g hg hcg hsub
  have hae_res : u =ᵐ[volume.restrict (Ioo A B)] 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mpr hae
  have heq : EqOn u 0 (Ioo A B) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae_res isOpen_Ioo hu continuousOn_const
  intro x hx
  exact heq hx

private lemma integrable_bump_mul_continuousOn {A B : ℝ} {χ₀ : ℝ → ℝ} {u : ℝ → ℂ}
    (hχ₀_diff : ContDiff ℝ ∞ χ₀) (hχ₀_supp : HasCompactSupport χ₀)
    (hχ₀_sub : tsupport χ₀ ⊆ Ioo A B) (hu : ContinuousOn u (Ioo A B)) :
    Integrable (fun x : ℝ => (χ₀ x : ℂ) * u x) := by
  let f : ℝ → ℂ := fun x => (χ₀ x : ℂ) * (if hx : x ∈ Ioo A B then u x else 0)
  have hf_eq : (fun x : ℝ => (χ₀ x : ℂ) * u x) = f := by
    ext x
    by_cases hx : x ∈ Ioo A B
    · simp only [f]
      rw [dif_pos hx]
    · have hχ_zero : χ₀ x = 0 := by
        by_contra hne
        exact hx (hχ₀_sub (subset_closure hne))
      simp [f, hχ_zero]
  rw [hf_eq]
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ioo A B
    · have h_ev : f =ᶠ[nhds x] fun y => (χ₀ y : ℂ) * u y := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        simp only [f]
        rw [dif_pos hy]
      rw [continuousAt_congr h_ev]
      exact (hχ₀_diff.continuous.continuousAt.ofReal).mul (hu.continuousAt (isOpen_Ioo.mem_nhds hx))
    · have h_ev : f =ᶠ[nhds x] fun _ => 0 := by
        have h_open : IsOpen (tsupport χ₀)ᶜ := isClosed_tsupport χ₀ |>.isOpen_compl
        have hx_mem : x ∈ (tsupport χ₀)ᶜ := fun h => hx (hχ₀_sub h)
        filter_upwards [h_open.mem_nhds hx_mem] with y hy
        have hy_zero : χ₀ y = 0 := by
          by_contra hne
          exact hy (subset_closure hne)
        simp [f, hy_zero]
      rw [continuousAt_congr h_ev]
      exact continuousAt_const
  · refine hχ₀_supp.mono ?_
    intro x hx
    by_contra hne
    have hχ_zero : χ₀ x = 0 := by
      by_contra hne2
      exact hne hne2
    exact hx (by simp [f, hχ_zero])

/-- Part 1 (base case, du Bois-Reymond): weak derivative zero ⇒ constant. -/
theorem exists_const_of_integral_deriv_mul_eq_zero {A B : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, ((deriv φ x : ℝ) : ℂ) * u x = 0) :
    ∃ c : ℂ, ∀ x ∈ Ioo A B, u x = c := by
  by_cases hAB : A < B
  · obtain ⟨χ₀, hχ₀_diff, hχ₀_supp, hχ₀_sub, hχ₀_int⟩ := exists_bump_in_ioo hAB
    let c : ℂ := ∫ x, (χ₀ x : ℂ) * u x
    have hint_χu : Integrable (fun x : ℝ => (χ₀ x : ℂ) * u x) :=
      integrable_bump_mul_continuousOn hχ₀_diff hχ₀_supp hχ₀_sub hu
    have h_zero_diff : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
        ∫ x, (φ x : ℂ) * (u x - c) = 0 := by
      intro φ hφ_diff hφ_supp hφ_sub
      let θ : ℝ → ℝ := fun x => φ x - (∫ t, φ t) * χ₀ x
      have hθ_diff : ContDiff ℝ ∞ θ :=
        hφ_diff.sub (contDiff_const.mul hχ₀_diff)
      have hθ_supp : HasCompactSupport θ :=
        hcs_sub hφ_supp (hχ₀_supp.mul_left (f := fun _ => (∫ t, φ t)))
      have hθ_sub : tsupport θ ⊆ Ioo A B := by
        intro x hx
        have h_or : x ∈ tsupport φ ∨ x ∈ tsupport (fun t => (∫ s, φ s) * χ₀ t) := by
          have : θ = φ - fun t => (∫ s, φ s) * χ₀ t := rfl
          rw [this] at hx
          exact tsupport_sub hx
        rcases h_or with h1 | h2
        · exact hφ_sub h1
        · exact hχ₀_sub (tsupport_mul_subset_right h2)
      have hint_φ : Integrable φ := hφ_diff.continuous.integrable_of_hasCompactSupport hφ_supp
      have hint_χ₀ : Integrable χ₀ := hχ₀_diff.continuous.integrable_of_hasCompactSupport hχ₀_supp
      have hθ_int : ∫ x, θ x = 0 := by
        dsimp [θ]
        rw [integral_sub hint_φ (hint_χ₀.const_mul _), integral_const_mul, hχ₀_int, mul_one,
          sub_self]
      obtain ⟨ψ, hψ_diff, hψ_supp, hψ_sub, hψ_deriv⟩ :=
        exists_antideriv_of_zero_integral hθ_diff hθ_supp hθ_sub hθ_int
      have h_deriv_eq : deriv ψ = θ := funext fun x => (hψ_deriv x).deriv
      have hθu : ∫ x, (θ x : ℂ) * u x = 0 := by
        have := h ψ hψ_diff hψ_supp hψ_sub
        simpa [h_deriv_eq] using this
      have hint_φu : Integrable (fun x : ℝ => (φ x : ℂ) * u x) :=
        integrable_bump_mul_continuousOn hφ_diff hφ_supp hφ_sub hu
      have hθu_expand : ∫ x, (θ x : ℂ) * u x =
          (∫ x, (φ x : ℂ) * u x) - ((∫ t, φ t : ℝ) : ℂ) * c := by
        have h_pt : (fun x : ℝ => (θ x : ℂ) * u x) =
            fun x => (φ x : ℂ) * u x - ((∫ t, φ t : ℝ) : ℂ) * ((χ₀ x : ℂ) * u x) := by
          ext x
          dsimp [θ]
          push_cast
          ring
        rw [h_pt, integral_sub hint_φu (hint_χu.const_mul _), integral_const_mul]
      have h_φu_eq : ∫ x, (φ x : ℂ) * u x = ((∫ t, φ t : ℝ) : ℂ) * c := by
        rw [hθu_expand] at hθu
        exact sub_eq_zero.mp hθu
      have hint_φc : Integrable (fun x : ℝ => (φ x : ℂ) * c) :=
        (hint_φ.ofReal).mul_const c
      have h_φc_eq : ∫ x, (φ x : ℂ) * c = ((∫ t, φ t : ℝ) : ℂ) * c := by
        rw [integral_mul_const, integral_complex_ofReal]
      have h_pt2 : (fun x : ℝ => (φ x : ℂ) * (u x - c)) =
          fun x => (φ x : ℂ) * u x - (φ x : ℂ) * c := by
        ext x
        ring
      rw [h_pt2, integral_sub hint_φu hint_φc, h_φu_eq, h_φc_eq, sub_self]
    have hu_sub_c : ContinuousOn (fun x => u x - c) (Ioo A B) :=
      hu.sub continuousOn_const
    have h_zero : ∀ x ∈ Ioo A B, u x - c = 0 :=
      eqOn_zero_of_integral_contDiff_mul_eq_zero hu_sub_c h_zero_diff
    exact ⟨c, fun x hx => sub_eq_zero.mp (h_zero x hx)⟩
  · exact ⟨0, fun x hx => by simp at hx; linarith⟩

private lemma integral_iteratedDeriv_mul_pow_eq {φ : ℝ → ℝ}
    (hφ_diff : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    ∀ k : ℕ, ∫ x : ℝ, ((iteratedDeriv k φ x : ℝ) : ℂ) * (x : ℂ) ^ k =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * ∫ x : ℝ, (φ x : ℂ)
  | 0 => by simp
  | k + 1 => by
    let g : ℝ → ℝ := fun x => iteratedDeriv k φ x
    have hg_diff : ContDiff ℝ ∞ g := hφ_diff.iteratedDeriv k
    have hg_d : Differentiable ℝ g := (contDiff_infty_iff_deriv.mp hg_diff).1
    have hgs : HasCompactSupport g := hcs_iter hφ_supp k
    have hdg_cont : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg_diff).2.continuous
    let f : ℝ → ℝ := fun x => g x * x ^ (k + 1)
    have hf_hasDeriv : ∀ x, HasDerivAt f (deriv f x) x := by
      intro x
      exact (((hg_d x).hasDerivAt.mul (hasDerivAt_pow (k + 1) x)).differentiableAt).hasDerivAt
    have hf_cont : Continuous f := hg_diff.continuous.mul (continuous_pow (k + 1))
    have hf_supp : HasCompactSupport f := hgs.mul_right (f' := fun x : ℝ => x ^ (k + 1))
    have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_supp
    have hderiv_f_cont : Continuous (deriv f) := by
      have h_eq : deriv f = fun x => deriv g x * x ^ (k + 1) + g x * ((k + 1 : ℝ) * x ^ k) := by
        ext x
        have h0 := ((hg_d x).hasDerivAt.mul (hasDerivAt_pow (k + 1) x)).deriv
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h0
        exact h0
      rw [h_eq]
      exact (hdg_cont.mul (continuous_pow (k + 1))).add
        (hg_diff.continuous.mul (continuous_const.mul (continuous_pow k)))
    have hderiv_f_supp : HasCompactSupport (deriv f) := hf_supp.deriv
    have hderiv_f_int : Integrable (deriv f) :=
      hderiv_f_cont.integrable_of_hasCompactSupport hderiv_f_supp
    have h_int_deriv_zero : ∫ x, deriv f x = 0 :=
      MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hf_hasDeriv hderiv_f_int hf_int
    have h_deriv_split : ∫ x : ℝ, deriv f x =
        (∫ x : ℝ, deriv g x * x ^ (k + 1)) + ((k + 1 : ℝ) * ∫ x : ℝ, g x * x ^ k) := by
      have h_eq : (fun x : ℝ => deriv f x) =
          fun x => deriv g x * x ^ (k + 1) + (k + 1 : ℝ) * (g x * x ^ k) := by
        ext x
        have h1 : deriv f x = deriv g x * x ^ (k + 1) + g x * ((k + 1 : ℝ) * x ^ k) := by
          have h0 := ((hg_d x).hasDerivAt.mul (hasDerivAt_pow (k + 1) x)).deriv
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h0
          exact h0
        rw [h1]
        ring
      rw [h_eq, integral_add]
      · rw [integral_const_mul]
      · exact (hdg_cont.mul (continuous_pow (k + 1))).integrable_of_hasCompactSupport
          (hgs.deriv.mul_right (f' := fun x : ℝ => x ^ (k + 1)))
      · exact ((hg_diff.continuous.mul (continuous_pow k)).integrable_of_hasCompactSupport
          (hgs.mul_right (f' := fun x : ℝ => x ^ k))).const_mul _
    have h_real_ibp : ∫ x : ℝ, deriv g x * x ^ (k + 1) =
        -((k + 1 : ℝ) * ∫ x : ℝ, g x * x ^ k) := by
      linarith
    have h_iter_eq : ∀ x : ℝ, iteratedDeriv (k + 1) φ x = deriv g x := fun x =>
      congrFun iteratedDeriv_succ x
    have h_lhs : (∫ x : ℝ, ((iteratedDeriv (k + 1) φ x : ℝ) : ℂ) * (x : ℂ) ^ (k + 1)) =
        -((k + 1 : ℂ) * ∫ x : ℝ, ((g x : ℝ) : ℂ) * (x : ℂ) ^ k) := by
      have h_pt : (fun x : ℝ => ((iteratedDeriv (k + 1) φ x : ℝ) : ℂ) * (x : ℂ) ^ (k + 1)) =
          fun x => (((deriv g x * x ^ (k + 1) : ℝ) : ℂ)) := by
        ext x
        simp [h_iter_eq x]
      have h_eq2 : (∫ x : ℝ, g x * x ^ k : ℝ) =
          ∫ x : ℝ, ((g x : ℝ) : ℂ) * (x : ℂ) ^ k := by
        have h_pt2 : (fun x : ℝ => (((g x * x ^ k : ℝ) : ℂ))) =
            fun x => ((g x : ℝ) : ℂ) * (x : ℂ) ^ k := by
          ext x
          push_cast
          try rfl
        rw [← h_pt2, integral_complex_ofReal]
      rw [h_pt, integral_complex_ofReal, h_real_ibp, ← h_eq2]
      push_cast
      try ring
    rw [h_lhs, integral_iteratedDeriv_mul_pow_eq hφ_diff hφ_supp k]
    rw [Nat.factorial_succ]
    push_cast
    ring

private lemma exists_poly_aux {A B : ℝ} (hAB : A < B) :
    ∀ (m : ℕ) {u : ℝ → ℂ}, ContinuousOn u (Ioo A B) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
        ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x = 0) →
      ∃ a : Fin m → ℂ, ∀ x ∈ Ioo A B, u x = ∑ i, a i * (x : ℂ) ^ (i : ℕ)
  | 0, u, hu, h => by
    refine ⟨fun i => Fin.elim0 i, fun x hx => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact eqOn_zero_of_integral_contDiff_mul_eq_zero hu (by simpa using h) x hx
  | m + 1, u, hu, h1 => by
    obtain ⟨χ₀, hχ₀_diff, hχ₀_supp, hχ₀_sub, hχ₀_int⟩ := exists_bump_in_ioo hAB
    let c : ℂ := ∫ x, ((iteratedDeriv m χ₀ x : ℝ) : ℂ) * u x
    have h_θ_step : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ Ioo A B → ∫ x, θ x = 0 →
        ∫ x, ((iteratedDeriv m θ x : ℝ) : ℂ) * u x = 0 := by
      intro θ hθ_diff hθ_supp hθ_sub hθ_int
      obtain ⟨ψ, hψ_diff, hψ_supp, hψ_sub, hψ_deriv⟩ :=
        exists_antideriv_of_zero_integral hθ_diff hθ_supp hθ_sub hθ_int
      have h_deriv_eq : deriv ψ = θ := funext fun x => (hψ_deriv x).deriv
      have h_iter_eq : iteratedDeriv m θ = iteratedDeriv (m + 1) ψ := by
        rw [← h_deriv_eq, iteratedDeriv_succ']
      rw [h_iter_eq]
      exact h1 ψ hψ_diff hψ_supp hψ_sub
    have h_φ_step : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo A B →
        ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x = ((∫ t, φ t : ℝ) : ℂ) * c := by
      intro φ hφ_diff hφ_supp hφ_sub
      let θ : ℝ → ℝ := fun x => φ x - (∫ t, φ t) * χ₀ x
      have hθ_diff : ContDiff ℝ ∞ θ := hφ_diff.sub (contDiff_const.mul hχ₀_diff)
      have hθ_supp : HasCompactSupport θ := hcs_sub hφ_supp (hχ₀_supp.mul_left (f := fun _ => (∫ t, φ t)))
      have hθ_sub : tsupport θ ⊆ Ioo A B := by
        intro x hx
        have hx' : x ∈ tsupport (φ - fun t => (∫ s, φ s) * χ₀ t) := hx
        rcases tsupport_sub hx' with h1 | h2
        · exact hφ_sub h1
        · exact hχ₀_sub (tsupport_mul_subset_right h2)
      have hint_φ : Integrable φ := hφ_diff.continuous.integrable_of_hasCompactSupport hφ_supp
      have hint_χ₀ : Integrable χ₀ := hχ₀_diff.continuous.integrable_of_hasCompactSupport hχ₀_supp
      have hθ_int : ∫ x, θ x = 0 := by
        dsimp [θ]
        rw [integral_sub hint_φ (hint_χ₀.const_mul _), integral_const_mul, hχ₀_int, mul_one,
          sub_self]
      have hθu : ∫ x, ((iteratedDeriv m θ x : ℝ) : ℂ) * u x = 0 :=
        h_θ_step θ hθ_diff hθ_supp hθ_sub hθ_int
      have h_dm_φ : Continuous (fun x => iteratedDeriv m φ x) :=
        (hφ_diff.iteratedDeriv m).continuous
      have h_dm_φ_supp : HasCompactSupport (fun x => iteratedDeriv m φ x) :=
        hcs_iter hφ_supp m
      have h_dm_χ₀ : Continuous (fun x => iteratedDeriv m χ₀ x) :=
        (hχ₀_diff.iteratedDeriv m).continuous
      have h_dm_χ₀_supp : HasCompactSupport (fun x => iteratedDeriv m χ₀ x) :=
        hcs_iter hχ₀_supp m
      have hint_1 : Integrable (fun x : ℝ => ((iteratedDeriv m φ x : ℝ) : ℂ) * u x) :=
        integrable_bump_mul_continuousOn (hφ_diff.iteratedDeriv m) h_dm_φ_supp ((tsupp_iter m).trans hφ_sub) hu
      have hint_2 : Integrable (fun x : ℝ => ((iteratedDeriv m χ₀ x : ℝ) : ℂ) * u x) :=
        integrable_bump_mul_continuousOn (hχ₀_diff.iteratedDeriv m) h_dm_χ₀_supp ((tsupp_iter m).trans hχ₀_sub) hu
      have h_iter_θ : ∀ x, iteratedDeriv m θ x =
          iteratedDeriv m φ x - (∫ t, φ t) * iteratedDeriv m χ₀ x := by
        intro x
        dsimp [θ]
        have h_sub_id : (fun y => φ y - (∫ t, φ t) * χ₀ y) =
            φ - fun y => (∫ t, φ t) * χ₀ y := rfl
        rw [h_sub_id, iteratedDeriv_sub (cd_at hφ_diff m x)
          (cd_at (contDiff_const.mul hχ₀_diff) m x),
          iteratedDeriv_const_mul _ (cd_at hχ₀_diff m x)]
      have h_pt : (fun x : ℝ => ((iteratedDeriv m θ x : ℝ) : ℂ) * u x) =
          fun x => ((iteratedDeriv m φ x : ℝ) : ℂ) * u x -
            ((∫ t, φ t : ℝ) : ℂ) * (((iteratedDeriv m χ₀ x : ℝ) : ℂ) * u x) := by
        ext x
        rw [h_iter_θ x]
        push_cast
        ring
      rw [h_pt, integral_sub hint_1 (hint_2.const_mul _), integral_const_mul] at hθu
      exact sub_eq_zero.mp hθu
    have hm_fact_ne : (m.factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    let coef : ℂ := (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * c
    let p : ℝ → ℂ := fun x => coef * (x : ℂ) ^ m
    have hp_cont : Continuous p := continuous_const.mul (Complex.continuous_ofReal.pow m)
    have h_sub_zero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo A B →
        ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * (u x - p x) = 0 := by
      intro φ hφ_diff hφ_supp hφ_sub
      have h_dm_φ : Continuous (fun x => iteratedDeriv m φ x) :=
        (hφ_diff.iteratedDeriv m).continuous
      have h_dm_φ_supp : HasCompactSupport (fun x => iteratedDeriv m φ x) :=
        hcs_iter hφ_supp m
      have hint_u : Integrable (fun x : ℝ => ((iteratedDeriv m φ x : ℝ) : ℂ) * u x) :=
        integrable_bump_mul_continuousOn (hφ_diff.iteratedDeriv m) h_dm_φ_supp ((tsupp_iter m).trans hφ_sub) hu
      have hint_p : Integrable (fun x : ℝ => ((iteratedDeriv m φ x : ℝ) : ℂ) * p x) :=
        (h_dm_φ.ofReal.mul hp_cont).integrable_of_hasCompactSupport
          (h_dm_φ_supp.ofReal.mul_right (f' := p))
      have h_pt : (fun x : ℝ => ((iteratedDeriv m φ x : ℝ) : ℂ) * (u x - p x)) =
          fun x => ((iteratedDeriv m φ x : ℝ) : ℂ) * u x -
            ((iteratedDeriv m φ x : ℝ) : ℂ) * p x := by
        ext x
        ring
      have h_int_p : ∫ x : ℝ, ((iteratedDeriv m φ x : ℝ) : ℂ) * p x =
          ((∫ t, φ t : ℝ) : ℂ) * c := by
        have h_pt_p : (fun x : ℝ => ((iteratedDeriv m φ x : ℝ) : ℂ) * p x) =
            fun x => coef * (((iteratedDeriv m φ x : ℝ) : ℂ) * (x : ℂ) ^ m) := by
          ext x
          dsimp [p]
          ring
        rw [h_pt_p, integral_const_mul, integral_iteratedDeriv_mul_pow_eq hφ_diff hφ_supp m]
        dsimp [coef]
        have h_pow_even : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          simp
        have h_inv_mul : (m.factorial : ℂ)⁻¹ * (m.factorial : ℂ) = 1 :=
          inv_mul_cancel₀ hm_fact_ne
        calc
          (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * c *
              ((-1 : ℂ) ^ m * (m.factorial : ℂ) * ∫ x : ℝ, (φ x : ℂ))
            = (∫ x : ℝ, (φ x : ℂ)) * c *
                (((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((m.factorial : ℂ)⁻¹ * (m.factorial : ℂ))) := by
              ring
          _ = (∫ x : ℝ, (φ x : ℂ)) * c := by
              rw [h_pow_even, h_inv_mul, one_mul, mul_one]
          _ = ((∫ t, φ t : ℝ) : ℂ) * c := by
              rw [integral_complex_ofReal]
      rw [h_pt, integral_sub hint_u hint_p, h_φ_step φ hφ_diff hφ_supp hφ_sub, h_int_p, sub_self]
    obtain ⟨a0, ha0⟩ := exists_poly_aux hAB m (hu.sub hp_cont.continuousOn) h_sub_zero
    refine ⟨Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) a0 coef, fun x hx => ?_⟩
    rw [Fin.sum_univ_castSucc]
    have h_prev : (∑ i : Fin m, Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) a0 coef (Fin.castSucc i) * (x : ℂ) ^ ((Fin.castSucc i : Fin (m + 1)) : ℕ)) =
        ∑ i : Fin m, a0 i * (x : ℂ) ^ (i : ℕ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.snoc_castSucc]
    have h_last : Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) a0 coef (Fin.last m) * (x : ℂ) ^ ((Fin.last m : Fin (m + 1)) : ℕ) = p x := by
      simp [Fin.snoc_last, p]
    rw [h_prev, h_last]
    have h_u_sub : u x - p x = ∑ i : Fin m, a0 i * (x : ℂ) ^ (i : ℕ) := ha0 x hx
    rw [← h_u_sub]
    ring

/-- Part 2: m-th weak derivative zero ⇒ polynomial of degree < m. -/
theorem exists_poly_of_integral_iteratedDeriv_mul_eq_zero {A B : ℝ} (m : ℕ) {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x = 0) :
    ∃ a : Fin m → ℂ, ∀ x ∈ Ioo A B, u x = ∑ i, a i * (x : ℂ) ^ (i : ℕ) := by
  by_cases hAB : A < B
  · exact exists_poly_aux hAB m hu h
  · exact ⟨fun _ => 0, fun x hx => by simp at hx; linarith⟩

end B4a

namespace C4c7

/-- **Vanishing finite differences force a polynomial.** If a continuous `e : ℝ → ℂ` satisfies `Δ_{-h}^m e = 0`
for every step `h = 1/(k+1)`, then on every open interval `e` is a polynomial of degree `< m`
(C4c part 6 + the du Bois-Reymond lemma `B4a.exists_poly_of_integral_iteratedDeriv_mul_eq_zero`). -/
theorem exists_poly_of_iterate_fwdDiff_eq_zero {e : ℝ → ℂ} (he : Continuous e) (m : ℕ)
    (hΔ : ∀ k : ℕ, (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] e = 0) (A B : ℝ) :
    ∃ a : Fin m → ℂ, ∀ x ∈ Set.Ioo A B, e x = ∑ i, a i * (x : ℂ) ^ (i : ℕ) :=
  B4a.exists_poly_of_integral_iteratedDeriv_mul_eq_zero m he.continuousOn
    (fun _ hφ hs _ => C4c6.integral_iteratedDeriv_mul_eq_zero he m hΔ hφ hs)

end C4c7


/-! # B3c+: tensor tests determine a locally integrable function (camp 3, pure Mathlib)

If `H : E × F → V` is locally integrable for a product of s-finite measures on finite-dimensional
real spaces and `∫ (f p.1 * g p.2) • H p = 0` for all smooth compactly supported `f`, `g`, then
`H = 0` almost everywhere. Proof: smooth cutoffs, Stone-Weierstrass for the algebra generated by
smooth tensor products on a compact box, then the fundamental lemma
`ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
-/

open MeasureTheory Set
open scoped ContDiff Manifold

namespace B3c

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]

private lemma hasCompactSupport_of_support_subset_thickening {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {K : Set G} (hK : IsCompact K) {φ : G → ℝ} (hφ : Function.support φ ⊆ Metric.thickening 1 K) :
    HasCompactSupport φ := by
  exact HasCompactSupport.of_support_subset_isCompact (hK.cthickening (r := 1))
    (hφ.trans (Metric.thickening_subset_cthickening 1 K))

private lemma exists_smooth_cutoff_one_on {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {K : Set G} (hK : IsCompact K) :
    ∃ χ : G → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x ∈ K, χ x = 1) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) := by
  obtain ⟨χ, hmd, hrange, hsupp, heq1⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, G) (n := (⊤ : ℕ∞))
      Metric.isOpen_thickening hK.isClosed (Metric.self_subset_thickening zero_lt_one K)
  refine ⟨χ, contMDiff_iff_contDiff.mp hmd, ?_, ?_, ?_⟩
  · exact hasCompactSupport_of_support_subset_thickening hK hsupp.subset
  · intro x hx
    exact (heq1 x).1 hx
  · intro x
    have hx : χ x ∈ Icc (0 : ℝ) 1 := hrange ⟨x, rfl⟩
    exact hx

/-- Tensor products of smooth compactly supported
tests determine a locally integrable function. -/
theorem ae_eq_zero_of_integral_tensor_smul_eq_zero
    (H : E × F → V) (hH : LocallyIntegrable H (μ.prod ν))
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : F → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ p, (f p.1 * g p.2) • H p ∂(μ.prod ν) = 0) :
    ∀ᵐ p ∂(μ.prod ν), H p = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hH (fun Ψ hΨ_diff hΨ_supp => ?_)
  set K₁ : Set E := Prod.fst '' tsupport Ψ
  set K₂ : Set F := Prod.snd '' tsupport Ψ
  have hK₁ : IsCompact K₁ := hΨ_supp.isCompact.image continuous_fst
  have hK₂ : IsCompact K₂ := hΨ_supp.isCompact.image continuous_snd
  obtain ⟨χ, hχ_diff, hχ_supp, hχ_one, hχ_bounds⟩ := exists_smooth_cutoff_one_on hK₁
  obtain ⟨χ', hχ'_diff, hχ'_supp, hχ'_one, hχ'_bounds⟩ := exists_smooth_cutoff_one_on hK₂
  let cut : E × F → ℝ := fun p => χ p.1 * χ' p.2
  have hcut_cont : Continuous cut :=
    (hχ_diff.continuous.comp continuous_fst).mul (hχ'_diff.continuous.comp continuous_snd)
  let Q : Set (E × F) := tsupport χ ×ˢ tsupport χ'
  have hQ : IsCompact Q := hχ_supp.isCompact.prod hχ'_supp.isCompact
  have hcut_supp : HasCompactSupport cut := by
    have hsub : Function.support cut ⊆ Q := by
      intro p hp
      simp only [Function.mem_support, cut, mul_ne_zero_iff] at hp
      exact ⟨subset_closure hp.1, subset_closure hp.2⟩
    exact hQ.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hsub ((isClosed_tsupport χ).prod (isClosed_tsupport χ')))
  have hcut_zero_of_not_mem : ∀ p ∉ Q, cut p = 0 := by
    intro p hp
    simp only [Q, mem_prod, not_and] at hp
    by_cases h1 : p.1 ∈ tsupport χ
    · have h2 : p.2 ∉ tsupport χ' := hp h1
      have hχ'0 : χ' p.2 = 0 := by
        by_contra hne
        exact h2 (subset_closure hne)
      simp [cut, hχ'0]
    · have hχ0 : χ p.1 = 0 := by
        by_contra hne
        exact h1 (subset_closure hne)
      simp [cut, hχ0]
  have hcut_nonneg : ∀ p, 0 ≤ cut p := fun p =>
    mul_nonneg (hχ_bounds p.1).1 (hχ'_bounds p.2).1
  have hcut_le_one : ∀ p, cut p ≤ 1 := fun p => by
    have h1 := hχ_bounds p.1
    have h2 := hχ'_bounds p.2
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hΨ_cut : (fun p => cut p * Ψ p) = Ψ := by
    ext p
    by_cases hp : p ∈ tsupport Ψ
    · have hp1 : p.1 ∈ K₁ := ⟨p, hp, rfl⟩
      have hp2 : p.2 ∈ K₂ := ⟨p, hp, rfl⟩
      simp [cut, hχ_one p.1 hp1, hχ'_one p.2 hp2]
    · have hΨ0 : Ψ p = 0 := by
        by_contra hne
        exact hp (subset_closure hne)
      simp [hΨ0]
  let S : Set C(E × F, ℝ) :=
    {k | ∃ (f : E → ℝ) (g : F → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g),
      k = ⟨fun p => f p.1 * g p.2,
        (hf.continuous.comp continuous_fst).mul (hg.continuous.comp continuous_snd)⟩}
  let A : Subalgebra ℝ C(E × F, ℝ) := Algebra.adjoin ℝ S
  have hA_sep : A.SeparatesPoints := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ y₂ := fun h => hne (by simp [hx, h])
      obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hy
      let k : C(E × F, ℝ) :=
        ⟨fun p => (1 : ℝ) * ℓ p.2, continuous_const.mul (ℓ.continuous.comp continuous_snd)⟩
      have hk_mem : k ∈ A := Algebra.subset_adjoin
        (show k ∈ S from ⟨fun _ => 1, ℓ, contDiff_const, ℓ.contDiff, rfl⟩)
      exact ⟨⇑k, ⟨k, hk_mem, rfl⟩, by simpa [k] using hℓ⟩
    · obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hx
      let k : C(E × F, ℝ) :=
        ⟨fun p => ℓ p.1 * (1 : ℝ), (ℓ.continuous.comp continuous_fst).mul continuous_const⟩
      have hk_mem : k ∈ A := Algebra.subset_adjoin
        (show k ∈ S from ⟨ℓ, fun _ => 1, ℓ.contDiff, contDiff_const, rfl⟩)
      exact ⟨⇑k, ⟨k, hk_mem, rfl⟩, by simpa [k] using hℓ⟩
  have hT_mem : ∀ k ∈ S, ∫ p, (cut p * k p) • H p ∂(μ.prod ν) = 0 := by
    rintro k ⟨f, g, hf_diff, hg_diff, rfl⟩
    have hf₁_diff : ContDiff ℝ ∞ (fun x => χ x * f x) := hχ_diff.mul hf_diff
    have hg₁_diff : ContDiff ℝ ∞ (fun y => χ' y * g y) := hχ'_diff.mul hg_diff
    have hf₁_supp : HasCompactSupport (fun x => χ x * f x) := hχ_supp.mul_right
    have hg₁_supp : HasCompactSupport (fun y => χ' y * g y) := hχ'_supp.mul_right
    have h0 := h (fun x => χ x * f x) hf₁_diff hf₁_supp (fun y => χ' y * g y) hg₁_diff hg₁_supp
    have hfun : (fun p : E × F => ((χ p.1 * f p.1) * (χ' p.2 * g p.2)) • H p) =
        fun p => (cut p * (f p.1 * g p.2)) • H p := by
      ext p
      congr 1
      simp only [cut]
      ring
    simpa [hfun] using h0
  have hT_sub : ∀ a ∈ A, ∫ p, (cut p * a p) • H p ∂(μ.prod ν) = 0 := by
    intro a ha
    -- products of tensors are tensors, so the monoid closure of `S` is `S` itself
    let M : Submonoid C(E × F, ℝ) :=
      { carrier := S
        mul_mem' := by
          rintro _ _ ⟨f, g, hf, hg, rfl⟩ ⟨f', g', hf', hg', rfl⟩
          refine ⟨fun x => f x * f' x, fun y => g y * g' y, hf.mul hf', hg.mul hg', ?_⟩
          ext p
          simp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk]
          ring
        one_mem' := ⟨fun _ => 1, fun _ => 1, contDiff_const, contDiff_const, by ext p; simp⟩ }
    have hclos : (Submonoid.closure S : Set C(E × F, ℝ)) ⊆ S :=
      (Submonoid.closure_le (S := M)).mpr (fun x hx => hx)
    have ha_span0 : a ∈ Submodule.span ℝ (Submonoid.closure S : Set C(E × F, ℝ)) := by
      rw [← Algebra.adjoin_eq_span]
      exact ha
    have ha_span : a ∈ Submodule.span ℝ S := Submodule.span_mono hclos ha_span0
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha_span
    · exact hT_mem
    · simp
    · intro x y _ _ hx hy
      have h1 : (fun p => cut p * (x + y) p) = fun p => cut p * x p + cut p * y p := by
        ext p
        simp [mul_add]
      have hint_x : Integrable (fun p => (cut p * x p) • H p) (μ.prod ν) :=
        hH.integrable_smul_left_of_hasCompactSupport (hcut_cont.mul x.continuous)
          (hcut_supp.mul_right)
      have hint_y : Integrable (fun p => (cut p * y p) • H p) (μ.prod ν) :=
        hH.integrable_smul_left_of_hasCompactSupport (hcut_cont.mul y.continuous)
          (hcut_supp.mul_right)
      rw [show (fun p => (cut p * (x + y) p) • H p) =
          (fun p => (cut p * x p) • H p + (cut p * y p) • H p) by
        ext p
        simp [mul_add, add_smul]]
      rw [integral_add hint_x hint_y, hx, hy, add_zero]
    · intro r x _ hx
      have hint_x : Integrable (fun p => (cut p * x p) • H p) (μ.prod ν) :=
        hH.integrable_smul_left_of_hasCompactSupport (hcut_cont.mul x.continuous)
          (hcut_supp.mul_right)
      rw [show (fun p => (cut p * (r • x) p) • H p) =
          fun p => r • ((cut p * x p) • H p) by
        ext p
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        rw [← mul_smul]
        congr 1
        ring]
      rw [integral_smul, hx, smul_zero]
  let C : ℝ := ∫ p in Q, ‖H p‖ ∂(μ.prod ν)
  have hH_intQ : IntegrableOn H Q (μ.prod ν) := hH.integrableOn_isCompact hQ
  have hnorm_intQ : IntegrableOn (fun p => ‖H p‖) Q (μ.prod ν) := hH_intQ.norm
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hnorm_le_all : ∀ ε : ℝ, 0 < ε → ‖∫ p, Ψ p • H p ∂(μ.prod ν)‖ ≤ ε * C := by
    intro ε hε
    obtain ⟨a, ha_mem, ha_approx⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        hA_sep ⟨Ψ, hΨ_diff.continuous⟩ hQ hε
    have hint_a : Integrable (fun p => (cut p * a p) • H p) (μ.prod ν) :=
      hH.integrable_smul_left_of_hasCompactSupport (hcut_cont.mul a.continuous)
        (hcut_supp.mul_right)
    have hint_diff : Integrable (fun p => (cut p * (Ψ p - a p)) • H p) (μ.prod ν) :=
      hH.integrable_smul_left_of_hasCompactSupport
        (hcut_cont.mul (hΨ_diff.continuous.sub a.continuous)) (hcut_supp.mul_right)
    have heq_int : ∫ p, Ψ p • H p ∂(μ.prod ν) =
        ∫ p, (cut p * (Ψ p - a p)) • H p ∂(μ.prod ν) := by
      have hdecomp : ∀ p, Ψ p • H p =
          (cut p * a p) • H p + (cut p * (Ψ p - a p)) • H p := by
        intro p
        have e : cut p * a p + cut p * (Ψ p - a p) = Ψ p := by
          linarith [show cut p * Ψ p = Ψ p from congr_fun hΨ_cut p]
        rw [← add_smul, e]
      rw [integral_congr_ae (ae_of_all _ hdecomp), integral_add hint_a hint_diff,
        hT_sub a ha_mem, zero_add]
    have hset_int : ∫ p, (cut p * (Ψ p - a p)) • H p ∂(μ.prod ν) =
        ∫ p in Q, (cut p * (Ψ p - a p)) • H p ∂(μ.prod ν) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_)).symm
      simp [hcut_zero_of_not_mem p hp]
    rw [heq_int, hset_int]
    calc
      ‖∫ p in Q, (cut p * (Ψ p - a p)) • H p ∂(μ.prod ν)‖
          ≤ ∫ p in Q, ‖(cut p * (Ψ p - a p)) • H p‖ ∂(μ.prod ν) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ p in Q, ε * ‖H p‖ ∂(μ.prod ν) := by
        refine setIntegral_mono_on hint_diff.norm.integrableOn (hnorm_intQ.const_mul ε) hQ.isClosed.measurableSet ?_
        intro p hp
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcut_nonneg p)]
        have h1 : cut p ≤ 1 := hcut_le_one p
        have h2 : |Ψ p - a p| ≤ ε := by
          have habs := ha_approx p hp
          rw [Real.norm_eq_abs, abs_sub_comm] at habs
          exact habs.le
        have h3 : 0 ≤ ‖H p‖ := norm_nonneg _
        calc
          cut p * |Ψ p - a p| * ‖H p‖ ≤ 1 * ε * ‖H p‖ := by
            gcongr
          _ = ε * ‖H p‖ := by ring
      _ = ε * C := integral_const_mul ε _
  have hint_eq_zero : ∫ p, Ψ p • H p ∂(μ.prod ν) = 0 := by
    by_contra hne
    have hpos : 0 < ‖∫ p, Ψ p • H p ∂(μ.prod ν)‖ := norm_pos_iff.mpr hne
    have hdenom : 0 < C + 1 := by linarith
    let ε : ℝ := ‖∫ p, Ψ p • H p ∂(μ.prod ν)‖ / (C + 1)
    have hε : 0 < ε := div_pos hpos hdenom
    have hbound := hnorm_le_all ε hε
    have hlt : ε * C < ‖∫ p, Ψ p • H p ∂(μ.prod ν)‖ := by
      have h1 : ε * C = ‖∫ p, Ψ p • H p ∂(μ.prod ν)‖ * (C / (C + 1)) := by
        simp [ε, div_mul_eq_mul_div, mul_div_assoc]
      rw [h1]
      exact mul_lt_of_lt_one_right hpos (div_lt_one hdenom |>.mpr (by linarith))
    linarith
  exact hint_eq_zero

end B3c


namespace C4c8

open MeasureTheory Set Filter
open scoped ContDiff

/-- Countable swap: a.e. on the product for each step ⇒ for a.e. parameter, identically for all steps. -/
theorem ae_forall_iterate_fwdDiffC_eq_zero_of_ae_prod
    {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {e : E → ℝ → ℂ} (he : ∀ p, Continuous (e p)) (m : ℕ)
    (h : ∀ k : ℕ, ∀ᵐ q ∂(μ.prod (volume : Measure ℝ)),
      (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e q.1) q.2 = 0) :
    ∀ᵐ p ∂μ, ∀ k : ℕ, (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e p) = 0 := by
  have h0 := ae_all_iff.2 h
  have h1 := Measure.ae_ae_of_ae_prod h0
  filter_upwards [h1] with p hp
  intro k
  have h2 : (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e p) =ᵐ[(volume : Measure ℝ)]
      (0 : ℝ → ℂ) := by
    filter_upwards [hp] with u hu
    exact hu k
  exact (Continuous.ae_eq_iff_eq (volume : Measure ℝ)
    (C4c3b.continuous_iterate_fwdDiffC _ (he p) m) continuous_zero).1 h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ]

/-- Step (iv) from tensor tests: if every `m`-th difference (step `1/(k+1)`) of `e p (u)` is locally
integrable on (parameter, u) and integrates to zero against all smooth compactly supported tensor tests,
then for a.e. parameter all these differences vanish identically. -/
theorem ae_forall_iterate_fwdDiffC_eq_zero_of_tensor
    {e : E → ℝ → ℂ} (he : ∀ p, Continuous (e p)) (m : ℕ)
    (hint : ∀ k : ℕ, LocallyIntegrable
      (fun q : E × ℝ => (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e q.1) q.2)
      (μ.prod (volume : Measure ℝ)))
    (htest : ∀ k : ℕ, ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ q, (f q.1 * g q.2) • (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e q.1) q.2
          ∂(μ.prod (volume : Measure ℝ)) = 0) :
    ∀ᵐ p ∂μ, ∀ k : ℕ, (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e p) = 0 :=
  ae_forall_iterate_fwdDiffC_eq_zero_of_ae_prod he m fun k =>
    B3c.ae_eq_zero_of_integral_tensor_smul_eq_zero _ (hint k) (htest k)

/-- Steps (iv) + 1-D part of (v): for a.e. parameter, `e p` is a polynomial of degree `< m` on every
open interval. -/
theorem ae_exists_poly_of_tensor
    {e : E → ℝ → ℂ} (he : ∀ p, Continuous (e p)) (m : ℕ)
    (hint : ∀ k : ℕ, LocallyIntegrable
      (fun q : E × ℝ => (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e q.1) q.2)
      (μ.prod (volume : Measure ℝ)))
    (htest : ∀ k : ℕ, ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ q, (f q.1 * g q.2) • (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e q.1) q.2
          ∂(μ.prod (volume : Measure ℝ)) = 0) :
    ∀ᵐ p ∂μ, ∀ A B : ℝ, ∃ a : Fin m → ℂ, ∀ x ∈ Set.Ioo A B,
      e p x = ∑ i, a i * (x : ℂ) ^ (i : ℕ) := by
  filter_upwards [ae_forall_iterate_fwdDiffC_eq_zero_of_tensor he m hint htest] with p hp A B
  exact C4c7.exists_poly_of_iterate_fwdDiff_eq_zero (he p) m hp A B

end C4c8


namespace C4c9

open MeasureTheory Set Filter
open C4c6
open scoped ContDiff

/-- Local du Bois-Reymond step: pairing hypothesis only for infinitely many steps. -/
theorem integral_iteratedDeriv_mul_eq_zero_of_frequently {e : ℝ → ℂ} (he : Continuous e) (m : ℕ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hΔ : ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      ∫ x, ((ψ x : ℝ) : ℂ) * (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] e x = 0) :
    ∫ x, ((iteratedDeriv m ψ x : ℝ) : ℂ) * e x = 0 := by
  have hg : Continuous (iteratedDeriv m ψ) :=
    hψ.continuous_iteratedDeriv m (by exact_mod_cast le_of_lt (ENat.coe_lt_top m))
  have hgs : HasCompactSupport (iteratedDeriv m ψ) := hasCompactSupport_iteratedDeriv hs m
  obtain ⟨a, b, hab⟩ := exists_Icc_of_hasCompactSupport hgs
  set g := iteratedDeriv m ψ with hgdef
  set I := ∫ x, ((g x : ℝ) : ℂ) * e x with hIdef
  have hzero : ∀ k : ℕ,
      ∫ x, ((ψ x : ℝ) : ℂ) * (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] e x = 0 →
      ∫ x, ((C4c2.iterShift (1 / ((k : ℝ) + 1)) m g x : ℝ) : ℂ) * e x = 0 := by
    intro k hk
    rw [hgdef, ← C4c4.iterate_fwdDiff_eq_iterShift _ m hψ,
      C4c3b.integral_iterate_fwdDiff_mul he hψ.continuous hs]
    exact hk
  have hC : 0 ≤ ∫ x in Set.Icc (a - m) b, ‖e x‖ :=
    setIntegral_nonneg measurableSet_Icc (fun _ _ => norm_nonneg _)
  have main : ∀ ε > 0, ‖I‖ ≤ ε * ∫ x in Set.Icc (a - m) b, ‖e x‖ := by
    intro ε hε
    obtain ⟨δ, hδ, happ⟩ := C4c5.iterShift_approx hg hgs m hε
    obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt (K := ℝ) (lt_min hδ one_pos)
    obtain ⟨k, hk0k, hkz⟩ := hΔ k0
    have hk0k' : (k0 : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : (k0 : ℝ) ≤ k := by exact_mod_cast hk0k
      linarith
    have hk : 1 / ((k : ℝ) + 1) < min δ 1 :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hk0k') hk0
    set h : ℝ := 1 / ((k : ℝ) + 1) with hhdef
    have hh0 : 0 < h := by rw [hhdef]; positivity
    have hpos : 0 < h ^ m := pow_pos hh0 m
    have hle1 : h ≤ 1 := (lt_of_lt_of_le hk (min_le_right _ _)).le
    have hlt : h < δ := lt_of_lt_of_le hk (min_le_left _ _)
    have hz := hzero k hkz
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



/-- Pointwise local form: the differences vanish on `tsupport ψ` for infinitely many steps. -/
theorem integral_iteratedDeriv_mul_eq_zero_of_tsupport {e : ℝ → ℂ} (he : Continuous e) (m : ℕ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hΔ : ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      ∀ x ∈ tsupport ψ, (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] e x = 0) :
    ∫ x, ((iteratedDeriv m ψ x : ℝ) : ℂ) * e x = 0 := by
  refine integral_iteratedDeriv_mul_eq_zero_of_frequently he m hψ hs (fun K => ?_)
  obtain ⟨k, hKk, hk⟩ := hΔ K
  refine ⟨k, hKk, ?_⟩
  have hfun : (fun x => ((ψ x : ℝ) : ℂ) * (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] e x)
      = fun _ => (0 : ℂ) := by
    funext x
    by_cases hx : x ∈ tsupport ψ
    · rw [hk x hx, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  rw [hfun]
  simp

end C4c9


namespace C4c10

open MeasureTheory Set Filter
open scoped ContDiff

/-- Local polynomial step: differences vanishing on the shrunken interval for every step. -/
theorem exists_poly_of_local_fwdDiff {e : ℝ → ℂ} (he : Continuous e) (m : ℕ) {A B : ℝ}
    (hΔ : ∀ k : ℕ, ∀ x ∈ Ioo (A + m * (1 / ((k : ℝ) + 1))) B,
      (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] e x = 0) :
    ∃ a : Fin m → ℂ, ∀ x ∈ Ioo A B, e x = ∑ i, a i * (x : ℂ) ^ (i : ℕ) := by
  refine B4a.exists_poly_of_integral_iteratedDeriv_mul_eq_zero m he.continuousOn
    (fun ψ hψ hs hsub => C4c9.integral_iteratedDeriv_mul_eq_zero_of_tsupport he m hψ hs (fun K => ?_))
  by_cases hne : (tsupport ψ).Nonempty
  · obtain ⟨x0, hx0, hmin⟩ := hs.isCompact.exists_isMinOn hne continuousOn_id
    have hA : A < x0 := (hsub hx0).1
    have hd : 0 < x0 - A := sub_pos.mpr hA
    obtain ⟨n, hn⟩ := exists_nat_gt ((m : ℝ) / (x0 - A))
    refine ⟨max K n, le_max_left _ _, fun x hx => hΔ (max K n) x ⟨?_, (hsub hx).2⟩⟩
    have hk : (n : ℝ) ≤ ((max K n : ℕ) : ℝ) := by exact_mod_cast le_max_right K n
    have hpos : (0 : ℝ) < ((max K n : ℕ) : ℝ) + 1 := by positivity
    have h1 : (m : ℝ) < (x0 - A) * (((max K n : ℕ) : ℝ) + 1) := by
      rw [div_lt_iff₀ hd] at hn
      nlinarith
    have h2 : (m : ℝ) * (1 / (((max K n : ℕ) : ℝ) + 1)) < x0 - A := by
      rw [mul_one_div, div_lt_iff₀ hpos]
      exact h1
    have h3 : x0 ≤ x := by simpa using isMinOn_iff.mp hmin x hx
    linarith
  · exact ⟨K, le_rfl, fun x hx => absurd ⟨x, hx⟩ hne⟩

/-- Local a.e. swap. -/
theorem ae_forall_local_of_ae_prod
    {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {e : E → ℝ → ℂ} (he : ∀ p, Continuous (e p)) (m : ℕ) {A B : ℝ}
    (h : ∀ k : ℕ, ∀ᵐ q ∂(μ.prod (volume : Measure ℝ)),
      q.2 ∈ Ioo (A + m * (1 / ((k : ℝ) + 1))) B →
        (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e q.1) q.2 = 0) :
    ∀ᵐ p ∂μ, ∀ k : ℕ, ∀ x ∈ Ioo (A + m * (1 / ((k : ℝ) + 1))) B,
      (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e p) x = 0 := by
  have h0 := ae_all_iff.2 h
  have h1 := Measure.ae_ae_of_ae_prod h0
  filter_upwards [h1] with p hp
  intro k
  have h2 : (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e p)
      =ᵐ[(volume : Measure ℝ).restrict (Ioo (A + m * (1 / ((k : ℝ) + 1))) B)] (0 : ℝ → ℂ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hp] with u hu hmem
    exact hu k hmem
  exact Measure.eqOn_open_of_ae_eq h2 isOpen_Ioo
    (C4c3b.continuous_iterate_fwdDiffC _ (he p) m).continuousOn continuousOn_const

/-- Combination: for a.e. parameter, `e p` is a polynomial of degree `< m` on `Ioo A B`. -/
theorem ae_exists_poly_local_of_ae_prod
    {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {e : E → ℝ → ℂ} (he : ∀ p, Continuous (e p)) (m : ℕ) {A B : ℝ}
    (h : ∀ k : ℕ, ∀ᵐ q ∂(μ.prod (volume : Measure ℝ)),
      q.2 ∈ Ioo (A + m * (1 / ((k : ℝ) + 1))) B →
        (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e q.1) q.2 = 0) :
    ∀ᵐ p ∂μ, ∃ a : Fin m → ℂ, ∀ x ∈ Ioo A B, e p x = ∑ i, a i * (x : ℂ) ^ (i : ℕ) := by
  filter_upwards [ae_forall_local_of_ae_prod he m h] with p hp
  exact exists_poly_of_local_fwdDiff (he p) m hp

end C4c10

namespace C4c11

open MeasureTheory Set Filter
open scoped ContDiff

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {μ : Measure E} [SFinite μ]

/-- B3c+ localised to the strip `E × Ioo a b`. -/
theorem ae_eq_zero_on_strip_of_local_tensor
    (H : E × ℝ → V) (hH : LocallyIntegrable H (μ.prod (volume : Measure ℝ))) {a b : ℝ}
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
        ∫ q, (f q.1 * g q.2) • H q ∂(μ.prod (volume : Measure ℝ)) = 0) :
    ∀ᵐ q ∂(μ.prod (volume : Measure ℝ)), q.2 ∈ Ioo a b → H q = 0 := by
  by_cases hab : a < b
  swap
  · exact Eventually.of_forall (fun q hq => absurd (hq.1.trans hq.2) hab)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (b - a) / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have hlt : ∀ n : ℕ, r * ((n : ℝ) + 1) / ((n : ℝ) + 3) < r * ((n : ℝ) + 2) / ((n : ℝ) + 3) := by
    intro n
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    nlinarith
  let β : ℕ → ContDiffBump c := fun n =>
    ⟨r * ((n : ℝ) + 1) / ((n : ℝ) + 3), r * ((n : ℝ) + 2) / ((n : ℝ) + 3), div_pos (mul_pos hr0 (by positivity)) (by positivity), hlt n⟩
  have hout : ∀ n : ℕ, r * ((n : ℝ) + 2) / ((n : ℝ) + 3) < r := by
    intro n
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hsupp : ∀ n : ℕ, tsupport (β n) ⊆ Ioo a b := by
    intro n x hx
    rw [ContDiffBump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hx
    have hx' : |x - c| ≤ r * ((n : ℝ) + 2) / ((n : ℝ) + 3) := hx
    have h1 := abs_le.mp hx'
    have h2 := hout n
    constructor <;> linarith [h1.1, h1.2]
  have key : ∀ n : ℕ, ∀ᵐ q ∂(μ.prod (volume : Measure ℝ)), (β n q.2) • H q = 0 := by
    intro n
    refine B3c.ae_eq_zero_of_integral_tensor_smul_eq_zero (fun q => (β n q.2) • H q) ?_ ?_
    · exact LocallyIntegrable.continuous_smul (g := fun q : E × ℝ => β n q.2)
        ((β n).continuous.comp continuous_snd) hH
    · intro f hf hfs g hg hgs
      have hT := h f hf hfs (fun u => g u * β n u) (hg.mul (β n).contDiff)
        (HasCompactSupport.mul_right (f' := β n) hgs)
        (tsupport_mul_subset_right.trans (hsupp n))
      simpa only [smul_smul, mul_assoc] using hT
  filter_upwards [ae_all_iff.2 key] with q hq hmem
  have hd : |q.2 - c| < r := abs_sub_lt_iff.2 ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hd0 : 0 < r - |q.2 - c| := sub_pos.mpr hd
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * r / (r - |q.2 - c|))
  have hin : |q.2 - c| ≤ r * ((n : ℝ) + 1) / ((n : ℝ) + 3) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd0] at hn
    nlinarith [abs_nonneg (q.2 - c)]
  have h1 : β n q.2 = 1 := (β n).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq]; exact hin)
  have := hq n
  rwa [h1, one_smul] at this

end C4c11


namespace C4c12

open MeasureTheory Set Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ]

/-- Step (iv) + 1-D part of (v), interval-local form. -/
theorem ae_exists_poly_of_local_tensor
    {e : E → ℝ → ℂ} (he : ∀ p, Continuous (e p)) (m : ℕ) {A B : ℝ}
    (hint : ∀ k : ℕ, LocallyIntegrable
      (fun q : E × ℝ => (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e q.1) q.2)
      (μ.prod (volume : Measure ℝ)))
    (htest : ∀ k : ℕ, ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        tsupport g ⊆ Ioo (A + m * (1 / ((k : ℝ) + 1))) B →
        ∫ q, (f q.1 * g q.2) • (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e q.1) q.2
          ∂(μ.prod (volume : Measure ℝ)) = 0) :
    ∀ᵐ p ∂μ, ∃ a : Fin m → ℂ, ∀ x ∈ Ioo A B, e p x = ∑ i, a i * (x : ℂ) ^ (i : ℕ) :=
  C4c10.ae_exists_poly_local_of_ae_prod he m fun k =>
    C4c11.ae_eq_zero_on_strip_of_local_tensor _ (hint k) (htest k)

end C4c12


namespace C4c13

open MeasureTheory Set Filter
open scoped ContDiff

/-- Summation by parts with the `m`-fold shift integral. -/
theorem integral_mul_iterate_fwdDiffC_eq {e : ℝ → ℂ} (he : Continuous e) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) (h : ℝ) (m : ℕ) :
    ∫ x, ((g x : ℝ) : ℂ) * (C4c3b.fwdDiffC (-h))^[m] e x
      = ∫ x, ((iteratedDeriv m (C4c2.iterShift h m g) x : ℝ) : ℂ) * e x := by
  rw [C4c2.iteratedDeriv_iterShift h hg m, C4c3b.integral_iterate_fwdDiff_mul he hg.continuous hgs h m]

lemma iterShift_zero_fun (h : ℝ) (m : ℕ) : C4c2.iterShift h m (fun _ => (0:ℝ)) = fun _ => 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [C4c2.iterShift_succ, ih]
    funext x; simp [C4c1.shiftIntegral]

/-- Support of the shift integral of a test supported in the shrunken interval. -/
theorem tsupport_iterShift_subset {g : ℝ → ℝ} (hgs : HasCompactSupport g) {A B h : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (hsupp : tsupport g ⊆ Ioo (A + m * h) B) :
    tsupport (C4c2.iterShift h m g) ⊆ Ioo A B := by
  rcases (tsupport g).eq_empty_or_nonempty with he | hne
  · have hg0 : g = fun _ => 0 := by
      funext u; exact image_eq_zero_of_notMem_tsupport (by rw [he]; exact notMem_empty u)
    rw [hg0, iterShift_zero_fun]; simp
  · have hK : IsCompact (tsupport g) := hgs
    set a := sInf (tsupport g)
    set b := sSup (tsupport g)
    have ha : a ∈ tsupport g := hK.sInf_mem hne
    have hb : b ∈ tsupport g := hK.sSup_mem hne
    have hgz : ∀ u, u ∉ Icc a b → g u = 0 := by
      intro u hu
      refine image_eq_zero_of_notMem_tsupport fun hu' => hu ⟨?_, ?_⟩
      · exact csInf_le hK.bddBelow hu'
      · exact le_csSup hK.bddAbove hu'
    have hsub : Function.support (C4c2.iterShift h m g) ⊆ Icc (a - m * h) b := by
      intro x hx
      by_contra hx'
      exact hx (C4c2.iterShift_eq_zero_of_notMem hh hgz m hx')
    have hcl : tsupport (C4c2.iterShift h m g) ⊆ Icc (a - m * h) b :=
      closure_minimal hsub isClosed_Icc
    refine hcl.trans fun x hx => ⟨?_, ?_⟩
    · have := (hsupp ha).1; linarith [hx.1]
    · have := (hsupp hb).2; linarith [hx.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ]

/-- The edge pairing identity (whole-line form) gives C4c12's tensor-test hypothesis for one step `h ≥ 0`. -/
theorem htest_of_pairing {e : E → ℝ → ℂ} (he : ∀ p, Continuous (e p)) (m : ℕ) {A B h : ℝ} (hh : 0 ≤ h)
    (hint : LocallyIntegrable (fun q : E × ℝ => (C4c3b.fwdDiffC (-h))^[m] (e q.1) q.2)
      (μ.prod (volume : Measure ℝ)))
    (hpair : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo A B →
      ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∫ p, ((f p : ℝ) : ℂ) * (∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * e p x) ∂μ = 0)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (hsupp : tsupport g ⊆ Ioo (A + m * h) B) :
    ∫ q, (f q.1 * g q.2) • (C4c3b.fwdDiffC (-h))^[m] (e q.1) q.2 ∂(μ.prod (volume : Measure ℝ)) = 0 := by
  have hcs : HasCompactSupport (fun q : E × ℝ => f q.1 * g q.2) := by
    refine HasCompactSupport.intro (IsCompact.prod hfs hgs) fun q hq => ?_
    by_cases h1 : q.1 ∈ tsupport f
    · have h2 : q.2 ∉ tsupport g := fun h2 => hq ⟨h1, h2⟩
      simp [image_eq_zero_of_notMem_tsupport h2]
    · simp [image_eq_zero_of_notMem_tsupport h1]
  have hcont : Continuous (fun q : E × ℝ => f q.1 * g q.2) :=
    (hf.continuous.comp continuous_fst).mul (hg.continuous.comp continuous_snd)
  have hI := hint.integrable_smul_left_of_hasCompactSupport hcont hcs
  rw [integral_prod _ hI]
  have hinner : ∀ p, ∫ u, (f p * g u) • (C4c3b.fwdDiffC (-h))^[m] (e p) u
      = ((f p : ℝ) : ℂ) * ∫ x, ((iteratedDeriv m (C4c2.iterShift h m g) x : ℝ) : ℂ) * e p x := by
    intro p
    rw [← integral_mul_iterate_fwdDiffC_eq (he p) hg hgs h m, ← integral_const_mul]
    congr 1; funext u
    simp only [Complex.real_smul]; push_cast; ring
  calc _ = ∫ p, ((f p : ℝ) : ℂ) * (∫ x, ((iteratedDeriv m (C4c2.iterShift h m g) x : ℝ) : ℂ) * e p x) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun p => hinner p)
    _ = 0 := hpair _ (C4c2.contDiff_iterShift h m hg) (tsupport_iterShift_subset hgs hh m hsupp) f hf hfs

/-- Combined: edge pairing identity ⇒ for a.e. parameter, `e p` is a polynomial of degree `< m` on `Ioo A B`. -/
theorem ae_exists_poly_of_pairing {e : E → ℝ → ℂ} (he : ∀ p, Continuous (e p)) (m : ℕ) {A B : ℝ}
    (hint : ∀ k : ℕ, LocallyIntegrable
      (fun q : E × ℝ => (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e q.1) q.2)
      (μ.prod (volume : Measure ℝ)))
    (hpair : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo A B →
      ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∫ p, ((f p : ℝ) : ℂ) * (∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * e p x) ∂μ = 0) :
    ∀ᵐ p ∂μ, ∃ a : Fin m → ℂ, ∀ x ∈ Ioo A B, e p x = ∑ i, a i * (x : ℂ) ^ (i : ℕ) :=
  C4c12.ae_exists_poly_of_local_tensor he m hint fun k f hf hfs g hg hgs hsupp =>
    htest_of_pairing he m (by positivity) (hint k) hpair f hf hfs g hg hgs hsupp

end C4c13


namespace C4c15

open MeasureTheory Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ]

theorem iterate_fwdDiffC_meas_bound {e : E → ℝ → ℂ} {M : E → ℝ}
    (hm : StronglyMeasurable (fun q : E × ℝ => e q.1 q.2)) (hb : ∀ p u, ‖e p u‖ ≤ M p) (c : ℝ) (m : ℕ) :
    StronglyMeasurable (fun q : E × ℝ => (C4c3b.fwdDiffC c)^[m] (e q.1) q.2) ∧
      ∀ p u, ‖(C4c3b.fwdDiffC c)^[m] (e p) u‖ ≤ 2 ^ m * M p := by
  induction m with
  | zero => simpa using ⟨hm, hb⟩
  | succ k ih =>
    obtain ⟨ihm, ihb⟩ := ih
    simp only [Function.iterate_succ_apply', C4c3b.fwdDiffC]
    refine ⟨?_, fun p u => ?_⟩
    · exact (ihm.comp_measurable (measurable_fst.prodMk (measurable_snd.add_const c))).sub ihm
    · calc ‖(C4c3b.fwdDiffC c)^[k] (e p) (u + c) - (C4c3b.fwdDiffC c)^[k] (e p) u‖
          ≤ ‖(C4c3b.fwdDiffC c)^[k] (e p) (u + c)‖ + ‖(C4c3b.fwdDiffC c)^[k] (e p) u‖ := norm_sub_le _ _
        _ ≤ 2 ^ k * M p + 2 ^ k * M p := add_le_add (ihb p _) (ihb p u)
        _ = 2 ^ (k + 1) * M p := by ring

theorem locallyIntegrable_of_bound {F : E × ℝ → ℂ} {M : E → ℝ} (hF : StronglyMeasurable F)
    (hM : LocallyIntegrable M μ) (hb : ∀ q, ‖F q‖ ≤ M q.1) :
    LocallyIntegrable F (μ.prod (volume : Measure ℝ)) := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hK2 : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hsub : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) := fun q hq => ⟨⟨q, hq, rfl⟩, ⟨q, hq, rfl⟩⟩
  refine IntegrableOn.mono_set ?_ hsub
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Prod.snd '' K)) :=
    isFiniteMeasure_restrict.2 hK2.measure_lt_top.ne
  unfold IntegrableOn
  rw [← Measure.prod_restrict]
  exact ((hM.integrableOn_isCompact hK1).comp_fst _).mono' hF.aestronglyMeasurable
    (Eventually.of_forall hb)

/-- The `hint` hypothesis of C4c12 / C4c13 from a jointly measurable edge value with a locally integrable bound. -/
theorem locallyIntegrable_iterate_fwdDiffC {e : E → ℝ → ℂ} {M : E → ℝ}
    (hm : StronglyMeasurable (fun q : E × ℝ => e q.1 q.2)) (hb : ∀ p u, ‖e p u‖ ≤ M p)
    (hM : LocallyIntegrable M μ) (c : ℝ) (m : ℕ) :
    LocallyIntegrable (fun q : E × ℝ => (C4c3b.fwdDiffC c)^[m] (e q.1) q.2) (μ.prod (volume : Measure ℝ)) := by
  obtain ⟨h1, h2⟩ := iterate_fwdDiffC_meas_bound hm hb c m
  exact locallyIntegrable_of_bound h1 (hM.smul ((2:ℝ) ^ m)) fun q => by
    simpa only [Pi.smul_apply, smul_eq_mul] using h2 q.1 q.2

end C4c15

/-! # C4c part 14: interval pairing ⇒ whole-line pairing with a clamped continuous edge value (camp 3, pure Mathlib)

Bookkeeping for gap (c): C4am's edge value is only continuous on a strip, and its pairing is an interval integral
over `[A, B]`. Clamping `x ↦ e0 (projIcc A B x)` gives a function continuous on all of `ℝ`, equal to `e0` on `[A, B]`,
whose whole-line pairing with `φ^(m)` (`tsupport φ ⊆ Ioo A B`) is the interval pairing (C4c13's `hpair` shape).
* `C4c14.continuous_clamp`, `C4c14.clamp_eq`, `C4c14.intervalIntegral_eq_integral_clamp`. -/

open MeasureTheory Set Filter
open scoped ContDiff

namespace C4c14

/-- Clamped extension of a function on `[A, B]` to all of `ℝ`. -/
noncomputable def clamp {A B : ℝ} (hAB : A ≤ B) (e0 : ℝ → ℂ) (x : ℝ) : ℂ := e0 (projIcc A B hAB x)

theorem continuous_clamp {A B : ℝ} (hAB : A ≤ B) {e0 : ℝ → ℂ} (he : ContinuousOn e0 (Icc A B)) :
    Continuous (clamp hAB e0) :=
  he.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x => (projIcc A B hAB x).2

theorem clamp_eq {A B : ℝ} (hAB : A ≤ B) (e0 : ℝ → ℂ) {x : ℝ} (hx : x ∈ Icc A B) :
    clamp hAB e0 x = e0 x := by
  simp [clamp, projIcc_of_mem hAB hx]

lemma tsupport_iteratedDeriv_subset {φ : ℝ → ℝ} :
    ∀ m : ℕ, tsupport (iteratedDeriv m φ) ⊆ tsupport φ
  | 0 => by simp
  | m + 1 => by
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans (tsupport_iteratedDeriv_subset m)

/-- The interval pairing equals the whole-line pairing with the clamped extension. -/
theorem intervalIntegral_eq_integral_clamp {A B : ℝ} (hAB : A ≤ B) (e0 : ℝ → ℂ) {φ : ℝ → ℝ}
    (hsupp : tsupport φ ⊆ Ioo A B) (m : ℕ) :
    ∫ x in A..B, e0 x * ((iteratedDeriv m φ x : ℝ) : ℂ)
      = ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * clamp hAB e0 x := by
  rw [intervalIntegral.integral_of_le hAB]
  have hz : ∀ x, x ∉ Ioc A B → ((iteratedDeriv m φ x : ℝ) : ℂ) * clamp hAB e0 x = 0 := by
    intro x hx
    have : x ∉ tsupport (iteratedDeriv m φ) := fun hx' =>
      hx (Ioo_subset_Ioc_self (hsupp (tsupport_iteratedDeriv_subset m hx')))
    simp [image_eq_zero_of_notMem_tsupport this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp only [clamp_eq hAB e0 (Ioc_subset_Icc_self hx)]
  ring

end C4c14


namespace C4c16

open MeasureTheory Set Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ]

theorem stronglyMeasurable_clamp {A B : ℝ} (hAB : A ≤ B) {e0 : E → ℝ → ℂ}
    (hm : StronglyMeasurable (fun q : E × ℝ => e0 q.1 q.2)) :
    StronglyMeasurable (fun q : E × ℝ => C4c14.clamp hAB (e0 q.1) q.2) := by
  have hpm : Measurable (fun q : E × ℝ => (q.1, (projIcc A B hAB q.2 : ℝ))) :=
    measurable_fst.prodMk ((continuous_subtype_val.comp continuous_projIcc).measurable.comp measurable_snd)
  exact hm.comp_measurable hpm

theorem norm_clamp_le {A B : ℝ} (hAB : A ≤ B) {e0 : ℝ → ℂ} {M : ℝ}
    (hb : ∀ x ∈ Icc A B, ‖e0 x‖ ≤ M) (x : ℝ) : ‖C4c14.clamp hAB e0 x‖ ≤ M :=
  hb _ (projIcc A B hAB x).2

/-- **Plug-in.** Interval edge pairing identity ⇒ a.e. polynomial edge value on `Ioo A B`. -/
theorem ae_exists_poly_of_interval_pairing {A B : ℝ} (hAB : A ≤ B) {e0 : E → ℝ → ℂ} {M : E → ℝ}
    (hc : ∀ p, ContinuousOn (e0 p) (Icc A B))
    (hm : StronglyMeasurable (fun q : E × ℝ => e0 q.1 q.2))
    (hb : ∀ p, ∀ x ∈ Icc A B, ‖e0 p x‖ ≤ M p) (hM : LocallyIntegrable M μ) (m : ℕ)
    (hpair : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo A B →
      ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∫ p, ((f p : ℝ) : ℂ) * (∫ x in A..B, e0 p x * ((iteratedDeriv m φ x : ℝ) : ℂ)) ∂μ = 0) :
    ∀ᵐ p ∂μ, ∃ a : Fin m → ℂ, ∀ x ∈ Ioo A B, e0 p x = ∑ i, a i * (x : ℂ) ^ (i : ℕ) := by
  set e : E → ℝ → ℂ := fun p => C4c14.clamp hAB (e0 p)
  have hec : ∀ p, Continuous (e p) := fun p => C4c14.continuous_clamp hAB (hc p)
  have hem : StronglyMeasurable (fun q : E × ℝ => e q.1 q.2) := stronglyMeasurable_clamp hAB hm
  have heb : ∀ p u, ‖e p u‖ ≤ M p := fun p u => norm_clamp_le hAB (hb p) u
  have hint : ∀ k : ℕ, LocallyIntegrable
      (fun q : E × ℝ => (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (e q.1) q.2)
      (μ.prod (volume : Measure ℝ)) := fun k =>
    C4c15.locallyIntegrable_iterate_fwdDiffC hem heb hM _ m
  have hpair' : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo A B →
      ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∫ p, ((f p : ℝ) : ℂ) * (∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * e p x) ∂μ = 0 := by
    intro φ hφ hsupp f hf hfs
    have hrw : ∀ p, (∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * e p x)
        = ∫ x in A..B, e0 p x * ((iteratedDeriv m φ x : ℝ) : ℂ) := fun p =>
      (C4c14.intervalIntegral_eq_integral_clamp hAB (e0 p) hsupp m).symm
    simp only [hrw]
    exact hpair φ hφ hsupp f hf hfs
  filter_upwards [C4c13.ae_exists_poly_of_pairing hec m hint hpair'] with p ⟨a, ha⟩
  exact ⟨a, fun x hx => (C4c14.clamp_eq hAB (e0 p) (Ioo_subset_Icc_self hx)).symm.trans (ha x hx)⟩

end C4c16

#print axioms C4c16.stronglyMeasurable_clamp
#print axioms C4c16.ae_exists_poly_of_interval_pairing
