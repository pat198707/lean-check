import Mathlib
/-! # C4e7: iterated shift averaging of a vanishing derivative pairing (camp 3, pure Mathlib)

If a pairing `Φ ↦ ∫ E(q) · (d/du)^m Φ(q.1)(q.2) dq` on `X × ℝ` vanishes on a class of parameter-dependent smooth
tests that is closed under positive shifts in `u`, then it also vanishes on every `k`-fold shift integral
`I_h^k Φ` of a test in the class (given joint integrability). With `k = m` this gives, via
`C4c2.iteratedDeriv_iterShift`, the vanishing of the pairing of `E` with the `m`-th forward difference of `Φ`.
The C4c part 2 file and the C4e4 file are repeated unchanged below. -/
/-! # C4c part 2: iterated shift integrals turn m-th derivatives into m-th finite differences (camp 3, pure Mathlib)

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


/-! # C4e4: averaging a vanishing pairing over shifts (camp 3, pure Mathlib)

Fubini step of the shift trick. A pairing `Ψ ↦ ∫ E · Ψ` on a product space `X × ℝ` vanishes on every shift
`(p, u) ↦ Φ (p, u + t)` of a test `Φ`, for `t` in `(0, h]`. Then it also vanishes on the shift average
`(p, u) ↦ ∫_{(0,h]} Φ (p, u + t) dt`, provided the three-variable integrand is integrable. Iterating gives the
`m`-fold shift integral `I_h^m Φ`, whose `m`-th derivative in `u` is the `m`-th forward difference of `Φ`. -/

open Set MeasureTheory

namespace C4e4

/-- **Shift averaging.** If `∫ E(q) Φ(q.1, q.2 + t) dq = 0` for every `t ∈ (0, h]` and the integrand is
integrable jointly in `(q, t)`, then `∫ E(q) · (∫_{(0,h]} Φ(q.1, q.2 + t) dt) dq = 0`. -/
theorem integral_mul_shiftAvg_eq_zero {X : Type*} [MeasurableSpace X] {ν : Measure (X × ℝ)} [SFinite ν]
    {E Φ : X × ℝ → ℂ} {h : ℝ}
    (hint : Integrable (fun z : (X × ℝ) × ℝ => E z.1 * Φ (z.1.1, z.1.2 + z.2))
      (ν.prod (volume.restrict (Ioc 0 h))))
    (hzero : ∀ t ∈ Ioc 0 h, ∫ q, E q * Φ (q.1, q.2 + t) ∂ν = 0) :
    ∫ q, E q * (∫ t in Ioc 0 h, Φ (q.1, q.2 + t)) ∂ν = 0 := by
  have h1 : ∫ q, E q * (∫ t in Ioc 0 h, Φ (q.1, q.2 + t)) ∂ν =
      ∫ q, (∫ t in Ioc 0 h, E q * Φ (q.1, q.2 + t)) ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    exact (integral_const_mul (E q) _).symm
  rw [h1]
  refine (integral_integral_swap (f := fun q t => E q * Φ (q.1, q.2 + t)) hint).trans ?_
  refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℂ)) (fun t ht => hzero t ht)).trans ?_
  simp

end C4e4


section C4e7part
open Set MeasureTheory Filter
open scoped ContDiff

namespace C4e7
open C4c1 C4c2

/-- Fundamental theorem of calculus for the shift integral. -/
lemma shiftIntegral_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h x : ℝ) :
    shiftIntegral h (deriv g) x = g (x + h) - g x := by
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.1 hg
  unfold shiftIntegral
  rw [intervalIntegral.integral_comp_add_left (deriv g) x, add_zero]
  exact intervalIntegral.integral_deriv_eq_sub (fun y _ => hd y)
    (hd'.continuous.intervalIntegrable _ _)

lemma contDiff_iteratedDeriv' {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k ψ) := by
  rw [iteratedDeriv_eq_iterate]
  exact hψ.iterate_deriv k

/-- **Iterated derivatives commute with the shift integral** (smooth case). -/
theorem iteratedDeriv_shiftIntegral (h : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k : ℕ) :
    iteratedDeriv k (shiftIntegral h ψ) = shiftIntegral h (iteratedDeriv k ψ) := by
  cases k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k =>
    rw [iteratedDeriv_succ', deriv_shiftIntegral h hψ.continuous]
    change iteratedDeriv k (C4c2.fwdDiff h ψ) = _
    rw [C4c2.iteratedDeriv_fwdDiff hψ h k]
    funext x
    show iteratedDeriv k ψ (x + h) - iteratedDeriv k ψ x = shiftIntegral h (iteratedDeriv (k + 1) ψ) x
    rw [iteratedDeriv_succ, shiftIntegral_deriv (contDiff_iteratedDeriv' hψ k)]

lemma shiftIntegral_comp_add_const (h s : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    shiftIntegral h (fun u => φ (u + s)) x = shiftIntegral h φ (x + s) := by
  unfold shiftIntegral
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [add_right_comm x t s]

/-- The `k`-fold shift integral commutes with translations. -/
lemma iterShift_comp_add_const (h s : ℝ) (φ : ℝ → ℝ) (k : ℕ) :
    iterShift h k (fun u => φ (u + s)) = fun x => iterShift h k φ (x + s) := by
  induction k with
  | zero => simp [iterShift]
  | succ k ih =>
    rw [iterShift_succ, iterShift_succ, ih]
    funext x
    exact shiftIntegral_comp_add_const h s _ x

variable {X : Type*} [MeasurableSpace X] {ν : Measure (X × ℝ)} [SFinite ν] {E : X × ℝ → ℂ}

/-- **One averaging step.** A vanishing derivative pairing for all positive shifts of `Ψ` gives a vanishing
pairing for the shift integral of `Ψ`. -/
theorem integral_iteratedDeriv_shiftIntegral_eq_zero {Ψ : X → ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hΨ : ∀ p, ContDiff ℝ ∞ (Ψ p)) (m : ℕ)
    (hint : Integrable (fun z : (X × ℝ) × ℝ =>
      E z.1 * ((iteratedDeriv m (Ψ z.1.1) (z.1.2 + z.2) : ℝ) : ℂ)) (ν.prod (volume.restrict (Ioc 0 h))))
    (hzero : ∀ t ∈ Ioc 0 h, ∫ q, E q * ((iteratedDeriv m (Ψ q.1) (q.2 + t) : ℝ) : ℂ) ∂ν = 0) :
    ∫ q, E q * ((iteratedDeriv m (shiftIntegral h (Ψ q.1)) q.2 : ℝ) : ℂ) ∂ν = 0 := by
  have e : ∀ q : X × ℝ, ((iteratedDeriv m (shiftIntegral h (Ψ q.1)) q.2 : ℝ) : ℂ) =
      ∫ t in Ioc 0 h, ((iteratedDeriv m (Ψ q.1) (q.2 + t) : ℝ) : ℂ) := by
    intro q
    rw [iteratedDeriv_shiftIntegral h (hΨ q.1) m]
    unfold shiftIntegral
    rw [intervalIntegral.integral_of_le hh]
    first
      | exact (integral_ofReal (𝕜 := ℂ)).symm
      | exact (integral_complex_ofReal).symm
      | exact integral_ofReal.symm
      | norm_cast
  refine (integral_congr_ae (Eventually.of_forall fun q => ?_)).trans
    (C4e4.integral_mul_shiftAvg_eq_zero (Φ := fun q => ((iteratedDeriv m (Ψ q.1) q.2 : ℝ) : ℂ)) hint hzero)
  show E q * _ = E q * ∫ t in Ioc 0 h, ((iteratedDeriv m (Ψ q.1) (q.2 + t) : ℝ) : ℂ)
  rw [e q]

/-- **Iterated shift averaging.** If the derivative pairing vanishes on a class `S` of parameter-dependent
smooth tests closed under positive `u`-shifts (up to `h`), it vanishes on every `k`-fold shift integral of a
member of `S`, given joint integrability at each stage. -/
theorem integral_iteratedDeriv_iterShift_eq_zero {S : Set (X → ℝ → ℝ)} {h : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (hS : ∀ Φ ∈ S, ∀ p, ContDiff ℝ ∞ (Φ p))
    (hStr : ∀ Φ ∈ S, ∀ t ∈ Ioc 0 h, (fun p u => Φ p (u + t)) ∈ S)
    (hint : ∀ k, ∀ Φ ∈ S, Integrable (fun z : (X × ℝ) × ℝ =>
      E z.1 * ((iteratedDeriv m (iterShift h k (Φ z.1.1)) (z.1.2 + z.2) : ℝ) : ℂ))
      (ν.prod (volume.restrict (Ioc 0 h))))
    (hzero : ∀ Φ ∈ S, ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0) :
    ∀ k, ∀ Φ ∈ S, ∫ q, E q * ((iteratedDeriv m (iterShift h k (Φ q.1)) q.2 : ℝ) : ℂ) ∂ν = 0 := by
  intro k
  induction k with
  | zero => intro Φ hΦ; simpa [iterShift] using hzero Φ hΦ
  | succ k ih =>
    intro Φ hΦ
    simp only [iterShift_succ]
    refine integral_iteratedDeriv_shiftIntegral_eq_zero (Ψ := fun p => iterShift h k (Φ p)) hh
      (fun p => contDiff_iterShift h k (hS Φ hΦ p)) m (hint k Φ hΦ) ?_
    intro t ht
    have h1 := ih _ (hStr Φ hΦ t ht)
    simpa only [iterShift_comp_add_const, iteratedDeriv_comp_add_const] using h1

/-- **The forward-difference form.** With `k = m`: the pairing of `E` with the `m`-th forward difference
(step `h`) of every member of `S` vanishes. -/
theorem integral_fwdDiff_eq_zero {S : Set (X → ℝ → ℝ)} {h : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (hS : ∀ Φ ∈ S, ∀ p, ContDiff ℝ ∞ (Φ p))
    (hStr : ∀ Φ ∈ S, ∀ t ∈ Ioc 0 h, (fun p u => Φ p (u + t)) ∈ S)
    (hint : ∀ k, ∀ Φ ∈ S, Integrable (fun z : (X × ℝ) × ℝ =>
      E z.1 * ((iteratedDeriv m (iterShift h k (Φ z.1.1)) (z.1.2 + z.2) : ℝ) : ℂ))
      (ν.prod (volume.restrict (Ioc 0 h))))
    (hzero : ∀ Φ ∈ S, ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0)
    {Φ : X → ℝ → ℝ} (hΦ : Φ ∈ S) :
    ∫ q, E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0 := by
  have h1 := integral_iteratedDeriv_iterShift_eq_zero hh m hS hStr hint hzero m Φ hΦ
  have e : ∀ p, iteratedDeriv m (iterShift h m (Φ p)) = (C4c2.fwdDiff h)^[m] (Φ p) :=
    fun p => iteratedDeriv_iterShift h (hS Φ hΦ p) m
  simpa only [e] using h1

end C4e7
end C4e7part

#print axioms C4e7.iteratedDeriv_shiftIntegral
#print axioms C4e7.integral_iteratedDeriv_iterShift_eq_zero
#print axioms C4e7.integral_fwdDiff_eq_zero
