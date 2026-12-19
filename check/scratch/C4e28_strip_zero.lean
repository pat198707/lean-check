import Mathlib
/-! # C4e28: a polynomial slice forces the strip function to vanish (camp 3, pure Mathlib)

Abstract tail of the shear route. If `E : ℝ × ℝ → ℂ` is locally integrable, has continuous slices `u ↦ E (p, u)`,
and its pairing with `(d/du)^(N+1)` of every shear-class test vanishes, then for almost every `p` the slice of `E`
is a polynomial of degree `≤ N` on every interval (`C4e27.ae_slice_poly`). If moreover, for every `p`, `E (p, ·)` is
the real-edge value of a continuous function `F p` that equals the top member `G p (N+1)` of a holomorphic
primitive chain on a strip `(a, b) × (0, c)`, then `G p 0 = 0` on that strip for almost every `p`
(`B4.zero_of_edge_poly`). The C4e27 file and the reflection / polynomial-edge parts of the C4d file are repeated
unchanged below. -/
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


section C4e9part
open MeasureTheory Set Filter

namespace C4e9

theorem integrable_mul_of_bound {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {E : Y → ℂ} {G : Y × ℝ → ℝ} {K : Set Y} {s : Set ℝ} {C : ℝ}
    (hK : MeasurableSet K) (hs : MeasurableSet s) (hsf : volume s < ⊤)
    (hE : IntegrableOn E K ν) (hEm : AEStronglyMeasurable E ν)
    (hGm : AEStronglyMeasurable G (ν.prod (volume.restrict s)))
    (hbd : ∀ q, ∀ t ∈ s, |G (q, t)| ≤ C)
    (hsupp : ∀ q, ∀ t ∈ s, q ∉ K → G (q, t) = 0) :
    Integrable (fun z : Y × ℝ => E z.1 * (G z : ℂ)) (ν.prod (volume.restrict s)) := by
  have hEi : Integrable (K.indicator E) ν := hE.integrable_indicator hK
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hsf⟩
  have h1 : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict s) := integrable_const _
  have hdom : Integrable (fun z : Y × ℝ => C * (‖K.indicator E z.1‖ * (1:ℝ)))
      (ν.prod (volume.restrict s)) := by
    first
      | exact (hEi.norm.mul_prod h1).const_mul C
      | exact (Integrable.mul_prod hEi.norm h1).const_mul C
      | exact (MeasureTheory.Integrable.prod_mul hEi.norm h1).const_mul C
  refine hdom.mono' ?_ ?_
  · have hE1 : AEStronglyMeasurable (fun z : Y × ℝ => E z.1) (ν.prod (volume.restrict s)) := by
      first
        | exact hEm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
        | exact hEm.comp_fst
        | exact hEm.prod_mk_left
    exact hE1.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hGm)
  · have hae : ∀ᵐ z ∂(ν.prod (volume.restrict s)), z.2 ∈ s := by
      first
        | exact (Measure.quasiMeasurePreserving_snd).ae (ae_restrict_mem hs)
        | (rw [ae_iff]
           have e : {z : Y × ℝ | ¬ z.2 ∈ s} = univ ×ˢ sᶜ := by ext z; simp
           rw [e, Measure.prod_prod, Measure.restrict_apply hs.compl, compl_inter_self,
             measure_empty, mul_zero])
    filter_upwards [hae] with z hz
    obtain ⟨q, t⟩ := z
    have hz' : t ∈ s := hz
    show ‖E q * ((G (q, t) : ℝ) : ℂ)‖ ≤ C * (‖K.indicator E q‖ * 1)
    by_cases hq : q ∈ K
    · rw [indicator_of_mem hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_one]
      calc ‖E q‖ * |G (q, t)| ≤ ‖E q‖ * C :=
            mul_le_mul_of_nonneg_left (hbd q t hz') (norm_nonneg _)
        _ = C * ‖E q‖ := mul_comm _ _
    · simp [hq, hsupp q t hz' hq]

end C4e9
end C4e9part

/-! # C4e10: the concrete integrability hint for C4e7 (uniform support + uniform derivative bound).
Joint a.e.-strong measurability of `(q,t) ↦ ∂^m (I_h^k Φ_{q.1}) (q.2 + t)` is still a HYPOTHESIS (`hGm`). -/
section C4e10part
open MeasureTheory Set Filter
open scoped ContDiff

namespace C4e10

lemma abs_shiftIntegral_le {h M : ℝ} (hh : 0 ≤ h) {g : ℝ → ℝ} (hg : ∀ x, |g x| ≤ M) (x : ℝ) :
    |C4c1.shiftIntegral h g x| ≤ h * M := by
  unfold C4c1.shiftIntegral
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := M)
    (f := fun t => g (x + t)) (fun t _ => by simpa only [Real.norm_eq_abs] using hg (x + t))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hh] at H
  calc _ ≤ M * h := H
    _ = h * M := mul_comm _ _

/-- Uniform bound: `sup |∂^m I_h^k ψ| ≤ h^k · sup |∂^m ψ|`. -/
theorem abs_iteratedDeriv_iterShift_le {h M : ℝ} (hh : 0 ≤ h) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (m : ℕ) (hM : ∀ x, |iteratedDeriv m ψ x| ≤ M) (k : ℕ) (x : ℝ) :
    |iteratedDeriv m (C4c2.iterShift h k ψ) x| ≤ h ^ k * M := by
  induction k generalizing x with
  | zero => simpa [C4c2.iterShift] using hM x
  | succ k ih =>
    rw [C4c2.iterShift_succ, C4e7.iteratedDeriv_shiftIntegral h (C4c2.contDiff_iterShift h k hψ) m]
    calc _ ≤ h * (h ^ k * M) := abs_shiftIntegral_le hh ih x
      _ = h ^ (k + 1) * M := by ring

/-- A function vanishing on an open set has all iterated derivatives vanishing there. -/
theorem iteratedDeriv_eq_zero_of_isOpen {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ x ∈ U, f x = 0) : ∀ m : ℕ, ∀ x ∈ U, iteratedDeriv m f x = 0 := by
  intro m
  induction m with
  | zero => intro x hx; simpa using hf x hx
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m f =ᶠ[nhds x] fun _ => (0:ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) ih
    rw [hev.deriv_eq]
    simp

/-- Support: `∂^m I_h^k ψ` vanishes off `[a - k h, b]`. -/
theorem iteratedDeriv_iterShift_eq_zero_of_notMem {h a b : ℝ} (hh : 0 ≤ h) {ψ : ℝ → ℝ}
    (hψ : ∀ u, u ∉ Icc a b → ψ u = 0) (k m : ℕ) {x : ℝ} (hx : x ∉ Icc (a - k * h) b) :
    iteratedDeriv m (C4c2.iterShift h k ψ) x = 0 :=
  iteratedDeriv_eq_zero_of_isOpen isClosed_Icc.isOpen_compl
    (fun y hy => C4c2.iterShift_eq_zero_of_notMem hh hψ k hy) m x hx

/-- **The concrete hint for C4e7** (one stage `k`): uniform support `Icc a b`, uniform bound `M` on `∂^m Φ_p`,
`E` integrable on the slab `{q | q.2 ∈ [a - (k+1)h, b]}`, plus joint measurability of the integrand. -/
theorem hint_of_uniform {X : Type*} [MeasurableSpace X] {ν : Measure (X × ℝ)} [SFinite ν]
    {E : X × ℝ → ℂ} {h a b : ℝ} (hh : 0 ≤ h) (m k : ℕ) {Φ : X → ℝ → ℝ}
    (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (hsupp : ∀ p u, u ∉ Icc a b → Φ p u = 0)
    {M : ℝ} (hM : ∀ p x, |iteratedDeriv m (Φ p) x| ≤ M)
    (hE : IntegrableOn E (Prod.snd ⁻¹' Icc (a - (k + 1) * h) b) ν) (hEm : AEStronglyMeasurable E ν)
    (hGm : AEStronglyMeasurable (fun z : (X × ℝ) × ℝ =>
      iteratedDeriv m (C4c2.iterShift h k (Φ z.1.1)) (z.1.2 + z.2)) (ν.prod (volume.restrict (Ioc 0 h)))) :
    Integrable (fun z : (X × ℝ) × ℝ =>
      E z.1 * ((iteratedDeriv m (C4c2.iterShift h k (Φ z.1.1)) (z.1.2 + z.2) : ℝ) : ℂ))
      (ν.prod (volume.restrict (Ioc 0 h))) := by
  have hfin : volume (Ioc (0:ℝ) h) < ⊤ := by
    first
      | exact measure_Ioc_lt_top
      | simp
  refine C4e9.integrable_mul_of_bound (G := fun z : (X × ℝ) × ℝ =>
      iteratedDeriv m (C4c2.iterShift h k (Φ z.1.1)) (z.1.2 + z.2)) (C := h ^ k * M)
    (measurableSet_Icc.preimage measurable_snd) measurableSet_Ioc hfin hE hEm hGm ?_ ?_
  · intro q t _
    exact abs_iteratedDeriv_iterShift_le hh (hΦ q.1) m (hM q.1) k _
  · intro q t ht hq
    refine iteratedDeriv_iterShift_eq_zero_of_notMem hh (hsupp q.1) k m ?_
    intro hmem
    apply hq
    simp only [mem_preimage, mem_Icc] at hmem ⊢
    obtain ⟨ht1, ht2⟩ := ht
    constructor <;> nlinarith [hmem.1, hmem.2, ht1, ht2]

/-- `hGm` from plain measurability of the uncurried `(p,u) ↦ g p u`. -/
theorem aestronglyMeasurable_shift_of_measurable {X : Type*} [MeasurableSpace X]
    {μ : Measure ((X × ℝ) × ℝ)} {g : X → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) :
    AEStronglyMeasurable (fun z : (X × ℝ) × ℝ => g z.1.1 (z.1.2 + z.2)) μ := by
  have hmap : Measurable (fun z : (X × ℝ) × ℝ => (z.1.1, z.1.2 + z.2)) := by
    first
      | exact measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)
      | exact measurable_fst.fst.prod_mk (measurable_fst.snd.add measurable_snd)
  exact (hg.comp hmap).aestronglyMeasurable

end C4e10
end C4e10part


/-! # C4e11: measurability in the parameter (discharges `hGm` of C4e10.hint_of_uniform from measurability of
`(p,u) ↦ ∂^m Φ_p u`). -/
section C4e11part
open MeasureTheory Set Filter
open scoped ContDiff

namespace C4e11

/-- The shift integral preserves joint measurability. -/
theorem measurable_shiftIntegral {X : Type*} [MeasurableSpace X] {g : X → ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry fun p => C4c1.shiftIntegral h (g p)) := by
  have hF : StronglyMeasurable (fun z : (X × ℝ) × ℝ => g z.1.1 (z.1.2 + z.2)) := by
    have hmap : Measurable (fun z : (X × ℝ) × ℝ => (z.1.1, z.1.2 + z.2)) := by
      first
        | exact measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)
        | exact measurable_fst.fst.prod_mk (measurable_fst.snd.add measurable_snd)
    exact (hg.comp hmap).stronglyMeasurable
  have hI : StronglyMeasurable (fun q : X × ℝ =>
      ∫ t, g q.1 (q.2 + t) ∂(volume.restrict (Ioc (0:ℝ) h))) := by
    first
      | exact hF.integral_prod_right'
      | exact StronglyMeasurable.integral_prod_right' (f := fun z : (X × ℝ) × ℝ => g z.1.1 (z.1.2 + z.2)) hF
      | exact hF.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) h))
  have e : (Function.uncurry fun p => C4c1.shiftIntegral h (g p)) =
      fun q : X × ℝ => ∫ t, g q.1 (q.2 + t) ∂(volume.restrict (Ioc (0:ℝ) h)) := by
    funext q
    obtain ⟨p, x⟩ := q
    show C4c1.shiftIntegral h (g p) x = _
    unfold C4c1.shiftIntegral
    rw [intervalIntegral.integral_of_le hh]
  rw [e]
  exact hI.measurable

theorem measurable_iterShift {X : Type*} [MeasurableSpace X] {g : X → ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hg : Measurable (Function.uncurry g)) (k : ℕ) :
    Measurable (Function.uncurry fun p => C4c2.iterShift h k (g p)) := by
  induction k with
  | zero => simpa [C4c2.iterShift] using hg
  | succ k ih =>
    simp only [C4c2.iterShift_succ]
    exact measurable_shiftIntegral hh ih

/-- `∂^m` commutes with `I_h^k` (smooth case). -/
theorem iteratedDeriv_iterShift_comm (h : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (m k : ℕ) :
    iteratedDeriv m (C4c2.iterShift h k ψ) = C4c2.iterShift h k (iteratedDeriv m ψ) := by
  induction k with
  | zero => simp [C4c2.iterShift]
  | succ k ih =>
    rw [C4c2.iterShift_succ, C4c2.iterShift_succ,
      C4e7.iteratedDeriv_shiftIntegral h (C4c2.contDiff_iterShift h k hψ) m, ih]

/-- **`hGm` discharged**: joint measurability of `(p,u) ↦ ∂^m Φ_p u` suffices. -/
theorem measurable_iteratedDeriv_iterShift {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ} {h : ℝ}
    (hh : 0 ≤ h) (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (m k : ℕ)
    (hmeas : Measurable (Function.uncurry fun p u => iteratedDeriv m (Φ p) u)) :
    Measurable (Function.uncurry fun p u => iteratedDeriv m (C4c2.iterShift h k (Φ p)) u) := by
  have e : (fun p u => iteratedDeriv m (C4c2.iterShift h k (Φ p)) u) =
      fun p => C4c2.iterShift h k (iteratedDeriv m (Φ p)) := by
    funext p u
    rw [iteratedDeriv_iterShift_comm h (hΦ p) m k]
  rw [e]
  exact measurable_iterShift hh (g := fun p => iteratedDeriv m (Φ p)) hmeas k

/-- **C4e7's `hint` from plain uniform data** (support, bound, joint measurability of `∂^m Φ`). -/
theorem hint_full {X : Type*} [MeasurableSpace X] {ν : Measure (X × ℝ)} [SFinite ν]
    {E : X × ℝ → ℂ} {h a b : ℝ} (hh : 0 ≤ h) (m k : ℕ) {Φ : X → ℝ → ℝ}
    (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (hsupp : ∀ p u, u ∉ Icc a b → Φ p u = 0)
    {M : ℝ} (hM : ∀ p x, |iteratedDeriv m (Φ p) x| ≤ M)
    (hmeas : Measurable (Function.uncurry fun p u => iteratedDeriv m (Φ p) u))
    (hE : IntegrableOn E (Prod.snd ⁻¹' Icc (a - (k + 1) * h) b) ν) (hEm : AEStronglyMeasurable E ν) :
    Integrable (fun z : (X × ℝ) × ℝ =>
      E z.1 * ((iteratedDeriv m (C4c2.iterShift h k (Φ z.1.1)) (z.1.2 + z.2) : ℝ) : ℂ))
      (ν.prod (volume.restrict (Ioc 0 h))) :=
  C4e10.hint_of_uniform hh m k hΦ hsupp hM hE hEm
    (C4e10.aestronglyMeasurable_shift_of_measurable
      (g := fun p u => iteratedDeriv m (C4c2.iterShift h k (Φ p)) u)
      (measurable_iteratedDeriv_iterShift hh hΦ m k hmeas))

end C4e11
end C4e11part


/-! # C4e12: C4e7's forward-difference vanishing for a concrete, shift-closed test class (UNCHECKED draft).
`testClass m`: smooth in `u` for each parameter, support in SOME interval `Icc a b` uniform in `p`, uniform bound on
`∂^m Φ_p`, joint measurability of `(p,u) ↦ ∂^m Φ_p u`. Closed under all shifts (support moves to `Icc (a-t) (b-t)`).
Needs `E` integrable on every slab `Prod.snd ⁻¹' Icc A B`. -/
section C4e12part
open MeasureTheory Set Filter
open scoped ContDiff

namespace C4e12

variable {X : Type*} [MeasurableSpace X]

def testClass (X : Type*) [MeasurableSpace X] (m : ℕ) : Set (X → ℝ → ℝ) :=
  {Φ | (∀ p, ContDiff ℝ ∞ (Φ p)) ∧ (∃ a b : ℝ, ∀ p u, u ∉ Icc a b → Φ p u = 0) ∧
       (∃ M : ℝ, ∀ p x, |iteratedDeriv m (Φ p) x| ≤ M) ∧
       Measurable (Function.uncurry fun p u => iteratedDeriv m (Φ p) u)}

lemma shift_mem {m : ℕ} {Φ : X → ℝ → ℝ} (hΦ : Φ ∈ testClass X m) (t : ℝ) :
    (fun p u => Φ p (u + t)) ∈ testClass X m := by
  obtain ⟨hs, ⟨a, b, hab⟩, ⟨M, hM⟩, hme⟩ := hΦ
  refine ⟨fun p => (hs p).comp (contDiff_id.add contDiff_const),
    ⟨a - t, b - t, fun p u hu => hab p (u + t) ?_⟩, ⟨M, fun p x => ?_⟩, ?_⟩
  · intro hmem; apply hu; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · rw [iteratedDeriv_comp_add_const]; exact hM p (x + t)
  · have e : (Function.uncurry fun p u => iteratedDeriv m (fun u => Φ p (u + t)) u) =
        (Function.uncurry fun p u => iteratedDeriv m (Φ p) u) ∘ (fun q : X × ℝ => (q.1, q.2 + t)) := by
      funext q
      simp only [Function.uncurry, Function.comp, iteratedDeriv_comp_add_const]
    rw [e]
    first
      | exact hme.comp (measurable_fst.prodMk (measurable_snd.add_const t))
      | exact hme.comp (measurable_fst.prod_mk (measurable_snd.add_const t))

/-- **Forward-difference vanishing on the concrete class**: C4e7.integral_fwdDiff_eq_zero with every
integrability hint discharged by C4e11.hint_full. -/
theorem integral_fwdDiff_eq_zero_testClass {ν : Measure (X × ℝ)} [SFinite ν] {E : X × ℝ → ℂ} {h : ℝ}
    (hh : 0 ≤ h) (m : ℕ)
    (hE : ∀ A B : ℝ, IntegrableOn E (Prod.snd ⁻¹' Icc A B) ν) (hEm : AEStronglyMeasurable E ν)
    (hzero : ∀ Φ ∈ testClass X m, ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0)
    {Φ : X → ℝ → ℝ} (hΦ : Φ ∈ testClass X m) :
    ∫ q, E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0 :=
  C4e7.integral_fwdDiff_eq_zero hh m (fun Ψ hΨ => hΨ.1) (fun Ψ hΨ t _ => shift_mem hΨ t)
    (fun k Ψ hΨ => by
      obtain ⟨hs, ⟨a, b, hab⟩, ⟨M, hM⟩, hme⟩ := hΨ
      exact C4e11.hint_full hh m k hs hab hM hme (hE _ _) hEm)
    hzero hΦ

end C4e12
end C4e12part


section C4e13part
open MeasureTheory Set Filter
open scoped ContDiff

namespace C4e13

/-- **Forward-difference vanishing on a shift-closed subclass** of `C4e12.testClass`: only the
pairing on the subclass `S` needs to vanish (S2 gives vanishing on shear tensor tests only). -/
theorem integral_fwdDiff_eq_zero_of_subclass {X : Type*} [MeasurableSpace X]
    {ν : Measure (X × ℝ)} [SFinite ν] {E : X × ℝ → ℂ} {h : ℝ}
    (hh : 0 ≤ h) (m : ℕ) {S : Set (X → ℝ → ℝ)} (hSsub : S ⊆ C4e12.testClass X m)
    (hStr : ∀ Φ ∈ S, ∀ t : ℝ, (fun p u => Φ p (u + t)) ∈ S)
    (hE : ∀ A B : ℝ, IntegrableOn E (Prod.snd ⁻¹' Icc A B) ν) (hEm : AEStronglyMeasurable E ν)
    (hzero : ∀ Φ ∈ S, ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0)
    {Φ : X → ℝ → ℝ} (hΦ : Φ ∈ S) :
    ∫ q, E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0 :=
  C4e7.integral_fwdDiff_eq_zero hh m (fun Ψ hΨ => (hSsub hΨ).1) (fun Ψ hΨ t _ => hStr Ψ hΨ t)
    (fun k Ψ hΨ => by
      obtain ⟨hs, ⟨a, b, hab⟩, ⟨M, hM⟩, hme⟩ := hSsub hΨ
      exact C4e11.hint_full hh m k hs hab hM hme (hE _ _) hEm)
    hzero hΦ

/-- Shear tensor test: original-coordinate tensor test `t0(x0) t1(x1)` written in `(a, u)` with
`x0 = a - u`, `x1 = a + u`. -/
def shear (t0 t1 : ℝ → ℝ) : ℝ → ℝ → ℝ := fun a u => t0 (a - u) * t1 (a + u)

/-- A `u`-shifted shear tensor test is again a shear tensor test (with shifted factors). -/
lemma shear_shift (t0 t1 : ℝ → ℝ) (t : ℝ) :
    (fun a u => shear t0 t1 a (u + t)) = shear (fun x => t0 (x - t)) (fun x => t1 (x + t)) := by
  funext a u
  show t0 (a - (u + t)) * t1 (a + (u + t)) = t0 (a - u - t) * t1 (a + u + t)
  rw [show a - (u + t) = a - u - t by ring, show a + (u + t) = a + u + t by ring]

lemma contDiff_shear {t0 t1 : ℝ → ℝ} (h0 : ContDiff ℝ ∞ t0) (h1 : ContDiff ℝ ∞ t1) (a : ℝ) :
    ContDiff ℝ ∞ (shear t0 t1 a) :=
  (h0.comp (contDiff_const.sub contDiff_id)).mul (h1.comp (contDiff_const.add contDiff_id))

/-- Uniform `u`-support of a shear tensor test (independent of `a`). -/
lemma shear_eq_zero_of_notMem {t0 t1 : ℝ → ℝ} {R : ℝ}
    (h0 : ∀ x, x ∉ Icc (-R) R → t0 x = 0) (h1 : ∀ x, x ∉ Icc (-R) R → t1 x = 0)
    (a u : ℝ) (hu : u ∉ Icc (-R) R) : shear t0 t1 a u = 0 := by
  by_cases A : a - u ∈ Icc (-R) R
  · have B : a + u ∉ Icc (-R) R := by
      intro hB; apply hu
      exact ⟨by linarith [A.1, A.2, hB.1, hB.2], by linarith [A.1, A.2, hB.1, hB.2]⟩
    simp only [shear, h1 _ B, mul_zero]
  · simp only [shear, h0 _ A, zero_mul]

/-- Factor class: smooth, vanishing off some `Icc (-R) R`. Closed under translation. -/
def factorClass : Set (ℝ → ℝ) :=
  {f | ContDiff ℝ ∞ f ∧ ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → f x = 0}

lemma factorClass_shift {f : ℝ → ℝ} (hf : f ∈ factorClass) (t : ℝ) :
    (fun x => f (x + t)) ∈ factorClass := by
  obtain ⟨hs, R, hR⟩ := hf
  refine ⟨hs.comp (contDiff_id.add contDiff_const), R + |t|, fun x hx => hR _ ?_⟩
  intro hmem; apply hx
  constructor
  · linarith [hmem.1, hmem.2, neg_abs_le t, le_abs_self t]
  · linarith [hmem.1, hmem.2, neg_abs_le t, le_abs_self t]

lemma factorClass_shift_sub {f : ℝ → ℝ} (hf : f ∈ factorClass) (t : ℝ) :
    (fun x => f (x - t)) ∈ factorClass := by
  simpa only [sub_eq_add_neg] using factorClass_shift hf (-t)

/-- Shear tensor tests built from the factor class. -/
def shearClass : Set (ℝ → ℝ → ℝ) :=
  {Φ | ∃ t0 ∈ factorClass, ∃ t1 ∈ factorClass, Φ = shear t0 t1}

/-- The shear class is closed under every `u`-shift (hypothesis `hStr` of the subclass theorem). -/
lemma shearClass_shift {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ shearClass) (t : ℝ) :
    (fun a u => Φ a (u + t)) ∈ shearClass := by
  obtain ⟨t0, h0, t1, h1, rfl⟩ := hΦ
  exact ⟨_, factorClass_shift_sub h0 t, _, factorClass_shift h1 t, shear_shift t0 t1 t⟩

/-- Smoothness and uniform `u`-support parts of `shearClass ⊆ C4e12.testClass ℝ m`
(the uniform derivative bound and joint measurability are the remaining parts). -/
lemma shearClass_smooth_support {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ shearClass) :
    (∀ p, ContDiff ℝ ∞ (Φ p)) ∧ (∃ a b : ℝ, ∀ p u, u ∉ Icc a b → Φ p u = 0) := by
  obtain ⟨t0, ⟨s0, R0, hR0⟩, t1, ⟨s1, R1, hR1⟩, rfl⟩ := hΦ
  refine ⟨contDiff_shear s0 s1, -(max R0 R1), max R0 R1, fun p u hu => ?_⟩
  apply shear_eq_zero_of_notMem (R := max R0 R1) _ _ p u hu
  · intro x hx; apply hR0; intro hm; apply hx
    exact ⟨by linarith [hm.1, le_max_left R0 R1], by linarith [hm.2, le_max_left R0 R1]⟩
  · intro x hx; apply hR1; intro hm; apply hx
    exact ⟨by linarith [hm.1, le_max_right R0 R1], by linarith [hm.2, le_max_right R0 R1]⟩

/-! ### C4e14: uniform bound and joint continuity of `∂^m_u shear` (last two conjuncts of testClass) -/

lemma factorClass_deriv {f : ℝ → ℝ} (hf : f ∈ factorClass) : deriv f ∈ factorClass := by
  obtain ⟨hs, R, hR⟩ := hf
  refine ⟨(contDiff_infty_iff_deriv.1 hs).2, R, fun x hx => ?_⟩
  have hopen : IsOpen (Icc (-R) R)ᶜ := isClosed_Icc.isOpen_compl
  have hev : f =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with y hy using hR y hy
  rw [hev.deriv_eq]; simp

lemma factorClass_neg {f : ℝ → ℝ} (hf : f ∈ factorClass) : (fun x => -f x) ∈ factorClass := by
  obtain ⟨hs, R, hR⟩ := hf
  exact ⟨hs.neg, R, fun x hx => by simp [hR x hx]⟩

lemma factorClass_bdd {f : ℝ → ℝ} (hf : f ∈ factorClass) : ∃ C, ∀ x, |f x| ≤ C := by
  obtain ⟨hs, R, hR⟩ := hf
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hs.continuous.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · have := hC x hx; rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)
  · rw [hR x hx, abs_zero]; exact le_max_right _ _

lemma deriv_shear {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (a : ℝ) :
    deriv (shear f g a) = fun u => shear (fun x => -deriv f x) g a u + shear f (deriv g) a u := by
  funext u
  have h1 : HasDerivAt (fun u => f (a - u)) (-deriv f (a - u)) u := by
    have := (hf (a - u)).hasDerivAt.comp u ((hasDerivAt_id u).const_sub a)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun u => g (a + u)) (deriv g (a + u)) u := by
    have := (hg (a + u)).hasDerivAt.comp u ((hasDerivAt_id u).const_add a)
    simpa [Function.comp_def] using this
  have hd : HasDerivAt (fun u => f (a - u) * g (a + u))
      (-deriv f (a - u) * g (a + u) + f (a - u) * deriv g (a + u)) u := h1.mul h2
  rw [show shear f g a = fun u => f (a - u) * g (a + u) from rfl, hd.deriv]
  simp only [shear]
  try ring

lemma iteratedDeriv_add' {F G : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun u => F u + G u) x = iteratedDeriv m F x + iteratedDeriv m G x := by
  have hF' : ContDiff ℝ m F := contDiff_infty.1 hF m
  have hG' : ContDiff ℝ m G := contDiff_infty.1 hG m
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [show (fun u => F u + G u) = F + G from rfl]
  first
    | rw [iteratedFDeriv_add_apply hF'.contDiffAt hG'.contDiffAt]; first | rfl | simp
    | rw [iteratedFDeriv_add_apply hF' hG']; first | rfl | simp
    | rw [iteratedFDeriv_add hF' hG']; first | rfl | simp

/-- Joint continuity and a uniform bound for `(a, u) ↦ ∂^m_u shear t0 t1 a u`. -/
lemma shear_iteratedDeriv_cont_bdd (m : ℕ) : ∀ f ∈ factorClass, ∀ g ∈ factorClass,
    Continuous (Function.uncurry fun a u => iteratedDeriv m (shear f g a) u) ∧
      ∃ M, ∀ a u, |iteratedDeriv m (shear f g a) u| ≤ M := by
  induction m with
  | zero =>
    intro f hf g hg
    simp only [iteratedDeriv_zero]
    obtain ⟨Cf, hCf⟩ := factorClass_bdd hf
    obtain ⟨Cg, hCg⟩ := factorClass_bdd hg
    refine ⟨?_, Cf * Cg, fun a u => ?_⟩
    · change Continuous fun q : ℝ × ℝ => f (q.1 - q.2) * g (q.1 + q.2)
      exact (hf.1.continuous.comp (continuous_fst.sub continuous_snd)).mul
        (hg.1.continuous.comp (continuous_fst.add continuous_snd))
    · simp only [shear, abs_mul]
      exact mul_le_mul (hCf _) (hCg _) (abs_nonneg _) (le_trans (abs_nonneg _) (hCf 0))
  | succ m ih =>
    intro f hf g hg
    have hf' := factorClass_neg (factorClass_deriv hf)
    have hg' := factorClass_deriv hg
    have e : ∀ a u, iteratedDeriv (m + 1) (shear f g a) u =
        iteratedDeriv m (shear (fun x => -deriv f x) g a) u + iteratedDeriv m (shear f (deriv g) a) u := by
      intro a u
      rw [iteratedDeriv_succ', deriv_shear (contDiff_infty_iff_deriv.1 hf.1).1
        (contDiff_infty_iff_deriv.1 hg.1).1 a]
      exact iteratedDeriv_add' (contDiff_shear hf'.1 hg.1 a) (contDiff_shear hf.1 hg'.1 a) m u
    obtain ⟨c1, M1, hM1⟩ := ih _ hf' _ hg
    obtain ⟨c2, M2, hM2⟩ := ih _ hf _ hg'
    refine ⟨?_, M1 + M2, fun a u => ?_⟩
    · have : (Function.uncurry fun a u => iteratedDeriv (m + 1) (shear f g a) u) =
          (Function.uncurry fun a u => iteratedDeriv m (shear (fun x => -deriv f x) g a) u) +
          (Function.uncurry fun a u => iteratedDeriv m (shear f (deriv g) a) u) := by
        funext q; exact e q.1 q.2
      rw [this]; exact c1.add c2
    · rw [e]; exact le_trans (abs_add_le _ _) (add_le_add (hM1 a u) (hM2 a u))

/-- **Shear tensor tests are in the concrete test class** (all four conjuncts). -/
theorem shearClass_subset_testClass (m : ℕ) : shearClass ⊆ C4e12.testClass ℝ m := by
  intro Φ hΦ
  obtain ⟨hs, hsupp⟩ := shearClass_smooth_support hΦ
  obtain ⟨t0, h0, t1, h1, rfl⟩ := hΦ
  obtain ⟨hc, M, hM⟩ := shear_iteratedDeriv_cont_bdd m t0 h0 t1 h1
  exact ⟨hs, hsupp, ⟨M, hM⟩, hc.measurable⟩

/-- C4e13.integral_fwdDiff_eq_zero_of_subclass specialised to the shear tensor tests. -/
theorem integral_fwdDiff_eq_zero_shear {ν : Measure (ℝ × ℝ)} [SFinite ν] {E : ℝ × ℝ → ℂ} {h : ℝ}
    (hh : 0 ≤ h) (m : ℕ)
    (hE : ∀ A B : ℝ, IntegrableOn E (Prod.snd ⁻¹' Icc A B) ν) (hEm : AEStronglyMeasurable E ν)
    (hzero : ∀ Φ ∈ shearClass, ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0)
    {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ shearClass) :
    ∫ q, E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ) ∂ν = 0 :=
  integral_fwdDiff_eq_zero_of_subclass hh m (shearClass_subset_testClass m)
    (fun Ψ hΨ t => shearClass_shift hΨ t) hE hEm hzero hΦ

end C4e13
end C4e13part


/-! ## C4e14 (shear change of variables), unchanged -/
section C4e14part
open MeasureTheory Module

namespace C4e14

/-- The shear `(a, u) ↦ (a - u, a + u)` as a linear map, written by its matrix. -/
noncomputable def shearL : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) !![1, -1; 1, 1]

lemma shearL_apply (p : ℝ × ℝ) : shearL p = (p.1 - p.2, p.1 + p.2) := by
  rw [shearL, Matrix.toLin_finTwoProd_apply]
  simp only [Prod.mk.injEq]
  constructor <;> ring

lemma det_shearL : LinearMap.det shearL = 2 := by
  rw [shearL, LinearMap.det_toLin, Matrix.det_fin_two_of]
  norm_num

/-- The shear as a measurable equivalence (inverse `(x0, x1) ↦ ((x0 + x1)/2, (x1 - x0)/2)`). -/
noncomputable def shearE : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 - p.2, p.1 + p.2)
  invFun q := ((q.1 + q.2) / 2, (q.2 - q.1) / 2)
  left_inv p := by
    ext <;> first | (simp; done) | (simp; ring) | (dsimp only; ring)
  right_inv q := by
    ext <;> first | (simp; done) | (simp; ring) | (dsimp only; ring)
  measurable_toFun :=
    ((continuous_fst.sub continuous_snd).prodMk (continuous_fst.add continuous_snd)).measurable
  measurable_invFun :=
    (((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_snd.sub continuous_fst).div_const 2)).measurable

lemma shearE_apply (p : ℝ × ℝ) : shearE p = (p.1 - p.2, p.1 + p.2) := rfl

lemma coe_shearE : (shearE : ℝ × ℝ → ℝ × ℝ) = shearL := by
  funext p
  rw [shearE_apply, shearL_apply]

/-- Lebesgue measure pushed forward by the shear is half of Lebesgue measure. -/
theorem map_shearE :
    Measure.map shearE (volume : Measure (ℝ × ℝ)) = ENNReal.ofReal |(2 : ℝ)⁻¹| • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ)) (f := shearL)
    (by rw [det_shearL]; norm_num)
  rw [det_shearL] at h
  rw [coe_shearE]
  exact h

/-- Change of variables for the shear: `∫ F(a - u, a + u) d(a,u) = (1/2) • ∫ F`. -/
theorem integral_comp_shear {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : ℝ × ℝ → G) :
    ∫ p : ℝ × ℝ, F (p.1 - p.2, p.1 + p.2) = (1 / 2 : ℝ) • ∫ q : ℝ × ℝ, F q := by
  have h := integral_map_equiv shearE F (μ := (volume : Measure (ℝ × ℝ)))
  rw [map_shearE, integral_smul_measure] at h
  simp only [shearE_apply] at h
  rw [← h, ENNReal.toReal_ofReal (abs_nonneg _)]
  norm_num

/-- Integrability transfers along the shear. -/
theorem integrable_comp_shear {G : Type*} [NormedAddCommGroup G] {F : ℝ × ℝ → G}
    (hF : Integrable F) : Integrable (fun p : ℝ × ℝ => F (p.1 - p.2, p.1 + p.2)) := by
  have h1 : Integrable F (Measure.map shearE (volume : Measure (ℝ × ℝ))) := by
    rw [map_shearE]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  have h2 := (shearE.measurableEmbedding.integrable_map_iff).1 h1
  exact h2

/-- The pairing of `E ∘ shear` with the shear test is half the pairing of `E` with the tensor test. -/
theorem integral_shear_tensor (E : ℝ × ℝ → ℂ) (t0 t1 : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, E (p.1 - p.2, p.1 + p.2) * ((t0 (p.1 - p.2) * t1 (p.1 + p.2) : ℝ) : ℂ)
      = (1 / 2 : ℝ) • ∫ q : ℝ × ℝ, E q * ((t0 q.1 * t1 q.2 : ℝ) : ℂ) :=
  integral_comp_shear (fun q : ℝ × ℝ => E q * ((t0 q.1 * t1 q.2 : ℝ) : ℂ))

/-- Vanishing on a tensor test gives vanishing on the corresponding shear test. -/
theorem shear_pairing_eq_zero {E : ℝ × ℝ → ℂ} {t0 t1 : ℝ → ℝ}
    (h : ∫ q : ℝ × ℝ, E q * ((t0 q.1 * t1 q.2 : ℝ) : ℂ) = 0) :
    ∫ p : ℝ × ℝ, E (p.1 - p.2, p.1 + p.2) * ((t0 (p.1 - p.2) * t1 (p.1 + p.2) : ℝ) : ℂ) = 0 := by
  rw [integral_shear_tensor, h, smul_zero]

end C4e14
end C4e14part

/-! ## C4e15 (truncation in the parameter), unchanged -/
section C4e15part
open MeasureTheory Set

namespace C4e15

variable {X : Type*} [MeasurableSpace X]

lemma iteratedDeriv_zero_fun (n : ℕ) (x : ℝ) : iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  rw [iteratedDeriv_const]
  split_ifs <;> rfl

/-- Pairing with the truncated kernel equals pairing with the kernel, for tests vanishing off `s`. -/
theorem integral_indicator_eq {ν : Measure (X × ℝ)} {E : X × ℝ → ℂ} {s : Set X}
    {Ψ : X → ℝ → ℝ} (hΨ : ∀ p, p ∉ s → ∀ u, Ψ p u = 0) (m : ℕ) :
    ∫ q, (Prod.fst ⁻¹' s).indicator E q * ((iteratedDeriv m (Ψ q.1) q.2 : ℝ) : ℂ) ∂ν
      = ∫ q, E q * ((iteratedDeriv m (Ψ q.1) q.2 : ℝ) : ℂ) ∂ν := by
  congr 1
  funext q
  by_cases hq : q.1 ∈ s
  · rw [indicator_of_mem (show q ∈ Prod.fst ⁻¹' s from hq)]
  · have h0 : Ψ q.1 = fun _ => 0 := funext (hΨ q.1 hq)
    rw [h0, iteratedDeriv_zero_fun]
    simp

/-- Slab integrability of the truncated kernel from integrability on `s × [A, B]`. -/
theorem integrableOn_slab_indicator {ν : Measure (X × ℝ)} {E : X × ℝ → ℂ} {s : Set X}
    (hs : MeasurableSet s) {A B : ℝ}
    (hE : IntegrableOn E (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' Icc A B) ν) :
    IntegrableOn ((Prod.fst ⁻¹' s).indicator E) (Prod.snd ⁻¹' Icc A B) ν := by
  have hs' : MeasurableSet (Prod.fst ⁻¹' s : Set (X × ℝ)) := hs.preimage measurable_fst
  rw [IntegrableOn, integrable_indicator_iff hs', IntegrableOn, Measure.restrict_restrict hs']
  exact hE

/-- Measurability survives the truncation. -/
theorem aestronglyMeasurable_indicator {ν : Measure (X × ℝ)} {E : X × ℝ → ℂ} {s : Set X}
    (hs : MeasurableSet s) (hEm : AEStronglyMeasurable E ν) :
    AEStronglyMeasurable ((Prod.fst ⁻¹' s).indicator E) ν :=
  hEm.indicator (hs.preimage measurable_fst)

/-- Tests vanishing for parameters outside `s`. -/
def paramSupp (s : Set X) : Set (X → ℝ → ℝ) := {Φ | ∀ p, p ∉ s → ∀ u, Φ p u = 0}

/-- `paramSupp s` is closed under every `u`-shift. -/
lemma paramSupp_shift {s : Set X} {Φ : X → ℝ → ℝ} (hΦ : Φ ∈ paramSupp s) (t : ℝ) :
    (fun p u => Φ p (u + t)) ∈ paramSupp s := by
  show ∀ p, p ∉ s → ∀ u, Φ p (u + t) = 0
  exact fun p hp u => (show ∀ p, p ∉ s → ∀ u, Φ p u = 0 from hΦ) p hp (u + t)

/-- A shear tensor test with factors vanishing off `[-R, R]` vanishes for `a ∉ [-R, R]`. -/
lemma shear_paramSupp {t0 t1 : ℝ → ℝ} {R : ℝ}
    (h0 : ∀ x, x ∉ Icc (-R) R → t0 x = 0) (h1 : ∀ x, x ∉ Icc (-R) R → t1 x = 0) :
    (fun a u => t0 (a - u) * t1 (a + u)) ∈ paramSupp (Icc (-R) R) := by
  show ∀ a, a ∉ Icc (-R) R → ∀ u, t0 (a - u) * t1 (a + u) = 0
  intro a ha u
  by_cases A : a - u ∈ Icc (-R) R
  · have B : a + u ∉ Icc (-R) R := by
      intro hB; apply ha
      exact ⟨by linarith [A.1, hB.1], by linarith [A.2, hB.2]⟩
    simp only [h1 _ B, mul_zero]
  · simp only [h0 _ A, zero_mul]

end C4e15
end C4e15part

/-! ## C4e16: forward-difference vanishing for a kernel that is only integrable on boxes

Combines C4e13 (subclass theorem, shear tests), C4e15 (truncation `1_{|a| ≤ R} · E`, shift-closed class
`paramSupp`). The slab-integrability hypothesis is replaced by integrability on the boxes
`[-R, R] × [A, B]`, which local integrability gives. -/
section C4e16part
open MeasureTheory Set
namespace C4e16

lemma fwdDiff_iterate_zero (h : ℝ) :
    ∀ n : ℕ, (C4c2.fwdDiff h)^[n] (fun _ : ℝ => (0 : ℝ)) = fun _ => 0
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', fwdDiff_iterate_zero h n]
    funext x
    simp [C4c2.fwdDiff]

/-- **Local forward-difference vanishing.** For shear tensor tests vanishing for parameters `a ∉ [-R, R]`
(every shear test with factors supported in `[-R, R]` is one, `C4e15.shear_paramSupp`), a kernel `E`
integrable on the boxes `[-R, R] × [A, B]` whose `m`-th derivative pairing vanishes on that class also
pairs to zero with the `m`-th forward difference. -/
theorem integral_fwdDiff_eq_zero_shear_local {E : ℝ × ℝ → ℂ} {h R : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (hE : ∀ A B : ℝ, IntegrableOn E (Prod.fst ⁻¹' Icc (-R) R ∩ Prod.snd ⁻¹' Icc A B))
    (hEm : AEStronglyMeasurable E volume)
    (hzero : ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Icc (-R) R),
      ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) = 0)
    {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Icc (-R) R)) :
    ∫ q, E q * (((C4c2.fwdDiff h)^[m] (Φ q.1) q.2 : ℝ) : ℂ) = 0 := by
  have hs : MeasurableSet (Icc (-R) R) := measurableSet_Icc
  have key := C4e13.integral_fwdDiff_eq_zero_of_subclass (ν := (volume : Measure (ℝ × ℝ)))
    (E := (Prod.fst ⁻¹' Icc (-R) R).indicator E) hh m
    (S := C4e13.shearClass ∩ C4e15.paramSupp (Icc (-R) R))
    (fun Ψ hΨ => C4e13.shearClass_subset_testClass m hΨ.1)
    (fun Ψ hΨ t => ⟨C4e13.shearClass_shift hΨ.1 t, C4e15.paramSupp_shift hΨ.2 t⟩)
    (fun A B => C4e15.integrableOn_slab_indicator hs (hE A B))
    (C4e15.aestronglyMeasurable_indicator hs hEm)
    (fun Ψ hΨ => by
      rw [C4e15.integral_indicator_eq
        (show ∀ p, p ∉ Icc (-R) R → ∀ u, Ψ p u = 0 from hΨ.2) m]
      exact hzero Ψ hΨ)
    hΦ
  refine Eq.trans ?_ key
  congr 1
  funext q
  by_cases hq : q.1 ∈ Icc (-R) R
  · rw [indicator_of_mem (show q ∈ Prod.fst ⁻¹' Icc (-R) R from hq)]
  · have h0 : Φ q.1 = fun _ => 0 :=
      funext ((show ∀ p, p ∉ Icc (-R) R → ∀ u, Φ p u = 0 from hΦ.2) q.1 hq)
    rw [indicator_of_notMem (show q ∉ Prod.fst ⁻¹' Icc (-R) R from hq), h0, fwdDiff_iterate_zero]
    simp

end C4e16
end C4e16part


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



/-! ## Section C4e22: bridge to the curried form `(C4c2.fwdDiff h)^[m] (Φ q.1) q.2` used by C4e16 -/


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



/-! ## Section C4e23: shear tests are admissible for C4e20, and the C4e16 vanishing moves onto `D_{-h}^m E` -/

namespace C4e23
open C4e20

/-- The uncurried form of a shear tensor test is continuous. -/
lemma continuous_uncurry_shear {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ C4e13.shearClass) :
    Continuous (Function.uncurry Φ) := by
  obtain ⟨t0, h0, t1, h1, rfl⟩ := hΦ
  have c0 : Continuous t0 := h0.1.continuous
  have c1 : Continuous t1 := h1.1.continuous
  show Continuous (fun q : ℝ × ℝ => t0 (q.1 - q.2) * t1 (q.1 + q.2))
  exact (c0.comp (continuous_fst.sub continuous_snd)).mul (c1.comp (continuous_fst.add continuous_snd))

/-- The uncurried form of a shear tensor test has compact support. -/
lemma hasCompactSupport_uncurry_shear {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ C4e13.shearClass) :
    HasCompactSupport (Function.uncurry Φ) := by
  obtain ⟨t0, ⟨_, R0, hR0⟩, t1, ⟨_, R1, hR1⟩, rfl⟩ := hΦ
  refine HasCompactSupport.intro (K := Set.Icc (-(R0 + R1)) (R0 + R1) ×ˢ Set.Icc (-(R0 + R1)) (R0 + R1))
    (isCompact_Icc.prod isCompact_Icc) ?_
  intro q hq
  show t0 (q.1 - q.2) * t1 (q.1 + q.2) = 0
  by_contra hne
  have a0 : q.1 - q.2 ∈ Set.Icc (-R0) R0 := by
    by_contra hx
    exact hne (by rw [hR0 _ hx, zero_mul])
  have a1 : q.1 + q.2 ∈ Set.Icc (-R1) R1 := by
    by_contra hx
    exact hne (by rw [hR1 _ hx, mul_zero])
  apply hq
  rw [Set.mem_Icc] at a0 a1
  rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [a0.1, a0.2, a1.1, a1.2]

/-- For a locally integrable kernel, C4e16's derivative-pairing hypothesis on the truncated shear class
gives vanishing of the pairing of `D_{-h}^m E` with every test of that class. -/
theorem integral_iter_bshift_eq_zero_shear {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) {h R : ℝ}
    (hh : 0 ≤ h) (m : ℕ)
    (hzero : ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) = 0)
    {Φ : ℝ → ℝ → ℝ} (hΦ : Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R)) :
    ∫ q : ℝ × ℝ, (bshift h)^[m] E q * ((Φ q.1 q.2 : ℝ) : ℂ) = 0 := by
  rw [← C4e22.integral_iter_fwdDiff_eq hE h m (continuous_uncurry_shear hΦ.1)
    (hasCompactSupport_uncurry_shear hΦ.1)]
  refine C4e16.integral_fwdDiff_eq_zero_shear_local hh m (fun A B => ?_) hE.aestronglyMeasurable hzero hΦ
  have hK : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc A B) := isCompact_Icc.prod isCompact_Icc
  rw [← Set.prod_eq]
  exact hE.integrableOn_isCompact hK

end C4e23


section B3cpart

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

end B3cpart

/-! ## Section C4e24: vanishing on all truncated shear tests ⇒ the kernel vanishes a.e.
(inverse shear, tensor tests, B3c) -/

namespace C4e24
open MeasureTheory

/-- Composition with the inverse shear preserves local integrability. -/
lemma locallyIntegrable_comp_symm {G : ℝ × ℝ → ℂ} (hG : LocallyIntegrable G) :
    LocallyIntegrable (fun q => G (C4e14.shearE.symm q)) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have hL : IsCompact (Set.Icc (-r) r ×ˢ Set.Icc (-r) r) := isCompact_Icc.prod isCompact_Icc
  have hS : MeasurableSet (C4e14.shearE ⁻¹' K) := C4e14.shearE.measurable hK.measurableSet
  have hsub : C4e14.shearE ⁻¹' K ⊆ Set.Icc (-r) r ×ˢ Set.Icc (-r) r := by
    intro p hp
    have h := hr hp
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, C4e14.shearE_apply,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at h
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := h
    rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hon : IntegrableOn G (C4e14.shearE ⁻¹' K) := (hG.integrableOn_isCompact hL).mono_set hsub
  have hI : Integrable ((C4e14.shearE ⁻¹' K).indicator G) := (integrable_indicator_iff hS).2 hon
  have hcomp : (K.indicator (fun q => G (C4e14.shearE.symm q))) ∘ C4e14.shearE
      = (C4e14.shearE ⁻¹' K).indicator G := by
    funext p
    simp only [Function.comp_apply, Set.indicator, Set.mem_preimage, MeasurableEquiv.symm_apply_apply]
    rfl
  have h1 : Integrable (K.indicator (fun q => G (C4e14.shearE.symm q)))
      (Measure.map C4e14.shearE (volume : Measure (ℝ × ℝ))) :=
    (C4e14.shearE.measurableEmbedding.integrable_map_iff).2 (by rw [hcomp]; exact hI)
  rw [C4e14.map_shearE] at h1
  have hc0 : ENNReal.ofReal |(2 : ℝ)⁻¹| ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]; norm_num
  have h2 := (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).1 h1
  exact (integrable_indicator_iff hK.measurableSet).1 h2

/-- A smooth compactly supported real function lies in the factor class. -/
lemma mem_factorClass {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) :
    f ∈ C4e13.factorClass := by
  obtain ⟨r, hr⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  refine ⟨hf, r, fun x hx => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hx'
  apply hx
  have := hr hx'
  rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at this

/-- If `G` is locally integrable and pairs to zero with every truncated shear tensor test, `G = 0` a.e. -/
theorem ae_eq_zero_of_shear {G : ℝ × ℝ → ℂ} (hG : LocallyIntegrable G)
    (hzero : ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      ∫ q : ℝ × ℝ, G q * ((Φ q.1 q.2 : ℝ) : ℂ) = 0) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), G q = 0 := by
  have hinvLI := locallyIntegrable_comp_symm hG
  have ht : ∀ t0 ∈ C4e13.factorClass, ∀ t1 ∈ C4e13.factorClass,
      ∫ q : ℝ × ℝ, G (C4e14.shearE.symm q) * ((t0 q.1 * t1 q.2 : ℝ) : ℂ) = 0 := by
    intro t0 h0 t1 h1
    obtain ⟨s0, R0, hR0⟩ := h0
    obtain ⟨s1, R1, hR1⟩ := h1
    set R : ℝ := |R0| + |R1|
    have v0 : ∀ x, x ∉ Set.Icc (-R) R → t0 x = 0 := by
      intro x hx
      apply hR0
      intro hm
      apply hx
      rw [Set.mem_Icc] at hm ⊢
      constructor <;> linarith [hm.1, hm.2, le_abs_self R0, neg_abs_le R0, abs_nonneg R1]
    have v1 : ∀ x, x ∉ Set.Icc (-R) R → t1 x = 0 := by
      intro x hx
      apply hR1
      intro hm
      apply hx
      rw [Set.mem_Icc] at hm ⊢
      constructor <;> linarith [hm.1, hm.2, le_abs_self R1, neg_abs_le R1, abs_nonneg R0]
    have hΦ : C4e13.shear t0 t1 ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R) :=
      ⟨⟨t0, ⟨s0, R0, hR0⟩, t1, ⟨s1, R1, hR1⟩, rfl⟩, C4e15.shear_paramSupp v0 v1⟩
    have hz := hzero R _ hΦ
    have key := C4e14.integral_shear_tensor (fun q => G (C4e14.shearE.symm q)) t0 t1
    have e : (fun p : ℝ × ℝ => G (C4e14.shearE.symm (p.1 - p.2, p.1 + p.2))
        * ((t0 (p.1 - p.2) * t1 (p.1 + p.2) : ℝ) : ℂ))
        = fun p : ℝ × ℝ => G p * ((C4e13.shear t0 t1 p.1 p.2 : ℝ) : ℂ) := by
      funext p
      have hp : C4e14.shearE.symm (p.1 - p.2, p.1 + p.2) = p := C4e14.shearE.symm_apply_apply p
      rw [hp]
      rfl
    rw [e, hz] at key
    have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
    exact (smul_eq_zero.1 key.symm).resolve_left h2
  have hinv : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), G (C4e14.shearE.symm q) = 0 := by
    refine B3c.ae_eq_zero_of_integral_tensor_smul_eq_zero (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) _ hinvLI ?_
    intro f hf hfs g hg hgs
    rw [← ht f (mem_factorClass hf hfs) g (mem_factorClass hg hgs)]
    congr 1
    funext p
    rw [Complex.real_smul, mul_comm]
  have hq : Measure.QuasiMeasurePreserving C4e14.shearE (volume : Measure (ℝ × ℝ)) volume :=
    ⟨C4e14.shearE.measurable, by rw [C4e14.map_shearE]; exact Measure.smul_absolutelyContinuous⟩
  filter_upwards [hq.ae hinv] with p hp
  rwa [MeasurableEquiv.symm_apply_apply] at hp

end C4e24


/-! ## C4e25: slice form of the vanishing of iterated differences

From the shear-test vanishing of the `m`-th derivative pairing (for every box size `R`), the `m`-fold
backward difference of the kernel in the second variable vanishes almost everywhere, for each of the
countably many steps `1/(k+1)`. Written on slices `u ↦ E (p, u)` as an iterated one-variable forward
difference with step `-1/(k+1)`, on the product measure: the form taken by the polynomial step. -/
section C4e25part
open MeasureTheory Set
namespace C4e25

/-- One-variable forward difference with step `h`. -/
def fwdDiffC (h : ℝ) (e : ℝ → ℂ) (x : ℝ) : ℂ := e (x + h) - e x

/-- The iterated backward difference in the second variable is, on each slice, the iterated
one-variable forward difference with step `-h`. -/
theorem iter_bshift_apply (E : ℝ × ℝ → ℂ) (h p : ℝ) :
    ∀ m : ℕ, ∀ u : ℝ,
      (C4e20.bshift h)^[m] E (p, u) = (fwdDiffC (-h))^[m] (fun u => E (p, u)) u
  | 0, _ => rfl
  | m + 1, u => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    show (C4e20.bshift h)^[m] E ((p, u) + ((0 : ℝ), -h)) - (C4e20.bshift h)^[m] E (p, u) =
      (fwdDiffC (-h))^[m] (fun u => E (p, u)) (u + -h) -
        (fwdDiffC (-h))^[m] (fun u => E (p, u)) u
    have e1 : ((p, u) + ((0 : ℝ), -h) : ℝ × ℝ) = (p, u + -h) := by
      rw [Prod.mk_add_mk, add_zero]
    rw [e1, iter_bshift_apply E h p m (u + -h), iter_bshift_apply E h p m u]

/-- **Slice vanishing for the countable step family.** If a locally integrable kernel `E` pairs to
zero with `∂_u^m Φ` for every shear tensor test `Φ` supported in `[-R, R]` in the first variable, for
every `R`, then for each `k` the `m`-fold forward difference with step `-1/(k+1)` of the slice
`u ↦ E (p, u)` vanishes at almost every `(p, u)`. -/
theorem ae_iter_fwdDiffC_eq_zero {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (m : ℕ)
    (hzero : ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) = 0) (k : ℕ) :
    ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
      (fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (fun u => E (q.1, u)) q.2 = 0 := by
  have hh : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  have h0 := C4e24.ae_eq_zero_of_shear (C4e21.locallyIntegrable_iter hE (1 / ((k : ℝ) + 1)) m)
    (fun R Φ hΦ => C4e23.integral_iter_bshift_eq_zero_shear hE hh m (hzero R) hΦ)
  rw [Measure.volume_eq_prod] at h0
  filter_upwards [h0] with q hq
  rw [← iter_bshift_apply E _ q.1 m q.2]
  exact hq

/-- All steps at once (countable intersection). -/
theorem ae_forall_iter_fwdDiffC_eq_zero {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (m : ℕ)
    (hzero : ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) = 0) :
    ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), ∀ k : ℕ,
      (fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (fun u => E (q.1, u)) q.2 = 0 :=
  ae_all_iff.2 (ae_iter_fwdDiffC_eq_zero hE m hzero)

end C4e25
end C4e25part


/-! ## C4e26: almost every slice has identically vanishing iterated differences

With continuous slices `u ↦ E (p, u)`, the product-measure statement of C4e25 upgrades to: for almost
every `p`, the `m`-fold forward difference with step `-1/(k+1)` of the slice vanishes identically, for
every `k`. This is the hypothesis of the polynomial step. -/
section C4e26part
open MeasureTheory Set
namespace C4e26

lemma continuous_fwdDiffC (h : ℝ) {e : ℝ → ℂ} (he : Continuous e) :
    Continuous (C4e25.fwdDiffC h e) :=
  (he.comp (continuous_add_const h)).sub he

lemma continuous_iterate_fwdDiffC (h : ℝ) {e : ℝ → ℂ} (he : Continuous e) (m : ℕ) :
    Continuous ((C4e25.fwdDiffC h)^[m] e) := by
  induction m with
  | zero => simpa using he
  | succ k ih => rw [Function.iterate_succ_apply']; exact continuous_fwdDiffC h ih

/-- **Slice form.** A locally integrable kernel with continuous slices, whose `m`-th derivative
pairing vanishes on all shear tensor tests, has: for almost every `p` and every `k`, the `m`-fold
forward difference with step `-1/(k+1)` of the slice `u ↦ E (p, u)` is identically zero. -/
theorem ae_forall_iterate_fwdDiffC_slice_eq_zero {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E)
    (hc : ∀ p : ℝ, Continuous (fun u => E (p, u))) (m : ℕ)
    (hzero : ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) = 0) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ k : ℕ,
      (C4e25.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (fun u => E (p, u)) = 0 := by
  have h1 := Measure.ae_ae_of_ae_prod (C4e25.ae_forall_iter_fwdDiffC_eq_zero hE m hzero)
  filter_upwards [h1] with p hp
  intro k
  have h2 : (C4e25.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (fun u => E (p, u)) =ᵐ[(volume : Measure ℝ)]
      (0 : ℝ → ℂ) := by
    filter_upwards [hp] with u hu
    exact hu k
  exact (Continuous.ae_eq_iff_eq (volume : Measure ℝ)
    (continuous_iterate_fwdDiffC _ (hc p) m) continuous_zero).1 h2

end C4e26
end C4e26part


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

/-! ## C4e27: polynomial slices

Joins the a.e. slice form (C4e26) with the one-variable polynomial step (C4c7): for almost every `p`,
on every interval the slice `u ↦ E (p, u)` is a polynomial of degree `< m`. -/
section C4e27part
open MeasureTheory Set
namespace C4e27

lemma fwdDiffC_eq (h : ℝ) : C4e25.fwdDiffC h = C4c3b.fwdDiffC h := rfl

/-- **Polynomial slices.** A locally integrable kernel with continuous slices, whose `m`-th derivative
pairing vanishes on all shear tensor tests (every box size), has polynomial slices of degree `< m` on
every interval, for almost every value of the first variable. -/
theorem ae_slice_poly {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E)
    (hc : ∀ p : ℝ, Continuous (fun u => E (p, u))) (m : ℕ)
    (hzero : ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      ∫ q, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) = 0) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ A B : ℝ, ∃ a : Fin m → ℂ,
      ∀ x ∈ Set.Ioo A B, E (p, x) = ∑ i, a i * (x : ℂ) ^ (i : ℕ) := by
  filter_upwards [C4e26.ae_forall_iterate_fwdDiffC_slice_eq_zero hE hc m hzero] with p hp A B
  have hΔ : ∀ k : ℕ, (C4c3b.fwdDiffC (-(1 / ((k : ℝ) + 1))))^[m] (fun u => E (p, u)) = 0 := by
    intro k
    have h1 := hp k
    rw [fwdDiffC_eq] at h1
    exact h1
  exact C4c7.exists_poly_of_iterate_fwdDiff_eq_zero (hc p) m hΔ A B

end C4e27
end C4e27part


section PartReflection
open Complex ComplexConjugate Set intervalIntegral

namespace B3a

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The oriented boundary integral of the rectangle with corners `z`, `w`. -/
noncomputable def bdry (f : ℂ → E) (z w : ℂ) : E :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

lemma bdry_eq_zero_of_half {U : Set ℂ} {f : ℂ → E} (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) {z w : ℂ} (hR : Rectangle z w ⊆ U)
    (hs : (0 ≤ z.im ∧ 0 ≤ w.im) ∨ (z.im ≤ 0 ∧ w.im ≤ 0)) : bdry f z w = 0 := by
  unfold bdry
  apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w (hc.mono hR)
  intro p hp
  rw [mem_reProdIm] at hp
  have hpR : p ∈ Rectangle z w := by
    rw [Rectangle, mem_reProdIm]
    exact ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hne : p.im ≠ 0 := by
    have h1 := hp.2.1
    have h2 := hp.2.2
    rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have : 0 ≤ min z.im w.im := le_min ha hb
      exact ne_of_gt (lt_of_le_of_lt this h1)
    · have : max z.im w.im ≤ 0 := max_le ha hb
      exact ne_of_lt (lt_of_lt_of_le h2 this)
  exact (hd p (hR hpR) hne).differentiableWithinAt

lemma continuousOn_vertical {U : Set ℂ} {f : ℂ → E} (hc : ContinuousOn f U) {z w : ℂ}
    (hR : Rectangle z w ⊆ U) {a : ℝ} (ha : a ∈ uIcc z.re w.re) :
    ContinuousOn (fun y : ℝ => f (a + y * I)) (uIcc z.im w.im) := by
  refine hc.comp (by fun_prop : Continuous fun y : ℝ => (a : ℂ) + y * I).continuousOn ?_
  intro y hy
  apply hR
  rw [Rectangle, mem_reProdIm]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  exact ⟨ha, hy⟩

/-- **Painlevé across the real axis.** Continuous on open `U` + holomorphic off `ℝ` ⇒ holomorphic. -/
theorem differentiableOn_of_continuousOn_of_off_real {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E}
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp ⟨?_, hc⟩
  intro z w hR
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  change bdry f z w = 0
  by_cases h : (0 ≤ z.im ∧ 0 ≤ w.im) ∨ (z.im ≤ 0 ∧ w.im ≤ 0)
  · exact bdry_eq_zero_of_half hc hd hR h
  have h0 : (0 : ℝ) ∈ uIcc z.im w.im := by
    rw [mem_uIcc]
    push_neg at h
    rcases le_total 0 z.im with hz | hz
    · exact Or.inr ⟨(h.1 hz).le, hz⟩
    · exact Or.inl ⟨hz, (h.2 hz).le⟩
  have hR1 : Rectangle z ⟨w.re, 0⟩ ⊆ U := by
    intro p hp
    apply hR
    rw [Rectangle, mem_reProdIm] at hp ⊢
    exact ⟨hp.1, uIcc_subset_uIcc left_mem_uIcc h0 hp.2⟩
  have hR2 : Rectangle ⟨z.re, 0⟩ w ⊆ U := by
    intro p hp
    apply hR
    rw [Rectangle, mem_reProdIm] at hp ⊢
    exact ⟨hp.1, uIcc_subset_uIcc h0 right_mem_uIcc hp.2⟩
  have hb1 : bdry f z ⟨w.re, 0⟩ = 0 := by
    apply bdry_eq_zero_of_half hc hd hR1
    rcases le_total 0 z.im with hz | hz
    · exact Or.inl ⟨hz, le_refl _⟩
    · exact Or.inr ⟨hz, le_refl _⟩
  have hb2 : bdry f ⟨z.re, 0⟩ w = 0 := by
    apply bdry_eq_zero_of_half hc hd hR2
    rcases le_total 0 w.im with hw | hw
    · exact Or.inl ⟨le_refl _, hw⟩
    · exact Or.inr ⟨le_refl _, hw⟩
  have hcw := continuousOn_vertical hc hR (right_mem_uIcc (a := z.re) (b := w.re))
  have hcz := continuousOn_vertical hc hR (left_mem_uIcc (a := z.re) (b := w.re))
  have hvw := integral_add_adjacent_intervals
    ((hcw.mono (uIcc_subset_uIcc left_mem_uIcc h0)).intervalIntegrable (μ := MeasureTheory.volume))
    ((hcw.mono (uIcc_subset_uIcc h0 right_mem_uIcc)).intervalIntegrable (μ := MeasureTheory.volume))
  have hvz := integral_add_adjacent_intervals
    ((hcz.mono (uIcc_subset_uIcc left_mem_uIcc h0)).intervalIntegrable (μ := MeasureTheory.volume))
    ((hcz.mono (uIcc_subset_uIcc h0 right_mem_uIcc)).intervalIntegrable (μ := MeasureTheory.volume))
  have hsplit : bdry f z w = bdry f z ⟨w.re, 0⟩ + bdry f ⟨z.re, 0⟩ w := by
    unfold bdry
    dsimp only
    rw [← hvw, ← hvz, smul_add, smul_add]
    abel
  rw [hsplit, hb1, hb2, add_zero]

/-- **Schwarz reflection principle (real axis).** `U` open and symmetric under `conj`; `f`
continuous on `U ∩ {0 ≤ im}`, holomorphic on `U ∩ {0 < im}`, real on `U ∩ ℝ`. Then the
reflected extension is holomorphic on `U`. -/
theorem schwarz_reflection {U : Set ℂ} (hU : IsOpen U) (hsym : ∀ z ∈ U, conj z ∈ U) {f : ℂ → ℂ}
    (hc : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hd : ∀ z ∈ U, 0 < z.im → DifferentiableAt ℂ f z)
    (hreal : ∀ z ∈ U, z.im = 0 → conj (f z) = f z) :
    DifferentiableOn ℂ (fun z => if 0 ≤ z.im then f z else conj (f (conj z))) U := by
  have hfr : frontier {z : ℂ | 0 ≤ z.im} = {z | z.im = 0} := frontier_setOfPred_le_im 0
  apply differentiableOn_of_continuousOn_of_off_real hU
  · apply ContinuousOn.if
    · intro z hz
      rw [hfr] at hz
      have h1 : conj z = z := conj_eq_iff_im.mpr hz.2
      rw [h1, hreal z hz.1 hz.2]
    · have : closure {z : ℂ | 0 ≤ z.im} = {z | 0 ≤ z.im} :=
        (isClosed_le continuous_const continuous_im).closure_eq
      rw [this]
      exact hc
    · have : closure {z : ℂ | ¬ 0 ≤ z.im} ⊆ {z | z.im ≤ 0} := by
        refine closure_minimal ?_ (isClosed_le continuous_im continuous_const)
        intro z hz
        exact (not_le.mp hz).le
      have hc' : ContinuousOn (fun z => conj (f (conj z))) (U ∩ {z | z.im ≤ 0}) := by
        refine continuous_conj.comp_continuousOn (hc.comp continuous_conj.continuousOn ?_)
        intro z hz
        exact ⟨hsym z hz.1, by simpa using hz.2⟩
      exact hc'.mono (inter_subset_inter_right _ this)
  · intro z hz hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hev : (fun z : ℂ => if 0 ≤ z.im then f z else conj (f (conj z))) =ᶠ[nhds z]
          (conj ∘ f ∘ conj) := by
        filter_upwards [(continuous_im.isOpen_preimage _ isOpen_Iio).mem_nhds hneg] with p hp
        simp [not_le.mpr (show p.im < 0 from hp)]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      have h2 : DifferentiableAt ℂ f (conj z) := hd _ (hsym z hz) (by simpa using hneg)
      simpa using h2.conj_conj
    · have hev : (fun z : ℂ => if 0 ≤ z.im then f z else conj (f (conj z))) =ᶠ[nhds z] f := by
        filter_upwards [(continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hpos] with p hp
        simp [(show 0 < p.im from hp).le]
      exact (hd z hz hpos).congr_of_eventuallyEq hev


/-- **B3a+: zero extension across the real axis.** `U` open; `f` continuous on `U ∩ {0 ≤ im}`,
zero on `U ∩ ℝ`, holomorphic on `U ∩ {0 < im}`. Then `f` above / `0` below is holomorphic on `U`. -/
theorem differentiableOn_zero_extension {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E}
    (hc : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hd : ∀ z ∈ U, 0 < z.im → DifferentiableAt ℂ f z)
    (hzero : ∀ z ∈ U, z.im = 0 → f z = 0) :
    DifferentiableOn ℂ (fun z => if 0 ≤ z.im then f z else 0) U := by
  have hfr : frontier {z : ℂ | 0 ≤ z.im} = {z | z.im = 0} := frontier_setOfPred_le_im 0
  apply differentiableOn_of_continuousOn_of_off_real hU
  · apply ContinuousOn.if
    · intro z hz
      rw [hfr] at hz
      exact hzero z hz.1 hz.2
    · have : closure {z : ℂ | 0 ≤ z.im} = {z | 0 ≤ z.im} :=
        (isClosed_le continuous_const continuous_im).closure_eq
      rw [this]
      exact hc
    · exact continuousOn_const
  · intro z hz hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hev : (fun z : ℂ => if 0 ≤ z.im then f z else (0 : E)) =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [(continuous_im.isOpen_preimage _ isOpen_Iio).mem_nhds hneg] with p hp
        simp [not_le.mpr (show p.im < 0 from hp)]
      exact (differentiableAt_const (0 : E)).congr_of_eventuallyEq hev
    · have hev : (fun z : ℂ => if 0 ≤ z.im then f z else (0 : E)) =ᶠ[nhds z] f := by
        filter_upwards [(continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hpos] with p hp
        simp [(show 0 < p.im from hp).le]
      exact (hd z hz hpos).congr_of_eventuallyEq hev

end B3a
end PartReflection

section PartPolyEdge
namespace B4

open Complex Set Filter Topology Polynomial

/-- A product `s ×ℂ t` of convex sets of reals is convex. -/
lemma convex_reProdIm {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t) : Convex ℝ (s ×ℂ t) := by
  have h1 : Convex ℝ (Complex.reLm ⁻¹' s) := hs.linear_preimage Complex.reLm
  have h2 : Convex ℝ (Complex.imLm ⁻¹' t) := ht.linear_preimage Complex.imLm
  exact h1.inter h2

/-- **Polynomial edge forces zero.** Let `G` be a chain on `U = (a, b) × (0, c)` with
`(G (k+1))' = G k`, and let `F` be continuous on `(a, b) × [0, c)`, equal to `G (N+1)` on `U` and to a
polynomial `P` with `deg P ≤ N` on the real edge. Then `G 0 = 0` on `U`. -/
theorem zero_of_edge_poly {a b c : ℝ} {N : ℕ} {G : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {P : ℂ[X]}
    (hc : 0 < c) (hP : P.natDegree ≤ N)
    (hG : ∀ k, ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, HasDerivAt (G (k + 1)) (G k z) z)
    (hF : ContinuousOn F (Ioo a b ×ℂ Ico 0 c))
    (hFG : ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, F z = G (N + 1) z)
    (hFP : ∀ x ∈ Ioo a b, F x = P.eval (x : ℂ)) :
    ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, G 0 z = 0 := by
  have hUo : IsOpen (Ioo a b ×ℂ Ioo 0 c) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hVo : IsOpen (Ioo a b ×ℂ Ioo (-c) c) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hUV : ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, z ∈ Ioo a b ×ℂ Ioo (-c) c := by
    intro z hz
    rw [mem_reProdIm] at hz ⊢
    exact ⟨hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  -- the zero extension of `F - P` across the edge is holomorphic on `V`
  have hdiff : DifferentiableOn ℂ
      (fun z : ℂ => if 0 ≤ z.im then F z - P.eval z else 0) (Ioo a b ×ℂ Ioo (-c) c) := by
    apply B3a.differentiableOn_zero_extension hVo
    · apply (hF.sub P.continuous.continuousOn).mono
      intro z hz
      obtain ⟨hzV, hz0⟩ := hz
      rw [mem_reProdIm] at hzV ⊢
      exact ⟨hzV.1, ⟨hz0, hzV.2.2⟩⟩
    · intro z hz hpos
      have hzU : z ∈ Ioo a b ×ℂ Ioo 0 c := by
        rw [mem_reProdIm] at hz ⊢
        exact ⟨hz.1, ⟨hpos, hz.2.2⟩⟩
      have hev : F =ᶠ[𝓝 z] G (N + 1) := by
        filter_upwards [hUo.mem_nhds hzU] with w hw using hFG w hw
      exact ((hG N z hzU).differentiableAt.congr_of_eventuallyEq hev).sub
        (Polynomial.differentiableAt P)
    · intro z hz hz0
      rw [mem_reProdIm] at hz
      have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hz0])
      show F z - P.eval z = 0
      rw [← hz', hFP _ hz.1, sub_self]
  -- identity theorem: the extension vanishes on the lower half, hence on all of `V`
  intro z₁ hz₁
  have hab : a < b := by
    rw [mem_reProdIm] at hz₁
    exact hz₁.1.1.trans hz₁.1.2
  obtain ⟨z₀, hz₀re, hz₀im⟩ : ∃ z₀ : ℂ, z₀.re = (a + b) / 2 ∧ z₀.im = -(c / 2) :=
    ⟨⟨(a + b) / 2, -(c / 2)⟩, rfl, rfl⟩
  have hz₀V : z₀ ∈ Ioo a b ×ℂ Ioo (-c) c := by
    rw [mem_reProdIm, hz₀re, hz₀im]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hz₀ev : (fun z : ℂ => if 0 ≤ z.im then F z - P.eval z else 0) =ᶠ[𝓝 z₀] 0 := by
    have him : z₀.im < 0 := by rw [hz₀im]; linarith
    filter_upwards [(continuous_im.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show z₀ ∈ im ⁻¹' Iio 0 from him)] with p hp
    have hp' : p.im < 0 := hp
    simp [not_le.mpr hp']
  have hzero := (hdiff.analyticOnNhd hVo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_reProdIm (convex_Ioo a b) (convex_Ioo (-c) c)).isPreconnected hz₀V hz₀ev
  have htop : ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, G (N + 1) z = P.eval z := by
    intro z hz
    have h0 := hzero (hUV z hz)
    have him : 0 ≤ z.im := by
      rw [mem_reProdIm] at hz
      exact hz.2.1.le
    simp only [if_pos him, Pi.zero_apply] at h0
    rw [← hFG z hz]
    exact sub_eq_zero.mp h0
  -- go down the chain: `G k = P^(j)` when `j + k = N + 1`
  have hstep : ∀ j k, j + k = N + 1 → ∀ z ∈ Ioo a b ×ℂ Ioo 0 c,
      G k z = (derivative^[j] P).eval z := by
    intro j
    induction j with
    | zero =>
      intro k hk z hz
      have hk' : k = N + 1 := by omega
      subst hk'
      simpa using htop z hz
    | succ j ih =>
      intro k hk z hz
      have hev : G (k + 1) =ᶠ[𝓝 z] fun w => (derivative^[j] P).eval w := by
        filter_upwards [hUo.mem_nhds hz] with w hw using ih (k + 1) (by omega) w hw
      have h1 := (Polynomial.hasDerivAt (derivative^[j] P) z).congr_of_eventuallyEq hev
      have h2 := (hG k z hz).unique h1
      rw [h2, Function.iterate_succ_apply']
  rw [hstep (N + 1) 0 (by omega) z₁ hz₁, iterate_derivative_eq_zero (Nat.lt_succ_of_le hP),
    eval_zero]

end B4
end PartPolyEdge

section C4e28part
open Complex Set MeasureTheory Filter Topology Function

namespace C4e28

/-- **Polynomial slices force the strip function to vanish.** Under the hypotheses of `C4e27.ae_slice_poly`
(with `m = N + 1`), if for every `p` the slice `E (p, ·)` is the real-edge value on `(a, b)` of a function `F p`,
continuous on `(a, b) × [0, c)` and equal to `G p (N + 1)` on the open strip, where `G p` is a chain of
complex primitives (`(G p (k+1))' = G p k`), then for almost every `p` the bottom member `G p 0` vanishes on the
strip `(a, b) × (0, c)`. -/
theorem ae_strip_zero {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E)
    (hc : ∀ p : ℝ, Continuous (fun u => E (p, u))) (N : ℕ)
    (hzero : ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      ∫ q, E q * ((iteratedDeriv (N + 1) (Φ q.1) q.2 : ℝ) : ℂ) = 0)
    {a b c : ℝ} (hc0 : 0 < c) {G : ℝ → ℕ → ℂ → ℂ} {F : ℝ → ℂ → ℂ}
    (hG : ∀ p k, ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, HasDerivAt (G p (k + 1)) (G p k z) z)
    (hF : ∀ p, ContinuousOn (F p) (Ioo a b ×ℂ Ico 0 c))
    (hFG : ∀ p, ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, F p z = G p (N + 1) z)
    (hFE : ∀ p, ∀ x ∈ Ioo a b, F p (x : ℂ) = E (p, x)) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ z ∈ Ioo a b ×ℂ Ioo 0 c, G p 0 z = 0 := by
  filter_upwards [C4e27.ae_slice_poly hE hc (N + 1) hzero] with p hp
  obtain ⟨co, hco⟩ := hp a b
  refine B4.zero_of_edge_poly (a := a) (b := b) (c := c) (N := N) (G := G p) (F := F p)
    (P := ∑ i : Fin (N + 1), Polynomial.C (co i) * Polynomial.X ^ (i : ℕ)) hc0 ?_ (hG p) (hF p) (hFG p) ?_
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (co i) (i : ℕ)).trans (Nat.lt_succ_iff.mp i.2)
  · intro x hx
    rw [hFE p x hx, hco x hx, Polynomial.eval_finset_sum]
    simp

end C4e28
end C4e28part

#print axioms C4e27.ae_slice_poly
#print axioms B4.zero_of_edge_poly
#print axioms C4e28.ae_strip_zero
