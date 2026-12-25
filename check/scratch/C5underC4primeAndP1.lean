import Mathlib

/-! # C4pq: assembly of the pure-Mathlib C4 pieces with the statement text (pasted verbatim minus its import line)
and the R12 body of C4pm, in one file, so that later glue may use defs. -/

section C4sfPart

/-! # C4h: holomorphy of a parametric integral from a local integrable bound (camp 3, pure Mathlib)

If `z ↦ F z a` is complex differentiable on a disc `ball z₀ (2 r)` for almost every parameter `a`,
every `F z` is a.e. strongly measurable, and `‖F z a‖ ≤ bound a` on that disc with `bound` integrable,
then `z ↦ ∫ F z a ∂μ` is complex differentiable at `z₀`. No bound on the derivative is assumed:
Cauchy's estimate on discs of radius `r / 2` turns the bound on `F` into one on `∂F/∂z`, and the
derivative is a.e. strongly measurable as a pointwise limit of difference quotients.
This is the step used to show that a spatially smeared boundary-value continuation is holomorphic. -/

open MeasureTheory Metric Filter Topology

namespace C4h

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Cauchy estimate on a sub-disc: a bound on `‖f‖` over `ball z₀ (2 r)` bounds `‖f'‖` on `ball z₀ r`. -/
theorem norm_deriv_le_of_bound {f : ℂ → ℂ} {z₀ : ℂ} {r C : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball z₀ (2 * r))) (hC : ∀ z ∈ ball z₀ (2 * r), ‖f z‖ ≤ C)
    {x : ℂ} (hx : x ∈ ball z₀ r) : ‖deriv f x‖ ≤ C / (r / 2) := by
  have hρ : (0 : ℝ) < r / 2 := by positivity
  have hsub : closedBall x (r / 2) ⊆ ball z₀ (2 * r) := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball] at hx ⊢
    calc dist z z₀ ≤ dist z x + dist x z₀ := dist_triangle _ _ _
      _ < 2 * r := by linarith
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ (hf.diffContOnCl_ball hsub) ?_
  intro z hz
  exact hC z (hsub (sphere_subset_closedBall hz))

/-- The derivative of `z ↦ F z a` at `z₀` is a.e. strongly measurable in `a`. -/
theorem aestronglyMeasurable_deriv {F : ℂ → α → ℂ} {z₀ : ℂ}
    (hF_meas : ∀ z, AEStronglyMeasurable (F z) μ)
    (hdiff : ∀ᵐ a ∂μ, DifferentiableAt ℂ (F · a) z₀) :
    AEStronglyMeasurable (fun a => deriv (F · a) z₀) μ := by
  set h : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) with hh
  have hne : ∀ n, h n ≠ 0 := fun n => by
    simp only [hh, one_div, ne_eq, inv_eq_zero]
    exact_mod_cast Nat.succ_ne_zero n
  have hlim : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hne⟩
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun n a => (h n)⁻¹ • (F (z₀ + h n) a - F z₀ a)) (fun n => ?_) ?_
  · exact ((hF_meas _).sub (hF_meas _)).const_smul ((h n)⁻¹)
  · filter_upwards [hdiff] with a ha
    exact (hasDerivAt_iff_tendsto_slope_zero.1 ha.hasDerivAt).comp hlim

/-- **Main lemma.** Local integrable domination on a disc ⇒ the parametric integral is complex
differentiable at the centre. -/
theorem differentiableAt_integral {F : ℂ → α → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {bound : α → ℝ} (hF_meas : ∀ z, AEStronglyMeasurable (F z) μ)
    (hdiff : ∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) (ball z₀ (2 * r)))
    (hbound : ∀ᵐ a ∂μ, ∀ z ∈ ball z₀ (2 * r), ‖F z a‖ ≤ bound a)
    (hbint : Integrable bound μ) :
    DifferentiableAt ℂ (fun z => ∫ a, F z a ∂μ) z₀ := by
  have hr2 : r < 2 * r := by linarith
  have hz₀ : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hz₀' : z₀ ∈ ball z₀ (2 * r) := mem_ball_self (by linarith)
  have hF_int : Integrable (F z₀) μ :=
    hbint.mono' (hF_meas z₀) (hbound.mono fun a ha => ha z₀ hz₀')
  have hdiff0 : ∀ᵐ a ∂μ, DifferentiableAt ℂ (F · a) z₀ :=
    hdiff.mono fun a ha => ha.differentiableAt (isOpen_ball.mem_nhds hz₀')
  have hF'_meas := aestronglyMeasurable_deriv hF_meas hdiff0
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := fun x a => deriv (F · a) x) (x₀ := z₀) (s := ball z₀ r)
    (bound := fun a => bound a / (r / 2))
    (isOpen_ball.mem_nhds hz₀) (Eventually.of_forall fun z => hF_meas z) hF_int hF'_meas
    (by
      filter_upwards [hdiff, hbound] with a ha hb x hx
      exact norm_deriv_le_of_bound hr ha hb hx)
    (hbint.div_const _)
    (by
      filter_upwards [hdiff] with a ha x hx
      have hx' : x ∈ ball z₀ (2 * r) := ball_subset_ball hr2.le hx
      exact (ha.differentiableAt (isOpen_ball.mem_nhds hx')).hasDerivAt)
  exact key.2.differentiableAt

/-- Corollary on an open set: domination on a disc around every point ⇒ `DifferentiableOn`. -/
theorem differentiableOn_integral {F : ℂ → α → ℂ} {U : Set ℂ}
    (hF_meas : ∀ z, AEStronglyMeasurable (F z) μ)
    (hloc : ∀ z₀ ∈ U, ∃ r > 0, ∃ bound : α → ℝ, Integrable bound μ ∧
      (∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) (ball z₀ (2 * r))) ∧
      ∀ᵐ a ∂μ, ∀ z ∈ ball z₀ (2 * r), ‖F z a‖ ≤ bound a) :
    DifferentiableOn ℂ (fun z => ∫ a, F z a ∂μ) U := by
  intro z₀ hz₀
  obtain ⟨r, hr, bound, hbint, hdiff, hbound⟩ := hloc z₀ hz₀
  exact (differentiableAt_integral hr hF_meas hdiff hbound hbint).differentiableWithinAt

end C4h



/-! # C4hm: joint measurability of a parametric family that is continuous on an open set (camp 3, pure Mathlib)

Let `f : S → ℂ → ℂ`. If `w ↦ f p w` is continuous on a measurable set `U ⊆ ℂ` for every parameter `p`, and
`p ↦ f p w` is measurable for every `w ∈ U`, then the function `(p, w) ↦ f p w` cut off to `0` outside `U`
is strongly measurable on `S × ℂ` (a Carathéodory-type statement). It supplies the joint measurability
hypothesis of the boundary-value chain for a spatially smeared continuation, with `U` the upper half-plane. -/

open MeasureTheory Set

namespace C4hm

variable {S : Type*} [MeasurableSpace S]

/-- **Carathéodory on a subset.** Continuity in `w` on `U` and measurability in `p` give joint
measurability of the cut-off family. -/
theorem measurable_uncurry_cut {f : S → ℂ → ℂ} {U : Set ℂ} (hU : MeasurableSet U)
    (hc : ∀ p, ContinuousOn (f p) U) (hm : ∀ w ∈ U, Measurable fun p => f p w) :
    Measurable (Function.uncurry fun p w => U.indicator (f p) w) := by
  set s : Set (S × ℂ) := {x | x.2 ∈ U} with hs
  have hsm : MeasurableSet s := measurable_snd hU
  refine measurable_of_restrict_of_restrict_compl hsm ?_ ?_
  · -- on `s` the function is `(p, w) ↦ f p w`, written through `↥U × S`
    let u : U → S → ℂ := fun i p => f p i
    have hu : Measurable (Function.uncurry u) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun p => (hc p).domRestrict) (fun i => hm i.1 i.2)
    let φ : s → U × S := fun x => (⟨x.1.2, x.2⟩, x.1.1)
    have hφ : Measurable φ :=
      (measurable_subtype_coe.snd.subtype_mk).prodMk measurable_subtype_coe.fst
    have heq : s.domRestrict (Function.uncurry fun p w => U.indicator (f p) w)
        = Function.uncurry u ∘ φ := by
      funext x
      show U.indicator (f x.1.1) x.1.2 = f x.1.1 x.1.2
      exact Set.indicator_of_mem (s := U) (show x.1.2 ∈ U from x.2) _
    rw [heq]
    exact hu.comp hφ
  · -- off `s` it is `0`
    have heq : sᶜ.domRestrict (Function.uncurry fun p w => U.indicator (f p) w) = fun _ => 0 := by
      funext x
      have hx : x.1.2 ∉ U := x.2
      show U.indicator (f x.1.1) x.1.2 = 0
      exact Set.indicator_of_notMem hx _
    rw [heq]
    exact measurable_const

/-- Strongly measurable form (the shape `StronglyMeasurable (Function.uncurry f)` used downstream). -/
theorem stronglyMeasurable_uncurry_cut {f : S → ℂ → ℂ} {U : Set ℂ} (hU : MeasurableSet U)
    (hc : ∀ p, ContinuousOn (f p) U) (hm : ∀ w ∈ U, Measurable fun p => f p w) :
    StronglyMeasurable (Function.uncurry fun p w => U.indicator (f p) w) :=
  (measurable_uncurry_cut hU hc hm).stronglyMeasurable

/-- Upper half-plane version with holomorphy (as in the boundary-value chain). -/
theorem stronglyMeasurable_uncurry_uhp {f : S → ℂ → ℂ}
    (hF : ∀ p, DifferentiableOn ℂ (f p) {w : ℂ | 0 < w.im})
    (hm : ∀ w : ℂ, 0 < w.im → Measurable fun p => f p w) :
    StronglyMeasurable (Function.uncurry fun p w => {w : ℂ | 0 < w.im}.indicator (f p) w) :=
  stronglyMeasurable_uncurry_cut (measurableSet_lt measurable_const Complex.measurable_im)
    (fun p => (hF p).continuousOn) hm

/-- The cut-off agrees with `f p` on the upper half-plane, so holomorphy there is unchanged. -/
theorem differentiableOn_cut_uhp {f : S → ℂ → ℂ}
    (hF : ∀ p, DifferentiableOn ℂ (f p) {w : ℂ | 0 < w.im}) (p : S) :
    DifferentiableOn ℂ (fun w => {w : ℂ | 0 < w.im}.indicator (f p) w) {w : ℂ | 0 < w.im} :=
  (hF p).congr fun w hw => Set.indicator_of_mem hw (f p)

end C4hm


/-! # C4sf: the C4g2 hypotheses `hfm` and `hF` for the cut-off spatially smeared continuation (camp 3, pure Mathlib)

`smeared` is a verbatim copy of `C4zf.smeared` (same body, so the two are `rfl`-equal when the files are merged).
For `f a w := smeared μs F g0 g1 a w` cut off to `0` off the upper half-plane:
* `hF` (holomorphy in `w` on `Im w > 0`): from joint holomorphy of `F` on {Im z0 < 0, Im z1 > 0} plus a local
  integrable bound on the disc `ball w₀ (Im w₀ / 2)` (C4h with radius `Im w₀ / 4`);
* `hfm` (joint strong measurability on `ℝ × ℂ`): from strong measurability in `(a, s)` for each `w`
  (Fubini measurability, `StronglyMeasurable.integral_prod_right'`) plus continuity in `w` (C4hm, Carathéodory). -/

namespace C4sf

open MeasureTheory Metric Filter Set

variable {S : Type*} [MeasurableSpace S]

/-- Verbatim copy of `C4zf.smeared`. -/
noncomputable def smeared (μs : Measure S) (F : ℂ → ℂ → S → S → ℂ) (g0 g1 : S → ℂ) (a : ℝ) (w : ℂ) : ℂ :=
  ∫ s : S × S, F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2) ∂(μs.prod μs)

/-- Pairs (lower half-plane, upper half-plane). -/
def LU : Set (ℂ × ℂ) := {z | z.1.im < 0 ∧ 0 < z.2.im}

lemma mapsTo_LU (a : ℝ) :
    MapsTo (fun w : ℂ => ((a : ℂ) - w, (a : ℂ) + w)) {w : ℂ | 0 < w.im} LU := by
  intro w hw
  have hw' : 0 < w.im := hw
  show ((a : ℂ) - w).im < 0 ∧ 0 < ((a : ℂ) + w).im
  refine ⟨?_, ?_⟩
  · rw [Complex.sub_im, Complex.ofReal_im]
    linarith
  · rw [Complex.add_im, Complex.ofReal_im]
    linarith

lemma differentiableOn_shift {F : ℂ → ℂ → S → S → ℂ}
    (hFd : ∀ s0 s1, DifferentiableOn ℂ (fun z : ℂ × ℂ => F z.1 z.2 s0 s1) LU)
    (g0 g1 : S → ℂ) (a : ℝ) (s : S × S) :
    DifferentiableOn ℂ (fun w : ℂ => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2))
      {w : ℂ | 0 < w.im} := by
  have hsh : DifferentiableOn ℂ (fun w : ℂ => ((a : ℂ) - w, (a : ℂ) + w)) {w : ℂ | 0 < w.im} :=
    (differentiableOn_id.const_sub (a : ℂ)).prodMk ((differentiableOn_const (a : ℂ)).add differentiableOn_id)
  exact ((hFd s.1 s.2).comp hsh (mapsTo_LU a)).mul_const _

/-- The disc `ball w₀ (Im w₀ / 2)` lies in the upper half-plane. -/
lemma ball_subset_uhp {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    ball w₀ (2 * (w₀.im / 4)) ⊆ {w : ℂ | 0 < w.im} := by
  intro w hw
  rw [mem_ball, Complex.dist_eq] at hw
  have h1 : |(w - w₀).im| ≤ ‖w - w₀‖ := Complex.abs_im_le_norm _
  rw [Complex.sub_im] at h1
  have h2 := (abs_le.1 (h1.trans hw.le)).1
  show 0 < w.im
  linarith

/-- **`hF` for the smeared continuation.** -/
theorem differentiableOn_smeared (μs : Measure S) {F : ℂ → ℂ → S → S → ℂ} {g0 g1 : S → ℂ}
    (hFd : ∀ s0 s1, DifferentiableOn ℂ (fun z : ℂ × ℂ => F z.1 z.2 s0 s1) LU)
    (hFm : ∀ (a : ℝ) (w : ℂ), AEStronglyMeasurable
      (fun s : S × S => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2)) (μs.prod μs))
    (hloc : ∀ (a : ℝ) (w₀ : ℂ), 0 < w₀.im → ∃ bound : S × S → ℝ, Integrable bound (μs.prod μs) ∧
      ∀ s : S × S, ∀ w ∈ ball w₀ (w₀.im / 2),
        ‖F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2)‖ ≤ bound s)
    (a : ℝ) : DifferentiableOn ℂ (smeared μs F g0 g1 a) {w : ℂ | 0 < w.im} := by
  show DifferentiableOn ℂ (fun w : ℂ => ∫ s : S × S,
    F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2) ∂(μs.prod μs)) {w : ℂ | 0 < w.im}
  refine C4h.differentiableOn_integral (μ := μs.prod μs)
    (F := fun (w : ℂ) (s : S × S) => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2))
    (hFm a) ?_
  intro w₀ hw₀
  have hw₀' : 0 < w₀.im := hw₀
  obtain ⟨bound, hbint, hb⟩ := hloc a w₀ hw₀'
  refine ⟨w₀.im / 4, by linarith, bound, hbint, ?_, ?_⟩
  · exact Eventually.of_forall fun s =>
      (differentiableOn_shift hFd g0 g1 a s).mono (ball_subset_uhp hw₀')
  · refine Eventually.of_forall fun s w hw => hb s w ?_
    rw [mem_ball] at hw ⊢
    linarith

/-- Measurability in the centre `a` for fixed `w` (Fubini measurability). -/
theorem measurable_smeared (μs : Measure S) [SFinite μs] {F : ℂ → ℂ → S → S → ℂ} {g0 g1 : S → ℂ}
    (hjoint : ∀ w : ℂ, StronglyMeasurable
      (fun p : ℝ × (S × S) => F ((p.1 : ℂ) - w) ((p.1 : ℂ) + w) p.2.1 p.2.2 * (g0 p.2.1 * g1 p.2.2)))
    (w : ℂ) : Measurable fun a : ℝ => smeared μs F g0 g1 a w :=
  ((hjoint w).integral_prod_right' (ν := μs.prod μs)).measurable

/-- **`hfm` and `hF` of `C4g2.ae_strip_zero_of_tensor` for the cut-off smeared continuation.** -/
theorem hfm_hF_smeared (μs : Measure S) [SFinite μs] {F : ℂ → ℂ → S → S → ℂ} {g0 g1 : S → ℂ}
    (hFd : ∀ s0 s1, DifferentiableOn ℂ (fun z : ℂ × ℂ => F z.1 z.2 s0 s1) LU)
    (hFm : ∀ (a : ℝ) (w : ℂ), AEStronglyMeasurable
      (fun s : S × S => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2)) (μs.prod μs))
    (hloc : ∀ (a : ℝ) (w₀ : ℂ), 0 < w₀.im → ∃ bound : S × S → ℝ, Integrable bound (μs.prod μs) ∧
      ∀ s : S × S, ∀ w ∈ ball w₀ (w₀.im / 2),
        ‖F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2)‖ ≤ bound s)
    (hjoint : ∀ w : ℂ, StronglyMeasurable
      (fun p : ℝ × (S × S) => F ((p.1 : ℂ) - w) ((p.1 : ℂ) + w) p.2.1 p.2.2 * (g0 p.2.1 * g1 p.2.2))) :
    StronglyMeasurable (Function.uncurry fun (a : ℝ) (w : ℂ) =>
        {w : ℂ | 0 < w.im}.indicator (smeared μs F g0 g1 a) w) ∧
      ∀ a : ℝ, DifferentiableOn ℂ (fun w : ℂ => {w : ℂ | 0 < w.im}.indicator (smeared μs F g0 g1 a) w)
        {w : ℂ | 0 < w.im} := by
  have hD := differentiableOn_smeared μs hFd hFm hloc
  exact ⟨C4hm.stronglyMeasurable_uncurry_uhp (f := smeared μs F g0 g1) hD
      (fun w _ => measurable_smeared μs hjoint w),
    C4hm.differentiableOn_cut_uhp hD⟩

end C4sf

#print axioms C4hm.stronglyMeasurable_uncurry_uhp
#print axioms C4sf.measurable_smeared

end C4sfPart

section C4sgPart
/-! # C4e35: the derivative-pairing input of the strip argument from the vanishing of the boundary values (camp 3, pure Mathlib)

Combines the parametric-test integration by parts with dominated convergence (C4e6), local integrability of the
edge extension (C4e33) and the two-limits lemma (C4e34): if the height pairings of the family against every shear
test tend to `0`, then the edge extension pairs to zero with the `(N+1)`-st `u`-derivative of every shear test.
The C4e33 file (with C4e31, C4e32, C4e34) and the new sections of the C4e6 file (C4e3, C4e5, C4e6) are repeated
unchanged below. -/
/-! # C4e33: local integrability of the real edge extension (camp 3, pure Mathlib)

Discharges the local-integrability input of the strip argument (C4e31) for the actual edge function
`E (p, u) = edgeExt f (x₀ + c' i) N h p u`. Assumption: on every box `(-R, R) × (0, c₀)` the family is bounded by
`K_R (p) · (Im w)^(-α₀)` with one locally integrable weight `K_R` for all parameters, and `f` is jointly strongly
measurable. Measurability comes from the clamped edge value (C4c17), the bound from the edge estimate of the
primitive chain (C4a6), and the box-domination lemma (C4e32, with per-box measurability). The C4e31 and C4e32
files are repeated unchanged below (without their axiom printouts). -/
/-! # C4e31: the shear-route tail applied to the real edge extension (camp 3, pure Mathlib)

Joins the two halves of the strip argument. The C4e30 file (the C4d chain, C4e29, C4e30) is repeated unchanged,
followed by the shear-route parts of the C4e28 file (C4e4 to C4e28; parts already present are not repeated).
Section `C4e31`: (1) the edge extension of the primitive chain is continuous on every box `(-R, R) × [0, h)`;
(2) if the edge function `E (p, u) := edgeExt f z N h p u` is locally integrable and its pairing with
`(d/du)^(N+1)` of every shear-class test vanishes, then for almost every `p` the function `f p` vanishes on every
strip `(a, b) × (0, h)`, and hence on `ℝ × (0, h)`. -/
/-! # C4e30: the edge slice of the global iterated primitive is continuous on all of ℝ (camp 3, pure Mathlib)

The explicit iterated primitive `C4a.iterPrim` and its edge extension `C4ad.edgeExt` are definite formulas that do not
depend on a rectangle. If `f p` is holomorphic on `(-R, R) × (0, c₀)` with a bound `K_R · Im^(-α₀)` there, for every `R`,
then the real-edge slice `u ↦ edgeExt … p u` is continuous on all of `ℝ`: around each `u` the edge continuity of part 5
(`C4a5.iterPrim_edge_continuousOn`) on a box containing `u` and the base point applies, and continuity is local
(`C4e29.continuous_of_local_edge`). The C4d file and the C4e29 file are repeated unchanged below. -/
/-! # C4d (step (v)): a.e. p, f p = 0 on (A', B') × (0, h) (camp 3, pure Mathlib)

Contents: the C4c17 file (minus import/`#print`) unchanged, the B4 accepted file's PartReflection (B3a) and PartPolyEdge
(B4.convex_reProdIm, B4.zero_of_edge_poly) sections unchanged, then section C4d. -/
/-! # C4c part 17: C4c16 applied to C4am's concrete edge value (gap (c') concrete plug-in; camp 3, pure Mathlib)

Contents: the C4c16 file (minus import/`#print`) wrapped in `section C4c17_partA`, the C4am accepted file (minus
import/`#print`) wrapped in `section C4c17_partB` (the wrappers only scope the files' top-level `open`s), then
section C4c17:
* `C4c17.stronglyMeasurable_edgeVal`: joint measurability of the clamped real-line edge value (pointwise limit).
* `C4c17.ae_exists_poly_edge`: C4am hypotheses + `K` locally integrable + interval edge pairing = 0 for all tensor
  tests ⇒ for a.e. `p`, the edge value is a polynomial of degree `≤ N` on `(A', B')`. -/
section C4c17_partA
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

end C4c17_partA
section C4c17_partB
/-! # C4adm: the parametric edge limit with the measurability hypothesis discharged (camp 3, pure Mathlib)

Combines the C4a → C4b adapter `C4ad.tendsto_iterPrim_ibp` with the measurability lemmas of C4m: if the
integrand family is jointly strongly measurable and the weight is a.e.-strongly measurable, the measurability
hypothesis of the adapter holds. Earlier parts are repeated unchanged below so the file is self-contained. -/
/-! # C4 adapter: the explicit iterated primitive feeds the parametric edge limit (camp 3, pure Mathlib)

For a parameter family `f p` of integrands holomorphic on a rectangle above the real axis, with edge
bounds `‖f p w‖ ≤ K p (Im w)^(-α₀)`, the edge-extended `(N+1)`-st explicit iterated primitive satisfies all
hypotheses of the parametric integration-by-parts edge limit: it is an iterated primitive, continuous up
to the edge, and bounded by `K p` times a geometric constant. Hence, when `‖ψ‖ · K` is integrable, the
weighted pairings `∫ ψ p ∫ f p (x + iy) φ(x) dx` converge as `y → 0+` to `(-1)^(N+1)` times the weighted
edge pairing of the extension against `φ^(N+1)`. Measurability in the parameter is assumed explicitly.
The preceding parts are repeated unchanged below so the file is self-contained. -/
/-! # C4a part 6: an edge bound linear in the parameter constant (camp 3, pure Mathlib)

The edge-extended `(N+1)`-st explicit iterated primitive of part 5 is bounded on the closed-in-`x`
rectangle `[A', B'] ×ℂ [0, h)` by `K a * Γ`, where `Γ` depends only on the geometry and the exponent.
This is the dominating bound needed for dominated convergence under the parameter integral.
Parts 1-5 are repeated unchanged below so the file is self-contained. -/
/-! # C4a part 5: the explicit iterated primitive extends continuously to the edge (camp 3, pure Mathlib)

After `N` steps of the explicit iterated wedge primitive the edge exponent has dropped below 1 (part 4).
One more primitive is then continuous up to `Im = 0`: on the rectangle `(A N, B N) ×ℂ [0, h)` the function
equal to the `(N+1)`-st step above the edge and to `G(x + i h) - i ∫_0^h g(x + i t) dt` on the edge is
continuous. This uses the edge-continuity lemma of B3b+, which is repeated below together with parts 1-4,
so the file is self-contained. -/
/-! # C4a part 4: uniform bounds for the explicit iterated wedge primitive (camp 3, pure Mathlib)

For an integrand `f a` holomorphic on the open rectangle `(A, B) ×ℂ (0, c)` (lower height 0, where the
boundary values live), the explicit iterated wedge primitive `C4a.iterPrim f z k a` from a base point `z`
inside the rectangle is, on the whole rectangle, a genuine iterated primitive, and every step vanishes at
`z`. Feeding this into the N-fold iteration bound of part 3 gives, for each parameter `a` with edge bound
`‖f a w‖ ≤ K a * (Im w)^(-α₀)`, the bound `K a * Γ_k * (Im w)^(-(α₀ - k))` on shrinking rectangles, with
`Γ_k` depending only on the geometry. Parts 1-3 are repeated unchanged below so the file is self-contained. -/
/-! # C4a (part 2): the parametric wedge primitive on a closed rectangle (camp 3, pure Mathlib)

The integrand of the two-variable boundary-value glue is continuous only on a rectangle, not on all
of `ℂ`. We extend it by composing with the continuous "clamp" retraction of `ℂ` onto the closed
rectangle `R = [A, B] ×ℂ [c, d]`. The wedge path between two points of `R` stays in `R`, so the
wedge integral only sees values on `R`; hence the explicit iterated wedge primitive of the clamped
integrand is (i) jointly strongly measurable in the parameter and the point, (ii) continuous, and
(iii) on the open rectangle a genuine iterated primitive: each step has the previous one as complex
derivative. The first section repeats the measurability lemmas of part 1, the second the
rectangle Morera lemma, so the file is self-contained. -/
open Complex MeasureTheory Function

namespace C4a

variable {X : Type*} [MeasurableSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A parametric interval integral `a ↦ ∫ t in u..v, g a t` is strongly measurable in the
parameter when the integrand is jointly strongly measurable. -/
theorem stronglyMeasurable_intervalIntegral_param {g : X → ℝ → E}
    (hg : StronglyMeasurable (uncurry g)) (u v : ℝ) :
    StronglyMeasurable fun a => ∫ t in u..v, g a t := by
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact (hg.integral_prod_right (ν := volume.restrict (Set.uIoc u v))).const_smul _

/-- **Parametric wedge integral.** If `f : X → ℂ → E` is jointly strongly measurable, then for
fixed end points `z w` the wedge integral `wedgeIntegral z w (f a)` is strongly measurable in `a`. -/
theorem stronglyMeasurable_wedgeIntegral_param {f : X → ℂ → E}
    (hf : StronglyMeasurable (uncurry f)) (z w : ℂ) :
    StronglyMeasurable fun a => wedgeIntegral z w (f a) := by
  unfold wedgeIntegral
  have h1 : StronglyMeasurable (uncurry fun a (x : ℝ) => f a (x + z.im * I)) := by
    have hm : Measurable fun p : X × ℝ => (p.1, ((p.2 : ℂ) + z.im * I)) := by fun_prop
    exact hf.comp_measurable hm
  have h2 : StronglyMeasurable (uncurry fun a (y : ℝ) => f a (w.re + y * I)) := by
    have hm : Measurable fun p : X × ℝ => (p.1, ((w.re : ℂ) + (p.2 : ℂ) * I)) := by fun_prop
    exact hf.comp_measurable hm
  exact (stronglyMeasurable_intervalIntegral_param h1 _ _).add
    ((stronglyMeasurable_intervalIntegral_param h2 _ _).const_smul I)

/-- Measurable-function form (for `E` with its Borel structure), as used for `ℂ`-valued
integrands. -/
theorem measurable_wedgeIntegral_param {f : X → ℂ → ℂ}
    (hf : Measurable (uncurry f)) (z w : ℂ) :
    Measurable fun a => wedgeIntegral z w (f a) :=
  (stronglyMeasurable_wedgeIntegral_param hf.stronglyMeasurable z w).measurable

/-- For a globally continuous integrand the wedge integral is continuous in its end point. -/
theorem continuous_wedgeIntegral_right {g : ℂ → E} (hg : Continuous g) (z : ℂ) :
    Continuous fun w => wedgeIntegral z w g := by
  unfold wedgeIntegral
  have h1 : Continuous fun w : ℂ => ∫ x in z.re..w.re, g (x + z.im * I) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℂ) (x : ℝ) => g (x + z.im * I)) (by fun_prop) continuous_re
  have h2 : Continuous fun w : ℂ => ∫ y in z.im..w.im, g (w.re + y * I) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (w : ℂ) (y : ℝ) => g (w.re + y * I)) (by fun_prop) continuous_im
  exact h1.add (h2.const_smul I)

/-- **Joint measurability** (Carathéodory): if `f a` is continuous for every `a` and `f` is jointly
strongly measurable, then `(a, w) ↦ wedgeIntegral z w (f a)` is jointly strongly measurable. -/
theorem stronglyMeasurable_wedgeIntegral_joint {f : X → ℂ → E}
    (hf : StronglyMeasurable (uncurry f)) (hc : ∀ a, Continuous (f a)) (z : ℂ) :
    StronglyMeasurable (uncurry fun a w => wedgeIntegral z w (f a)) := by
  have h : StronglyMeasurable (uncurry fun (w : ℂ) (a : X) => wedgeIntegral z w (f a)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun a => continuous_wedgeIntegral_right (hc a) z)
      (fun w => stronglyMeasurable_wedgeIntegral_param hf z w)
  exact h.comp_measurable measurable_swap

/-- The explicit iterated wedge primitive with base point `z`: `P 0 = f`,
`P (k+1) a w = wedgeIntegral z w (P k a)`. Unlike a chosen primitive it is a definite formula. -/
noncomputable def iterPrim (f : X → ℂ → E) (z : ℂ) : ℕ → X → ℂ → E
  | 0 => f
  | k + 1 => fun a w => wedgeIntegral z w (iterPrim f z k a)

/-- Every explicit iterated primitive is jointly strongly measurable in `(a, w)` and continuous
in `w`, provided `f` is jointly strongly measurable and continuous in the point. -/
theorem iterPrim_measurable_continuous {f : X → ℂ → E}
    (hf : StronglyMeasurable (uncurry f)) (hc : ∀ a, Continuous (f a)) (z : ℂ) :
    ∀ k, StronglyMeasurable (uncurry (iterPrim f z k)) ∧ ∀ a, Continuous (iterPrim f z k a) := by
  intro k
  induction k with
  | zero => exact ⟨hf, hc⟩
  | succ k ih =>
    exact ⟨stronglyMeasurable_wedgeIntegral_joint ih.1 ih.2 z,
      fun a => continuous_wedgeIntegral_right (ih.2 a) z⟩

end C4a

section B3bpart
open Complex Set Metric Filter Topology

namespace B3b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {s t : Set ℝ} {f : ℂ → E}

lemma mem_aux {x y : ℝ} : (x : ℂ) + y * I ∈ s ×ℂ t ↔ x ∈ s ∧ y ∈ t := by
  simp [mem_reProdIm]

/-- Additivity of the wedge integral inside `s ×ℂ t` (any base point `p` of the set). -/
lemma wedgeIntegral_sub_wedgeIntegral (hs : s.OrdConnected) (ht : t.OrdConnected)
    (f_cont : ContinuousOn f (s ×ℂ t)) (hf : IsConservativeOn f (s ×ℂ t))
    {p z w : ℂ} (hp : p ∈ s ×ℂ t) (hz : z ∈ s ×ℂ t) (hw : w ∈ s ×ℂ t) :
    wedgeIntegral p w f - wedgeIntegral p z f = wedgeIntegral z w f := by
  rw [mem_reProdIm] at hp hz hw
  set I₁ :=     ∫ x in p.re..w.re, f (x + p.im * I)
  set I₂ := I • ∫ y in p.im..w.im, f (w.re + y * I)
  set I₃ :=     ∫ x in p.re..z.re, f (x + p.im * I)
  set I₄ := I • ∫ y in p.im..z.im, f (z.re + y * I)
  set I₅ :=     ∫ x in z.re..w.re, f (x + z.im * I)
  set I₆ := I • ∫ y in z.im..w.im, f (w.re + y * I)
  set I₇ :=     ∫ x in z.re..w.re, f (x + p.im * I)
  set I₈ := I • ∫ y in p.im..z.im, f (w.re + y * I)
  have integrableHoriz (a₁ a₂ b : ℝ) (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) (hb : b ∈ t) :
      IntervalIntegrable (fun x : ℝ ↦ f (x + b * I)) MeasureTheory.volume a₁ a₂ := by
    apply ContinuousOn.intervalIntegrable
    refine f_cont.comp (by fun_prop) ?_
    intro x hx
    exact mem_aux.2 ⟨hs.uIcc_subset ha₁ ha₂ hx, hb⟩
  have integrableVert (a b₁ b₂ : ℝ) (ha : a ∈ s) (hb₁ : b₁ ∈ t) (hb₂ : b₂ ∈ t) :
      IntervalIntegrable (fun y : ℝ ↦ f (a + y * I)) MeasureTheory.volume b₁ b₂ := by
    apply ContinuousOn.intervalIntegrable
    refine f_cont.comp (by fun_prop) ?_
    intro y hy
    exact mem_aux.2 ⟨ha, ht.uIcc_subset hb₁ hb₂ hy⟩
  have hI₁ : I₁ = I₃ + I₇ := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (integrableHoriz _ _ _ hp.1 hz.1 hp.2) (integrableHoriz _ _ _ hz.1 hw.1 hp.2)]
  have hI₂ : I₂ = I₈ + I₆ := by
    rw [← smul_add, intervalIntegral.integral_add_adjacent_intervals
      (integrableVert _ _ _ hw.1 hp.2 hz.2) (integrableVert _ _ _ hw.1 hz.2 hw.2)]
  have hI₀ : I₇ - I₅ + I₈ - I₄ = 0 := by
    have hU : Rectangle (z.re + p.im * I) (w.re + z.im * I) ⊆ s ×ℂ t := by
      intro q hq
      simp only [Rectangle, mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add] at hq
      rw [mem_reProdIm]
      exact ⟨hs.uIcc_subset hz.1 hw.1 hq.1, ht.uIcc_subset hp.2 hz.2 hq.2⟩
    simpa [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq] using
      hf (z.re + p.im * I) (w.re + z.im * I) hU
  grind [wedgeIntegral]

/-- **Morera on rectangles**: on an open `s ×ℂ t` (`s`, `t` order-connected, e.g. an open rectangle
`Ioo a b ×ℂ Ioo c d`), the wedge integral from any base point is a primitive. -/
theorem hasDerivAt_wedgeIntegral (hs : s.OrdConnected) (ht : t.OrdConnected)
    (hU : IsOpen (s ×ℂ t)) (f_cont : ContinuousOn f (s ×ℂ t)) (hf : IsConservativeOn f (s ×ℂ t))
    {p z : ℂ} (hp : p ∈ s ×ℂ t) (hz : z ∈ s ×ℂ t) [CompleteSpace E] :
    HasDerivAt (fun w ↦ wedgeIntegral p w f) (f z) z := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU z hz
  have hloc : HasDerivAt (fun w ↦ wedgeIntegral z w f) (f z) z :=
    (hf.mono hball).hasDerivAt_wedgeIntegral (f_cont.mono hball) (mem_ball_self hρ)
  refine (hloc.const_add (wedgeIntegral p z f)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hz] with w hw
  rw [← wedgeIntegral_sub_wedgeIntegral hs ht f_cont hf hp hz hw]
  abel

end B3b
end B3bpart

section C4a2
open Complex Set MeasureTheory Function

namespace C4a2

variable {X : Type*} [MeasurableSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B c d : ℝ}

/-- The continuous retraction of `ℂ` onto the closed rectangle `[A, B] ×ℂ [c, d]`
(clamp the real part to `[A, B]` and the imaginary part to `[c, d]`). -/
noncomputable def clamp (A B c d : ℝ) (w : ℂ) : ℂ :=
  ((max A (min B w.re) : ℝ) : ℂ) + ((max c (min d w.im) : ℝ) : ℂ) * I

@[simp] lemma clamp_re (w : ℂ) : (clamp A B c d w).re = max A (min B w.re) := by simp [clamp]

@[simp] lemma clamp_im (w : ℂ) : (clamp A B c d w).im = max c (min d w.im) := by simp [clamp]

theorem continuous_clamp (A B c d : ℝ) : Continuous (clamp A B c d) := by
  have h1 : Continuous fun w : ℂ => max A (min B w.re) :=
    continuous_const.max (continuous_const.min continuous_re)
  have h2 : Continuous fun w : ℂ => max c (min d w.im) :=
    continuous_const.max (continuous_const.min continuous_im)
  exact (continuous_ofReal.comp h1).add ((continuous_ofReal.comp h2).mul continuous_const)

theorem clamp_mem (hAB : A ≤ B) (hcd : c ≤ d) (w : ℂ) :
    clamp A B c d w ∈ Icc A B ×ℂ Icc c d := by
  rw [mem_reProdIm, clamp_re, clamp_im]
  exact ⟨⟨le_max_left _ _, max_le hAB (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩⟩

theorem clamp_eq {w : ℂ} (hw : w ∈ Icc A B ×ℂ Icc c d) : clamp A B c d w = w := by
  rw [mem_reProdIm] at hw
  apply Complex.ext
  · rw [clamp_re, min_eq_right hw.1.2, max_eq_right hw.1.1]
  · rw [clamp_im, min_eq_right hw.2.2, max_eq_right hw.2.1]

omit [NormedSpace ℂ E] in
/-- A function continuous on the closed rectangle becomes globally continuous after clamping. -/
theorem continuous_comp_clamp {g : ℂ → E} (hAB : A ≤ B) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc A B ×ℂ Icc c d)) : Continuous (g ∘ clamp A B c d) :=
  hg.comp_continuous (continuous_clamp A B c d) (clamp_mem hAB hcd)

lemma mem_aux' {s t : Set ℝ} {x y : ℝ} : (x : ℂ) + y * I ∈ s ×ℂ t ↔ x ∈ s ∧ y ∈ t := by
  simp [mem_reProdIm]

/-- The wedge integral between two points of the closed rectangle only depends on the values of
the integrand on the rectangle. -/
theorem wedgeIntegral_congr_rect {g h : ℂ → E} (hgh : EqOn g h (Icc A B ×ℂ Icc c d)) {z w : ℂ}
    (hz : z ∈ Icc A B ×ℂ Icc c d) (hw : w ∈ Icc A B ×ℂ Icc c d) :
    wedgeIntegral z w g = wedgeIntegral z w h := by
  rw [mem_reProdIm] at hz hw
  unfold wedgeIntegral
  congr 1
  · refine intervalIntegral.integral_congr fun x hx => hgh ?_
    exact mem_aux'.2 ⟨ordConnected_Icc.uIcc_subset hz.1 hw.1 hx, hz.2⟩
  · congr 1
    refine intervalIntegral.integral_congr fun y hy => hgh ?_
    exact mem_aux'.2 ⟨hw.1, ordConnected_Icc.uIcc_subset hz.2 hw.2 hy⟩

theorem wedgeIntegral_eq_clamp {g : ℂ → E} {z w : ℂ}
    (hz : z ∈ Icc A B ×ℂ Icc c d) (hw : w ∈ Icc A B ×ℂ Icc c d) :
    wedgeIntegral z w g = wedgeIntegral z w (g ∘ clamp A B c d) :=
  wedgeIntegral_congr_rect (fun q hq => by simp only [comp_apply, clamp_eq hq]) hz hw

/-- **Continuity on the closed rectangle**: for an integrand continuous on `R` and a base point
in `R`, the wedge integral is continuous in its end point on `R`. -/
theorem continuousOn_wedgeIntegral_right {g : ℂ → E} (hAB : A ≤ B) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc A B ×ℂ Icc c d)) {z : ℂ} (hz : z ∈ Icc A B ×ℂ Icc c d) :
    ContinuousOn (fun w => wedgeIntegral z w g) (Icc A B ×ℂ Icc c d) :=
  (C4a.continuous_wedgeIntegral_right (continuous_comp_clamp hAB hcd hg) z).continuousOn.congr
    fun _ hw => wedgeIntegral_eq_clamp hz hw

omit [MeasurableSpace X] in
/-- The clamped integrand agrees with the original one on the closed rectangle. -/
theorem iterPrim_clamp_zero_eqOn (f : X → ℂ → E) (z : ℂ) (a : X) :
    EqOn (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z 0 a) (f a) (Icc A B ×ℂ Icc c d) :=
  fun w hw => by simp only [C4a.iterPrim, clamp_eq hw]

omit [MeasurableSpace X] in
/-- The clamped iterated primitive obeys the wedge recursion (by definition). Together with
`wedgeIntegral_congr_rect`, for `z, w ∈ R` each step only depends on the previous one on `R`. -/
theorem iterPrim_clamp_succ (f : X → ℂ → E) {z w : ℂ} (k : ℕ) (a : X) :
    C4a.iterPrim (fun a w => f a (clamp A B c d w)) z (k + 1) a w =
      wedgeIntegral z w (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k a) := rfl

/-- **Measurability and continuity, rectangle version.** If `f` is jointly strongly measurable and
each `f a` is continuous on the closed rectangle `R`, every iterated wedge primitive of the clamped
integrand is jointly strongly measurable in `(a, w)` and continuous in `w` on all of `ℂ`. -/
theorem iterPrim_clamp_measurable_continuous {f : X → ℂ → E} (hAB : A ≤ B) (hcd : c ≤ d)
    (hf : StronglyMeasurable (uncurry f)) (hc : ∀ a, ContinuousOn (f a) (Icc A B ×ℂ Icc c d))
    (z : ℂ) (k : ℕ) :
    StronglyMeasurable (uncurry (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k)) ∧
      ∀ a, Continuous (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k a) := by
  have hm : Measurable fun p : X × ℂ => (p.1, clamp A B c d p.2) :=
    measurable_fst.prodMk ((continuous_clamp A B c d).measurable.comp measurable_snd)
  have hf' : StronglyMeasurable (uncurry fun a w => f a (clamp A B c d w)) :=
    hf.comp_measurable hm
  exact C4a.iterPrim_measurable_continuous hf'
    (fun a => continuous_comp_clamp hAB hcd (hc a)) z k

omit [MeasurableSpace X] in
/-- **Iterated primitive on the open rectangle.** If `f a` is holomorphic on the open rectangle
`U = (A, B) ×ℂ (c, d)` and the base point lies in `U`, then on `U` every step of the clamped
iterated wedge primitive is holomorphic and is the complex derivative of the next step. -/
theorem iterPrim_clamp_hasDerivAt [CompleteSpace E] {f : X → ℂ → E} {z : ℂ} {a : X}
    (hf : DifferentiableOn ℂ (f a) (Ioo A B ×ℂ Ioo c d)) (hz : z ∈ Ioo A B ×ℂ Ioo c d) (k : ℕ) :
    DifferentiableOn ℂ (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k a)
        (Ioo A B ×ℂ Ioo c d) ∧
      ∀ w ∈ Ioo A B ×ℂ Ioo c d,
        HasDerivAt (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z (k + 1) a)
          (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k a w) w := by
  have hU : IsOpen (Ioo A B ×ℂ Ioo c d) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hsub : Ioo A B ×ℂ Ioo c d ⊆ Icc A B ×ℂ Icc c d := by
    intro q hq
    rw [mem_reProdIm] at hq ⊢
    exact ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
  have hderiv : ∀ g : ℂ → E, DifferentiableOn ℂ g (Ioo A B ×ℂ Ioo c d) →
      ∀ w ∈ Ioo A B ×ℂ Ioo c d, HasDerivAt (fun w => wedgeIntegral z w g) (g w) w :=
    fun g hg w hw => B3b.hasDerivAt_wedgeIntegral ordConnected_Ioo ordConnected_Ioo hU
      hg.continuousOn hg.isConservativeOn hz hw
  have h0 : DifferentiableOn ℂ (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z 0 a)
      (Ioo A B ×ℂ Ioo c d) :=
    hf.congr fun w hw => iterPrim_clamp_zero_eqOn f z a (hsub hw)
  induction k with
  | zero => exact ⟨h0, hderiv _ h0⟩
  | succ k ih =>
    have hd : DifferentiableOn ℂ (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z (k + 1) a)
        (Ioo A B ×ℂ Ioo c d) :=
      fun w hw => (ih.2 w hw).differentiableAt.differentiableWithinAt
    exact ⟨hd, hderiv _ hd⟩

end C4a2
end C4a2


section C4a3part
/-! # C4a part 3: step bound with a constant linear in the edge constant (camp 3, pure Mathlib)

For a primitive `G` of `g` on `Ioo A B ×ℂ Ioo 0 c` with `‖g z‖ ≤ K * (Im z)^(-α)` (α > 1) and `G` vanishing at
one base point `x₀ + c' i` on the top line, we get `‖G (x + y i)‖ ≤ K * Γ * y^(-(α-1))` on `Icc A' B' × (0, c']`,
where `Γ` depends only on the geometry `(A', B', c', α)` and NOT on `g`. Applied for each parameter `a` with an
edge constant `K a`, the bound for the primitive is `K a * Γ` with one common `Γ`: the uniformity in the
parameter is inherited from the hypothesis. The basic lemmas (vertical FTC, rpow integral bound) are copied from
the B3b+ file unchanged. The strip form `step_bound_strip` and the N-fold iteration `iterate_bound` (one
common base point, shrinking rectangles, exponent dropping by one per step) keep the constant linear in `K`. -/
open Complex Set MeasureTheory intervalIntegral

namespace C4a3

lemma mem_rect {A B c x t : ℝ} (hx : x ∈ Ioo A B) (ht : t ∈ Ioo 0 c) :
    (x : ℂ) + t * I ∈ Ioo A B ×ℂ Ioo 0 c := by
  rw [mem_reProdIm]; simpa using And.intro hx ht

/-- Vertical FTC: `G(x+iy) = G(x+ic') - i ∫_y^{c'} g(x+it) dt` for a primitive `G` of `g`. -/
theorem vertical_ftc {A B c x y c' : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hx : x ∈ Ioo A B) (hy : y ∈ Ioo 0 c) (hc' : c' ∈ Ioo 0 c) :
    G (x + y * I) = G (x + c' * I) - I * ∫ t in y..c', g (x + t * I) := by
  have hsub : uIcc y c' ⊆ Ioo 0 c := ordConnected_Ioo.uIcc_subset hy hc'
  have hderiv : ∀ t ∈ uIcc y c',
      HasDerivAt (fun s : ℝ => G (x + s * I)) (g (x + t * I) * I) t := by
    intro t ht
    have h1 : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (x : ℂ)
    have h2 := (hG _ (mem_rect hx (hsub ht))).comp (t : ℂ) h1
    exact h2.comp_ofReal
  have hint : IntervalIntegrable (fun t : ℝ => g (x + t * I) * I) volume y c' := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ continuousOn_const
    exact hgc.comp (by fun_prop) (fun t ht => mem_rect hx (hsub ht))
  have key := integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_mul_const] at key
  linear_combination key

/-- The vertical integral is bounded by `K ∫_y^{c'} t^(-α)`. -/
theorem norm_vertical_integral_le {x y c' α K : ℝ} {g : ℂ → ℂ} (hy0 : 0 < y) (hyc : y ≤ c')
    (hb : ∀ t ∈ Icc y c', ‖g (x + t * I)‖ ≤ K * t ^ (-α)) :
    ‖∫ t in y..c', g (x + t * I)‖ ≤ K * ∫ t in y..c', t ^ (-α) := by
  rw [← intervalIntegral.integral_const_mul]
  refine norm_integral_le_of_norm_le hyc (Filter.Eventually.of_forall fun t ht => ?_) ?_
  · exact hb t ⟨le_of_lt ht.1, ht.2⟩
  · apply IntervalIntegrable.const_mul
    apply intervalIntegral.intervalIntegrable_rpow
    right
    intro h0
    rw [uIcc_of_le hyc] at h0
    exact absurd h0.1 (not_le.mpr hy0)

/-- α > 1: `∫_y^{c'} t^(-α) ≤ y^(1-α)/(α-1)` (the exponent drops by one). -/
theorem integral_rpow_le_of_one_lt {y c' α : ℝ} (hy0 : 0 < y) (hyc : y ≤ c') (hα : 1 < α) :
    ∫ t in y..c', t ^ (-α) ≤ y ^ (1 - α) / (α - 1) := by
  have h0 : (0 : ℝ) ∉ uIcc y c' := by
    rw [uIcc_of_le hyc]; intro h; exact absurd h.1 (not_le.mpr hy0)
  rw [integral_rpow (Or.inr ⟨ne_of_lt (by linarith), h0⟩)]
  have hc0 : 0 < c' := lt_of_lt_of_le hy0 hyc
  have e1 : -α + 1 = -(α - 1) := by ring
  have e2 : 1 - α = -(α - 1) := by ring
  rw [e1, e2]
  have hpos : 0 ≤ c' ^ (-(α - 1)) := Real.rpow_nonneg hc0.le _
  have hd : 0 < α - 1 := by linarith
  rw [div_neg, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

/-- Horizontal FTC bound on the top line: if `G (x₀ + c' i) = 0` then
`‖G (x + c' i)‖ ≤ K * c'^(-α) * |x - x₀|`. -/
theorem norm_top_le {A B c x₀ x c' α K : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hx₀ : x₀ ∈ Ioo A B) (hx : x ∈ Ioo A B) (hc' : c' ∈ Ioo 0 c)
    (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ‖G (x + c' * I)‖ ≤ K * c' ^ (-α) * |x - x₀| := by
  have hsub : uIcc x₀ x ⊆ Ioo A B := ordConnected_Ioo.uIcc_subset hx₀ hx
  have hderiv : ∀ s ∈ uIcc x₀ x,
      HasDerivAt (fun r : ℝ => G (r + c' * I)) (g (s + c' * I)) s := by
    intro s hs
    have h1 : HasDerivAt (fun w : ℂ => w + c' * I) 1 (s : ℂ) := by
      simpa using (hasDerivAt_id (s : ℂ)).add_const ((c' : ℂ) * I)
    have h2 := (hG _ (mem_rect (hsub hs) hc')).comp (s : ℂ) h1
    simpa using h2.comp_ofReal
  have hint : IntervalIntegrable (fun s : ℝ => g (s + c' * I)) volume x₀ x := by
    apply ContinuousOn.intervalIntegrable
    exact hgc.comp (by fun_prop) (fun s hs => mem_rect (hsub hs) hc')
  have key := integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hG0, sub_zero] at key
  rw [← key]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  have hs' : s ∈ uIcc x₀ x := uIoc_subset_uIcc hs
  simpa using hb _ (mem_rect (hsub hs') hc')

/-- **Step bound with explicit constant** (α > 1): given a bound `M` on the top line `Im = c'`, the primitive
satisfies `‖G (x + y i)‖ ≤ (M * c'^(α-1) + K/(α-1)) * y^(-(α-1))` on `Icc A' B' × (0, c']`. -/
theorem step_bound_explicit {A B c A' B' c' α K M : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hα : 1 < α) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α))
    (htop : ∀ x ∈ Icc A' B', ‖G (x + c' * I)‖ ≤ M) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Ioc 0 c',
      ‖G (x + y * I)‖ ≤ (M * c' ^ (α - 1) + K / (α - 1)) * y ^ (-(α - 1)) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  intro x hx y hy
  have hy' : y ∈ Ioo 0 c := ⟨hy.1, lt_of_le_of_lt hy.2 hc'.2⟩
  set P := y ^ (-(α - 1)) with hPdef
  have hP1 : 1 ≤ c' ^ (α - 1) * P := by
    have h1 : c' ^ (-(α - 1)) ≤ P := Real.rpow_le_rpow_of_nonpos hy.1 hy.2 (by linarith)
    have h2 : c' ^ (α - 1) * c' ^ (-(α - 1)) = 1 := by
      rw [Real.rpow_neg hc'.1.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc'.1 _).ne']
    calc (1 : ℝ) = c' ^ (α - 1) * c' ^ (-(α - 1)) := h2.symm
      _ ≤ c' ^ (α - 1) * P := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc'.1.le _)
  have hftc := vertical_ftc hG hgc (hxR x hx) hy' hc'
  have hint : ‖∫ t in y..c', g (x + t * I)‖ ≤ K * ∫ t in y..c', t ^ (-α) := by
    apply norm_vertical_integral_le hy.1 hy.2
    intro t ht
    have ht' : t ∈ Ioo 0 c := ⟨lt_of_lt_of_le hy.1 ht.1, lt_of_le_of_lt ht.2 hc'.2⟩
    simpa using hb _ (mem_rect (hxR x hx) ht')
  have hrp : ∫ t in y..c', t ^ (-α) ≤ P / (α - 1) := by
    have := integral_rpow_le_of_one_lt hy.1 hy.2 hα
    rwa [show (1 : ℝ) - α = -(α - 1) by ring] at this
  have hGc : ‖G (x + c' * I)‖ ≤ M := htop x hx
  rw [hftc]
  calc ‖G (x + c' * I) - I * ∫ t in y..c', g (x + t * I)‖
      ≤ ‖G (x + c' * I)‖ + ‖I * ∫ t in y..c', g (x + t * I)‖ := norm_sub_le _ _
    _ = ‖G (x + c' * I)‖ + ‖∫ t in y..c', g (x + t * I)‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ M + K * (P / (α - 1)) := add_le_add hGc (hint.trans (mul_le_mul_of_nonneg_left hrp hK))
    _ ≤ M * (c' ^ (α - 1) * P) + K * (P / (α - 1)) := by
        gcongr; exact le_mul_of_one_le_right hM hP1
    _ = (M * c' ^ (α - 1) + K / (α - 1)) * P := by ring

/-- The geometric constant `Γ = (B' - A') / c' + 1/(α - 1)`; it does not depend on `g`. -/
noncomputable def gam (A' B' c' α : ℝ) : ℝ := (B' - A') / c' + 1 / (α - 1)

/-- **Step bound linear in K** (α > 1): if the primitive vanishes at a base point `x₀ + c' i` with
`x₀ ∈ Icc A' B'`, then `‖G (x + y i)‖ ≤ K * gam A' B' c' α * y^(-(α-1))` on `Icc A' B' × (0, c']`. -/
theorem step_bound_linear {A B c A' B' c' α K x₀ : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hα : 1 < α) (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ Icc A' B') (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Ioc 0 c',
      ‖G (x + y * I)‖ ≤ K * gam A' B' c' α * y ^ (-(α - 1)) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set M := K * c' ^ (-α) * (B' - A') with hMdef
  have hAB' : 0 ≤ B' - A' := by linarith [hx₀.1, hx₀.2]
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hc'.1.le _)) hAB'
  have htop : ∀ x ∈ Icc A' B', ‖G (x + c' * I)‖ ≤ M := by
    intro x hx
    refine (norm_top_le hG hgc (hxR x₀ hx₀) (hxR x hx) hc' hG0 hb).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (Real.rpow_nonneg hc'.1.le _))
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx₀.1, hx₀.2]
  have h := step_bound_explicit hG hgc hA hB hc' hα hK hM hb htop
  intro x hx y hy
  refine (h x hx y hy).trans (le_of_eq ?_)
  have hce : c' ^ (-α) * c' ^ (α - 1) = c'⁻¹ := by
    rw [← Real.rpow_add hc'.1, show -α + (α - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  have hMc : M * c' ^ (α - 1) = K * ((B' - A') / c') := by
    rw [hMdef, show K * c' ^ (-α) * (B' - A') * c' ^ (α - 1) = K * (B' - A') * (c' ^ (-α) * c' ^ (α - 1)) by ring,
      hce]
    ring
  rw [hMc, gam]
  ring

/-- Above the base line (`c' ≤ y ≤ c₂ < c`): `‖G (x + y i)‖ ≤ K * c'^(-α) * ((B' - A') + (c₂ - c'))`. -/
theorem norm_upper_le {A B c A' B' c' c₂ α K x₀ : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hc₂ : c₂ < c) (hα : 1 < α) (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ Icc A' B') (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Icc c' c₂,
      ‖G (x + y * I)‖ ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  intro x hx y hy
  have hy' : y ∈ Ioo 0 c := ⟨lt_of_lt_of_le hc'.1 hy.1, lt_of_le_of_lt hy.2 hc₂⟩
  have hftc := vertical_ftc hG hgc (hxR x hx) hy' hc'
  have hKc : 0 ≤ K * c' ^ (-α) := mul_nonneg hK (Real.rpow_nonneg hc'.1.le _)
  have htop : ‖G (x + c' * I)‖ ≤ K * c' ^ (-α) * (B' - A') := by
    refine (norm_top_le hG hgc (hxR x₀ hx₀) (hxR x hx) hc' hG0 hb).trans ?_
    apply mul_le_mul_of_nonneg_left _ hKc
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx₀.1, hx₀.2]
  have hint : ‖∫ t in y..c', g (x + t * I)‖ ≤ K * c' ^ (-α) * |c' - y| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht1 : t ∈ uIcc y c' := uIoc_subset_uIcc ht
    rw [uIcc_of_ge hy.1] at ht1
    have ht' : t ∈ Ioo 0 c := ⟨lt_of_lt_of_le hc'.1 ht1.1, lt_of_le_of_lt (ht1.2.trans hy.2) hc₂⟩
    have h1 := hb _ (mem_rect (hxR x hx) ht')
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact Real.rpow_le_rpow_of_nonpos hc'.1 ht1.1 (by linarith)
  have hcy : |c' - y| ≤ c₂ - c' := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  rw [hftc]
  calc ‖G (x + c' * I) - I * ∫ t in y..c', g (x + t * I)‖
      ≤ ‖G (x + c' * I)‖ + ‖I * ∫ t in y..c', g (x + t * I)‖ := norm_sub_le _ _
    _ = ‖G (x + c' * I)‖ + ‖∫ t in y..c', g (x + t * I)‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ K * c' ^ (-α) * (B' - A') + K * c' ^ (-α) * (c₂ - c') :=
        add_le_add htop (hint.trans (mul_le_mul_of_nonneg_left hcy hKc))
    _ = K * c' ^ (-α) * ((B' - A') + (c₂ - c')) := by ring

/-- Geometric constant for the whole strip `(0, c₂]`. -/
noncomputable def gam2 (A' B' c' c₂ α : ℝ) : ℝ :=
  gam A' B' c' α + c' ^ (-α) * ((B' - A') + (c₂ - c')) * c₂ ^ (α - 1)

/-- **Step bound linear in K on the whole strip** (α > 1, base point `x₀ + c' i`, `c' ≤ c₂ < c`):
`‖G (x + y i)‖ ≤ K * gam2 A' B' c' c₂ α * y^(-(α-1))` for `x ∈ Icc A' B'`, `y ∈ (0, c₂]`. This is the form
that can be iterated with one fixed base point. -/
theorem step_bound_strip {A B c A' B' c' c₂ α K x₀ : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hcc : c' ≤ c₂) (hc₂ : c₂ < c) (hα : 1 < α)
    (hK : 0 ≤ K) (hx₀ : x₀ ∈ Icc A' B') (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Ioc 0 c₂,
      ‖G (x + y * I)‖ ≤ K * gam2 A' B' c' c₂ α * y ^ (-(α - 1)) := by
  intro x hx y hy
  have hP : 0 ≤ y ^ (-(α - 1)) := Real.rpow_nonneg hy.1.le _
  have hAB' : 0 ≤ B' - A' := by linarith [hx₀.1, hx₀.2]
  have hE : 0 ≤ c' ^ (-α) * ((B' - A') + (c₂ - c')) * c₂ ^ (α - 1) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hc'.1.le _) (by linarith))
      (Real.rpow_nonneg (hc'.1.le.trans hcc) _)
  have hgam : 0 ≤ gam A' B' c' α := by
    unfold gam
    exact add_nonneg (div_nonneg hAB' hc'.1.le) (div_nonneg zero_le_one (by linarith))
  rcases le_or_gt y c' with hyc | hyc
  · refine (step_bound_linear hG hgc hA hB hc' hα hK hx₀ hG0 hb x hx y ⟨hy.1, hyc⟩).trans ?_
    unfold gam2
    apply mul_le_mul_of_nonneg_right _ hP
    apply mul_le_mul_of_nonneg_left _ hK
    linarith
  · have hu := norm_upper_le hG hgc hA hB hc' hc₂ hα hK hx₀ hG0 hb x hx y ⟨hyc.le, hy.2⟩
    have hc₂0 : 0 < c₂ := lt_of_lt_of_le hc'.1 hcc
    have hP1 : 1 ≤ c₂ ^ (α - 1) * y ^ (-(α - 1)) := by
      have h1 : c₂ ^ (-(α - 1)) ≤ y ^ (-(α - 1)) := Real.rpow_le_rpow_of_nonpos hy.1 hy.2 (by linarith)
      have h2 : c₂ ^ (α - 1) * c₂ ^ (-(α - 1)) = 1 := by
        rw [Real.rpow_neg hc₂0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc₂0 _).ne']
      calc (1 : ℝ) = c₂ ^ (α - 1) * c₂ ^ (-(α - 1)) := h2.symm
        _ ≤ c₂ ^ (α - 1) * y ^ (-(α - 1)) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc₂0.le _)
    have hQ : 0 ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) :=
      mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hc'.1.le _)) (by linarith)
    calc ‖G (x + y * I)‖ ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) := hu
      _ ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) * (c₂ ^ (α - 1) * y ^ (-(α - 1))) :=
          le_mul_of_one_le_right hQ hP1
      _ = K * (c' ^ (-α) * ((B' - A') + (c₂ - c')) * c₂ ^ (α - 1)) * y ^ (-(α - 1)) := by ring
      _ ≤ K * gam2 A' B' c' c₂ α * y ^ (-(α - 1)) := by
          unfold gam2
          apply mul_le_mul_of_nonneg_right _ hP
          apply mul_le_mul_of_nonneg_left _ hK
          linarith

lemma gam2_nonneg {A' B' c' c₂ α : ℝ} (hAB : A' ≤ B') (hc' : 0 < c') (hcc : c' ≤ c₂) (hα : 1 < α) :
    0 ≤ gam2 A' B' c' c₂ α := by
  unfold gam2 gam
  have h1 : 0 ≤ (B' - A') / c' := div_nonneg (by linarith) hc'.le
  have h2 : 0 ≤ 1 / (α - 1) := div_nonneg zero_le_one (by linarith)
  have h3 : 0 ≤ c' ^ (-α) * ((B' - A') + (c₂ - c')) * c₂ ^ (α - 1) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hc'.le _) (by linarith))
      (Real.rpow_nonneg (hc'.le.trans hcc) _)
  linarith

/-- **N-fold iteration with one base point.** `G (k+1)` is a primitive of `G k` on the rectangle
`Ioo (A k) (B k) ×ℂ Ioo 0 (c k)` (rectangles shrink with `k`, all heights stay above `c'`), every `G (k+1)`
vanishes at the common base point `x₀ + c' i`, and `‖G 0 z‖ ≤ K * (Im z)^(-α₀)` with `α₀ - k > 1` for `k < N`.
Then for `k ≤ N`, `‖G k z‖ ≤ K * Π_{j<k} gam2_j * (Im z)^(-(α₀ - k))` on the `k`-th rectangle. The product
depends only on the geometry, so the bound is linear in `K` (uniform in any parameter on which only `K` depends). -/
theorem iterate_bound {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ K : ℝ} {G : ℕ → ℂ → ℂ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hK : 0 ≤ K)
    (hG : ∀ k < N, ∀ z ∈ Ioo (A k) (B k) ×ℂ Ioo 0 (c k), HasDerivAt (G (k + 1)) (G k z) z)
    (hG0c : ContinuousOn (G 0) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hz : ∀ k, G (k + 1) (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖G 0 z‖ ≤ K * z.im ^ (-α₀)) :
    ∀ k ≤ N, ContinuousOn (G k) (Ioo (A k) (B k) ×ℂ Ioo 0 (c k)) ∧
      ∀ z ∈ Ioo (A k) (B k) ×ℂ Ioo 0 (c k),
        ‖G k z‖ ≤ K * (∏ j ∈ Finset.range k, gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j))
          * z.im ^ (-(α₀ - k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨hG0c, ?_⟩
    intro z hz
    simpa using hb z hz
  | succ k ih =>
    intro hk
    have hkN : k < N := Nat.lt_of_succ_le hk
    obtain ⟨hcont, hbd⟩ := ih hkN.le
    have hsub : Ioo (A (k + 1)) (B (k + 1)) ×ℂ Ioo 0 (c (k + 1)) ⊆ Ioo (A k) (B k) ×ℂ Ioo 0 (c k) := by
      intro z hz
      rw [mem_reProdIm] at hz ⊢
      exact ⟨⟨(hA k).trans hz.1.1, hz.1.2.trans (hB k)⟩, ⟨hz.2.1, hz.2.2.trans (hc k)⟩⟩
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (hG k hkN z (hsub hz)).continuousAt.continuousWithinAt
    · have hP : 0 ≤ ∏ j ∈ Finset.range k, gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j) := by
        apply Finset.prod_nonneg
        intro j hj
        have hjN : j < N := (Finset.mem_range.mp hj).trans hkN
        exact gam2_nonneg ((hx₀ (j + 1)).1.le.trans (hx₀ (j + 1)).2.le) hc'0 (hc' (j + 1)).le (hα j hjN)
      have hst := step_bound_strip (G := G (k + 1)) (g := G k) (hG k hkN) hcont (hA k) (hB k)
        ⟨hc'0, hc' k⟩ (hc' (k + 1)).le (hc k) (hα k hkN) (mul_nonneg hK hP)
        ⟨(hx₀ (k + 1)).1.le, (hx₀ (k + 1)).2.le⟩ (hz k) hbd
      intro z hz
      rw [mem_reProdIm] at hz
      have h := hst z.re ⟨hz.1.1.le, hz.1.2.le⟩ z.im ⟨hz.2.1, hz.2.2.le⟩
      rw [re_add_im] at h
      rw [Finset.prod_range_succ]
      have he : -(α₀ - ((k + 1 : ℕ) : ℝ)) = -(α₀ - (k : ℝ) - 1) := by push_cast; ring
      rw [he]
      refine h.trans (le_of_eq ?_)
      ring

end C4a3

end C4a3part

section C4a4part
open Complex Set

namespace C4a4

variable {X : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Every step of the explicit iterated wedge primitive vanishes at its base point. -/
theorem iterPrim_base_eq_zero (f : X → ℂ → E) (z : ℂ) (k : ℕ) (a : X) :
    C4a.iterPrim f z (k + 1) a z = 0 := by
  simp [C4a.iterPrim, wedgeIntegral]

/-- **Iterated primitive on an open rectangle, no clamp.** If `f a` is holomorphic on the open
rectangle `(A, B) ×ℂ (c₀, c)` and the base point lies in it, every step of the explicit iterated wedge
primitive is holomorphic there and is the complex derivative of the next step. -/
theorem iterPrim_hasDerivAt_open [CompleteSpace E] {A B c₀ c : ℝ} {f : X → ℂ → E} {z : ℂ} {a : X}
    (hf : DifferentiableOn ℂ (f a) (Ioo A B ×ℂ Ioo c₀ c)) (hz : z ∈ Ioo A B ×ℂ Ioo c₀ c) (k : ℕ) :
    DifferentiableOn ℂ (C4a.iterPrim f z k a) (Ioo A B ×ℂ Ioo c₀ c) ∧
      ∀ w ∈ Ioo A B ×ℂ Ioo c₀ c,
        HasDerivAt (C4a.iterPrim f z (k + 1) a) (C4a.iterPrim f z k a w) w := by
  have hU : IsOpen (Ioo A B ×ℂ Ioo c₀ c) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hderiv : ∀ g : ℂ → E, DifferentiableOn ℂ g (Ioo A B ×ℂ Ioo c₀ c) →
      ∀ w ∈ Ioo A B ×ℂ Ioo c₀ c, HasDerivAt (fun w => wedgeIntegral z w g) (g w) w :=
    fun g hg w hw => B3b.hasDerivAt_wedgeIntegral ordConnected_Ioo ordConnected_Ioo hU
      hg.continuousOn hg.isConservativeOn hz hw
  have h0 : DifferentiableOn ℂ (C4a.iterPrim f z 0 a) (Ioo A B ×ℂ Ioo c₀ c) := hf
  induction k with
  | zero => exact ⟨h0, hderiv _ h0⟩
  | succ k ih =>
    have hd : DifferentiableOn ℂ (C4a.iterPrim f z (k + 1) a) (Ioo A B ×ℂ Ioo c₀ c) :=
      fun w hw => (ih.2 w hw).differentiableAt.differentiableWithinAt
    exact ⟨hd, hderiv _ hd⟩

/-- **Uniform bound for the explicit iterated primitive.** Base point `x₀ + c' i`; rectangles
`(A k, B k) ×ℂ (0, c k)` shrinking with `k`, all heights above `c'`; `f a` holomorphic on the 0-th one with
`‖f a w‖ ≤ K a * (Im w)^(-α₀)` and `α₀ - k > 1` for `k < N`. Then for `k ≤ N` on the `k`-th rectangle,
`‖iterPrim f (x₀ + c' i) k a w‖ ≤ K a * Γ_k * (Im w)^(-(α₀ - k))` with `Γ_k` independent of `a` and `f`. -/
theorem iterPrim_bound {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ : ℝ} {f : X → ℂ → ℂ} {K : X → ℝ} (a : X)
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hK : 0 ≤ K a)
    (hf : DifferentiableOn ℂ (f a) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f a w‖ ≤ K a * w.im ^ (-α₀)) :
    ∀ k ≤ N, ∀ w ∈ Ioo (A k) (B k) ×ℂ Ioo 0 (c k),
      ‖C4a.iterPrim f ((x₀ : ℂ) + c' * I) k a w‖ ≤
        K a * (∏ j ∈ Finset.range k, C4a3.gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j))
          * w.im ^ (-(α₀ - k)) := by
  have hz0 : (x₀ : ℂ) + c' * I ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) :=
    C4a3.mem_rect (hx₀ 0) ⟨hc'0, hc' 0⟩
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hsub : ∀ k, Ioo (A k) (B k) ×ℂ Ioo 0 (c k) ⊆ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) := by
    intro k w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨(hAm (Nat.zero_le k)).trans_lt hw.1.1, hw.1.2.trans_le (hBm (Nat.zero_le k))⟩,
      ⟨hw.2.1, hw.2.2.trans_le (hcm (Nat.zero_le k))⟩⟩
  have hG0c : ContinuousOn (C4a.iterPrim f ((x₀ : ℂ) + c' * I) 0 a)
      (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)) := hf.continuousOn
  have hb0 : ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0),
      ‖C4a.iterPrim f ((x₀ : ℂ) + c' * I) 0 a w‖ ≤ K a * w.im ^ (-α₀) := hb
  intro k hk
  exact (C4a3.iterate_bound (G := fun k => C4a.iterPrim f ((x₀ : ℂ) + c' * I) k a)
    hA hB hc hc'0 hc' hx₀ hα hK
    (fun j _ w hw => (iterPrim_hasDerivAt_open hf hz0 j).2 w (hsub j hw)) hG0c
    (fun j => iterPrim_base_eq_zero f _ j a) hb0 k hk).2

/-- On a closed rectangle containing the base point, the unclamped explicit iterated primitive agrees
with the clamped one of part 2 (the wedge paths stay in the rectangle). -/
theorem iterPrim_eqOn_clamp {A B c d : ℝ} (f : X → ℂ → E) {z : ℂ} (hz : z ∈ Icc A B ×ℂ Icc c d)
    (a : X) (k : ℕ) :
    EqOn (C4a.iterPrim f z k a) (C4a.iterPrim (fun a w => f a (C4a2.clamp A B c d w)) z k a)
      (Icc A B ×ℂ Icc c d) := by
  induction k with
  | zero => intro w hw; simp only [C4a.iterPrim, C4a2.clamp_eq hw]
  | succ k ih => intro w hw; exact C4a2.wedgeIntegral_congr_rect ih hz hw

/-- **Joint measurability on closed sub-rectangles.** If `f` is jointly strongly measurable and each
`f a` is continuous on a closed rectangle `R` containing the base point, the unclamped iterated primitive
coincides on `X × R` with a jointly strongly measurable function. -/
theorem iterPrim_measurable_on_rect [MeasurableSpace X] {A B c d : ℝ} {f : X → ℂ → E}
    (hAB : A ≤ B) (hcd : c ≤ d) (hf : StronglyMeasurable (Function.uncurry f))
    (hc : ∀ a, ContinuousOn (f a) (Icc A B ×ℂ Icc c d)) {z : ℂ} (hz : z ∈ Icc A B ×ℂ Icc c d)
    (k : ℕ) :
    ∃ F : X × ℂ → E, StronglyMeasurable F ∧
      ∀ a, ∀ w ∈ Icc A B ×ℂ Icc c d, F (a, w) = C4a.iterPrim f z k a w :=
  ⟨_, (C4a2.iterPrim_clamp_measurable_continuous hAB hcd hf hc z k).1,
    fun a w hw => (iterPrim_eqOn_clamp f hz a k hw).symm⟩

end C4a4
end C4a4part

section B3bpluspart
open Complex Set MeasureTheory intervalIntegral

namespace B3bplus

lemma mem_rect {A B c x t : ℝ} (hx : x ∈ Ioo A B) (ht : t ∈ Ioo 0 c) :
    (x : ℂ) + t * I ∈ Ioo A B ×ℂ Ioo 0 c := by
  rw [mem_reProdIm]; simpa using And.intro hx ht

/-- Vertical FTC: `G(x+iy) = G(x+ic') - i ∫_y^{c'} g(x+it) dt` for a primitive `G` of `g`. -/
theorem vertical_ftc {A B c x y c' : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hx : x ∈ Ioo A B) (hy : y ∈ Ioo 0 c) (hc' : c' ∈ Ioo 0 c) :
    G (x + y * I) = G (x + c' * I) - I * ∫ t in y..c', g (x + t * I) := by
  have hsub : uIcc y c' ⊆ Ioo 0 c := ordConnected_Ioo.uIcc_subset hy hc'
  have hderiv : ∀ t ∈ uIcc y c',
      HasDerivAt (fun s : ℝ => G (x + s * I)) (g (x + t * I) * I) t := by
    intro t ht
    have h1 : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (x : ℂ)
    have h2 := (hG _ (mem_rect hx (hsub ht))).comp (t : ℂ) h1
    exact h2.comp_ofReal
  have hint : IntervalIntegrable (fun t : ℝ => g (x + t * I) * I) volume y c' := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ continuousOn_const
    exact hgc.comp (by fun_prop) (fun t ht => mem_rect hx (hsub ht))
  have key := integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_mul_const] at key
  linear_combination key

/-- The vertical integral is bounded by `K ∫_y^{c'} t^(-α)`. -/
theorem norm_vertical_integral_le {x y c' α K : ℝ} {g : ℂ → ℂ} (hy0 : 0 < y) (hyc : y ≤ c')
    (hb : ∀ t ∈ Icc y c', ‖g (x + t * I)‖ ≤ K * t ^ (-α)) :
    ‖∫ t in y..c', g (x + t * I)‖ ≤ K * ∫ t in y..c', t ^ (-α) := by
  rw [← intervalIntegral.integral_const_mul]
  refine norm_integral_le_of_norm_le hyc (Filter.Eventually.of_forall fun t ht => ?_) ?_
  · exact hb t ⟨le_of_lt ht.1, ht.2⟩
  · apply IntervalIntegrable.const_mul
    apply intervalIntegral.intervalIntegrable_rpow
    right
    intro h0
    rw [uIcc_of_le hyc] at h0
    exact absurd h0.1 (not_le.mpr hy0)

/-- α > 1: `∫_y^{c'} t^(-α) ≤ y^(1-α)/(α-1)` (the exponent drops by one). -/
theorem integral_rpow_le_of_one_lt {y c' α : ℝ} (hy0 : 0 < y) (hyc : y ≤ c') (hα : 1 < α) :
    ∫ t in y..c', t ^ (-α) ≤ y ^ (1 - α) / (α - 1) := by
  have h0 : (0 : ℝ) ∉ uIcc y c' := by
    rw [uIcc_of_le hyc]; intro h; exact absurd h.1 (not_le.mpr hy0)
  rw [integral_rpow (Or.inr ⟨ne_of_lt (by linarith), h0⟩)]
  have hc0 : 0 < c' := lt_of_lt_of_le hy0 hyc
  have e1 : -α + 1 = -(α - 1) := by ring
  have e2 : 1 - α = -(α - 1) := by ring
  rw [e1, e2]
  have hpos : 0 ≤ c' ^ (-(α - 1)) := Real.rpow_nonneg hc0.le _
  have hd : 0 < α - 1 := by linarith
  rw [div_neg, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

/-- α < 1: `∫_y^{c'} t^(-α) ≤ c'^(1-α)/(1-α)` uniformly in `y > 0`. -/
theorem integral_rpow_le_of_lt_one {y c' α : ℝ} (hy0 : 0 < y) (hyc : y ≤ c') (hα : α < 1) :
    ∫ t in y..c', t ^ (-α) ≤ c' ^ (1 - α) / (1 - α) := by
  have h0 : (0 : ℝ) ∉ uIcc y c' := by
    rw [uIcc_of_le hyc]; intro h; exact absurd h.1 (not_le.mpr hy0)
  rw [integral_rpow (Or.inl (by linarith))]
  have e1 : -α + 1 = 1 - α := by ring
  rw [e1]
  have hd : 0 < 1 - α := by linarith
  have hy : 0 ≤ y ^ (1 - α) := Real.rpow_nonneg hy0.le _
  exact div_le_div_of_nonneg_right (by linarith) hd.le

/-- α < 1: the vertical slice is integrable on `(0, c')`, so `y ↦ ∫_y^{c'}` extends to `y = 0`. -/
theorem integrableOn_slice {A B c x c' α K : ℝ} {g : ℂ → ℂ}
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c)) (hx : x ∈ Ioo A B) (hc' : c' ∈ Ioo 0 c)
    (hα : α < 1) (hb : ∀ t ∈ Ioo 0 c', ‖g (x + t * I)‖ ≤ K * t ^ (-α)) :
    IntegrableOn (fun t : ℝ => g (x + t * I)) (Ioo 0 c') := by
  have hsub : Ioo 0 c' ⊆ Ioo 0 c := Ioo_subset_Ioo_right hc'.2.le
  have hmeas : AEStronglyMeasurable (fun t : ℝ => g (x + t * I)) (volume.restrict (Ioo 0 c')) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    exact hgc.comp (by fun_prop) (fun t ht => mem_rect hx (hsub ht))
  have hdom : IntegrableOn (fun t : ℝ => K * t ^ (-α)) (Ioo 0 c') :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hc'.1).2 (by linarith)).const_mul K
  refine hdom.mono' hmeas ?_
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hb)

/-- **Step lemma, α > 1**: a primitive of a `y^(-α)`-bounded function is `y^(-(α-1))`-bounded,
uniformly on `Icc A' B' × (0, c']` (A < A', B' < B, c' < c). -/
theorem step_bound {A B c A' B' c' α K : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hα : 1 < α) (hK : 0 ≤ K)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∃ K', 0 ≤ K' ∧ ∀ x ∈ Icc A' B', ∀ y ∈ Ioc 0 c', ‖G (x + y * I)‖ ≤ K' * y ^ (-(α - 1)) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn (fun x : ℝ => G (x + c' * I)) (Icc A' B') := by
    intro x hx
    have := (hG _ (mem_rect (hxR x hx) hc')).continuousAt
    exact ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (g := G) (f := fun x : ℝ => (x : ℂ) + c' * I) this (by fun_prop))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set C' := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hd : 0 < α - 1 := by linarith
  refine ⟨C' * c' ^ (α - 1) + K / (α - 1),
    add_nonneg (mul_nonneg hC'0 (Real.rpow_nonneg hc'.1.le _)) (div_nonneg hK hd.le), fun x hx y hy => ?_⟩
  have hy' : y ∈ Ioo 0 c := ⟨hy.1, lt_of_le_of_lt hy.2 hc'.2⟩
  set P := y ^ (-(α - 1)) with hPdef
  have hP1 : 1 ≤ c' ^ (α - 1) * P := by
    have h1 : c' ^ (-(α - 1)) ≤ P := Real.rpow_le_rpow_of_nonpos hy.1 hy.2 (by linarith)
    have h2 : c' ^ (α - 1) * c' ^ (-(α - 1)) = 1 := by
      rw [Real.rpow_neg hc'.1.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc'.1 _).ne']
    calc (1 : ℝ) = c' ^ (α - 1) * c' ^ (-(α - 1)) := h2.symm
      _ ≤ c' ^ (α - 1) * P := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc'.1.le _)
  have hftc := vertical_ftc hG hgc (hxR x hx) hy' hc'
  have hint : ‖∫ t in y..c', g (x + t * I)‖ ≤ K * ∫ t in y..c', t ^ (-α) := by
    apply norm_vertical_integral_le hy.1 hy.2
    intro t ht
    have ht' : t ∈ Ioo 0 c := ⟨lt_of_lt_of_le hy.1 ht.1, lt_of_le_of_lt ht.2 hc'.2⟩
    simpa using hb _ (mem_rect (hxR x hx) ht')
  have hrp : ∫ t in y..c', t ^ (-α) ≤ P / (α - 1) := by
    have := integral_rpow_le_of_one_lt hy.1 hy.2 hα
    rwa [show (1 : ℝ) - α = -(α - 1) by ring] at this
  have hGc : ‖G (x + c' * I)‖ ≤ C' := (hC x hx).trans (le_max_left _ _)
  rw [hftc]
  calc ‖G (x + c' * I) - I * ∫ t in y..c', g (x + t * I)‖
      ≤ ‖G (x + c' * I)‖ + ‖I * ∫ t in y..c', g (x + t * I)‖ := norm_sub_le _ _
    _ = ‖G (x + c' * I)‖ + ‖∫ t in y..c', g (x + t * I)‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ C' + K * (P / (α - 1)) := add_le_add hGc (hint.trans (mul_le_mul_of_nonneg_left hrp hK))
    _ ≤ C' * (c' ^ (α - 1) * P) + K * (P / (α - 1)) := by
        gcongr; exact le_mul_of_one_le_right hC'0 hP1
    _ = (C' * c' ^ (α - 1) + K / (α - 1)) * P := by ring

/-! ### Part 2: edge continuity for α < 1. -/

lemma rect_open {A B c : ℝ} : IsOpen (Ioo A B ×ℂ Ioo 0 c) := isOpen_Ioo.reProdIm isOpen_Ioo

/-- α < 1: `‖∫_0^y g(x+it)‖ ≤ K·y^(1-α)/(1-α)` (lower limit 0 allowed). -/
theorem norm_slice_integral_le {A B c x y c' α K : ℝ} {g : ℂ → ℂ}
    (hx : x ∈ Ioo A B) (hy : y ∈ Icc 0 c') (hc' : c' ∈ Ioo 0 c) (hα : α < 1)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ‖∫ t in (0:ℝ)..y, g (x + t * I)‖ ≤ K * (y ^ (1 - α) / (1 - α)) := by
  have hle : ‖∫ t in (0:ℝ)..y, g (x + t * I)‖ ≤ ∫ t in (0:ℝ)..y, K * t ^ (-α) := by
    refine norm_integral_le_of_norm_le hy.1 (Filter.Eventually.of_forall fun t ht => ?_) ?_
    · have ht' : t ∈ Ioo 0 c := ⟨ht.1, lt_of_le_of_lt (ht.2.trans hy.2) hc'.2⟩
      simpa using hb _ (mem_rect hx ht')
    · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul K
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))] at hle
  have e1 : -α + 1 = 1 - α := by ring
  rw [e1, Real.zero_rpow (by linarith : (1 - α) ≠ 0), sub_zero] at hle
  exact hle

/-- α < 1: `x ↦ ∫_0^{c'} g(x+it)` is continuous on `(A,B)` (dominated convergence, bound `K t^(-α)`). -/
theorem continuousAt_edge_integral {A B c x₀ c' α K : ℝ} {g : ℂ → ℂ}
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c)) (hx₀ : x₀ ∈ Ioo A B) (hc' : c' ∈ Ioo 0 c)
    (hα : α < 1) (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ContinuousAt (fun x : ℝ => ∫ t in (0:ℝ)..c', g (x + t * I)) x₀ := by
  have hev : ∀ᶠ x in nhds x₀, x ∈ Ioo A B := Ioo_mem_nhds hx₀.1 hx₀.2
  have hI : uIoc (0:ℝ) c' = Ioc 0 c' := uIoc_of_le hc'.1.le
  have hsub : ∀ t ∈ Ioc (0:ℝ) c', t ∈ Ioo 0 c := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hc'.2⟩
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun (x : ℝ) (t : ℝ) => g (x + t * I)) (bound := fun t => K * t ^ (-α)) ?_ ?_ ?_ ?_
  · filter_upwards [hev] with x hx
    rw [hI]
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    exact hgc.comp (by fun_prop) (fun t ht => mem_rect hx (hsub t ht))
  · filter_upwards [hev] with x hx
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [hI] at ht
    simpa using hb _ (mem_rect hx (hsub t ht))
  · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul K
  · refine Filter.Eventually.of_forall fun t ht => ?_
    rw [hI] at ht
    have hm := mem_rect hx₀ (hsub t ht)
    have hgat : ContinuousAt g ((x₀ : ℂ) + t * I) := hgc.continuousAt (rect_open.mem_nhds hm)
    exact ContinuousAt.comp (g := g) (f := fun x : ℝ => (x : ℂ) + t * I) hgat (by fun_prop)

/-- **Edge continuity, α < 1.** With `F = G` above the edge and
`F(x) = G(x+ic') - i∫_0^{c'} g(x+it)` on it, `F` is continuous on `Ioo A B ×ℂ Ico 0 c'`. -/
theorem edge_continuousOn {A B c c' α K : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c)) (hc' : c' ∈ Ioo 0 c) (hα : α < 1)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ContinuousOn (fun z : ℂ => if 0 < z.im then G z
      else G (z.re + c' * I) - I * ∫ t in (0:ℝ)..c', g (z.re + t * I)) (Ioo A B ×ℂ Ico 0 c') := by
  set F : ℂ → ℂ := fun z => if 0 < z.im then G z
      else G (z.re + c' * I) - I * ∫ t in (0:ℝ)..c', g (z.re + t * I) with hFdef
  set Φ : ℝ → ℂ := fun x => G (x + c' * I) - I * ∫ t in (0:ℝ)..c', g (x + t * I) with hΦdef
  set J : ℂ → ℂ := fun z => ∫ t in (0:ℝ)..z.im, g (z.re + t * I) with hJdef
  have hc'c : Ioo (0:ℝ) c' ⊆ Ioo 0 c := Ioo_subset_Ioo_right hc'.2.le
  -- slice interval-integrability on [0, c']
  have hII : ∀ x ∈ Ioo A B, IntervalIntegrable (fun t : ℝ => g (x + t * I)) volume 0 c' := by
    intro x hx
    have hio := integrableOn_slice hgc hx hc' hα (fun t ht => by
      simpa using hb _ (mem_rect hx (hc'c ht)))
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hc'.1.le).2 hio
  have rep : ∀ z ∈ Ioo A B ×ℂ Ico 0 c', F z = Φ z.re + I * J z := by
    intro z hz
    rw [mem_reProdIm] at hz
    by_cases h : 0 < z.im
    · have hy : z.im ∈ Ioo 0 c := ⟨h, lt_of_lt_of_le hz.2.2 hc'.2.le⟩
      have hftc := vertical_ftc hG hgc hz.1 hy hc'
      rw [re_add_im] at hftc
      have h1 : IntervalIntegrable (fun t : ℝ => g (z.re + t * I)) volume 0 z.im :=
        (hII _ hz.1).mono_set (by
        rw [uIcc_of_le h.le, uIcc_of_le hc'.1.le]; exact Icc_subset_Icc_right hz.2.2.le)
      have h2 : IntervalIntegrable (fun t : ℝ => g (z.re + t * I)) volume z.im c' :=
        (hII _ hz.1).mono_set (by
        rw [uIcc_of_le hz.2.2.le, uIcc_of_le hc'.1.le]; exact Icc_subset_Icc_left h.le)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      simp only [hFdef, hΦdef, hJdef, if_pos h]
      rw [hftc, ← hadd]; ring
    · have h0 : z.im = 0 := le_antisymm (not_lt.mp h) hz.2.1
      have hF : F z = Φ z.re := by simp only [hFdef, hΦdef]; exact if_neg h
      rw [hF]
      simp only [hJdef, h0, intervalIntegral.integral_same, mul_zero, add_zero]
  intro z₀ hz₀
  have hz₀' := hz₀
  rw [mem_reProdIm] at hz₀'
  by_cases h : 0 < z₀.im
  · have hmem : z₀ ∈ Ioo A B ×ℂ Ioo 0 c := by
      rw [mem_reProdIm]; exact ⟨hz₀'.1, h, lt_of_lt_of_le hz₀'.2.2 hc'.2.le⟩
    have hGc : ContinuousAt G z₀ := (hG z₀ hmem).continuousAt
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
    have heq : G =ᶠ[nhds z₀] F := by
      filter_upwards [hopen.mem_nhds h] with z hz
      simp only [hFdef, if_pos (show 0 < z.im from hz)]
    exact (hGc.congr heq).continuousWithinAt
  · have h0 : z₀.im = 0 := le_antisymm (not_lt.mp h) hz₀'.2.1
    -- Φ continuous at z₀.re
    have hΦ : ContinuousAt Φ z₀.re := by
      have hGc' : ContinuousAt (fun x : ℝ => G (x + c' * I)) z₀.re := by
        have := (hG _ (mem_rect hz₀'.1 hc')).continuousAt
        exact ContinuousAt.comp (g := G) (f := fun x : ℝ => (x : ℂ) + c' * I) this (by fun_prop)
      exact hGc'.sub (continuousAt_const.mul (continuousAt_edge_integral hgc hz₀'.1 hc' hα hb))
    have hΦt : Filter.Tendsto (fun z : ℂ => Φ z.re) (nhdsWithin z₀ (Ioo A B ×ℂ Ico 0 c'))
        (nhds (Φ z₀.re)) :=
      ((hΦ.comp continuous_re.continuousAt).tendsto).mono_left nhdsWithin_le_nhds
    -- J → 0
    have hpow : Filter.Tendsto (fun z : ℂ => K * (z.im ^ (1 - α) / (1 - α))) (nhds z₀) (nhds 0) := by
      have hc : ContinuousAt (fun z : ℂ => K * (z.im ^ (1 - α) / (1 - α))) z₀ := by
        apply ContinuousAt.mul continuousAt_const
        apply ContinuousAt.div_const
        exact (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).comp continuous_im.continuousAt
      have hv : K * (z₀.im ^ (1 - α) / (1 - α)) = 0 := by
        rw [h0, Real.zero_rpow (by linarith : (1 - α) ≠ 0)]; simp
      convert hc.tendsto using 2
      exact hv.symm
    have hJt : Filter.Tendsto J (nhdsWithin z₀ (Ioo A B ×ℂ Ico 0 c')) (nhds 0) := by
      refine squeeze_zero_norm' ?_ (hpow.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [mem_reProdIm] at hz
      exact norm_slice_integral_le hz.1 ⟨hz.2.1, hz.2.2.le⟩ hc' hα hb
    have hJ0 : J z₀ = 0 := by simp only [hJdef, h0, intervalIntegral.integral_same]
    have hsum := hΦt.add (hJt.const_mul I)
    rw [mul_zero, add_zero] at hsum
    have hFz₀ : F z₀ = Φ z₀.re := by rw [rep z₀ hz₀, hJ0, mul_zero, add_zero]
    show Filter.Tendsto F _ _
    rw [hFz₀]
    exact hsum.congr' (eventually_nhdsWithin_of_forall fun z hz => (rep z hz).symm)

end B3bplus
end B3bpluspart

section C4a5part
open Complex Set MeasureTheory intervalIntegral

namespace C4a5

variable {X : Type*}

/-- **Edge continuity of the explicit iterated primitive.** Same hypotheses as `C4a4.iterPrim_bound`,
and in addition the exponent left after `N` steps is below 1 (`α₀ - N < 1`). Then for every cut height
`h ∈ (0, c N)` the `(N+1)`-st step, extended to the edge `Im = 0` by the vertical integral of the `N`-th
step, is continuous on `(A N, B N) ×ℂ [0, h)`. -/
theorem iterPrim_edge_continuousOn {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h : ℝ} {f : X → ℂ → ℂ}
    {K : X → ℝ} (a : X)
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN : α₀ - (N : ℝ) < 1) (hK : 0 ≤ K a)
    (hf : DifferentiableOn ℂ (f a) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f a w‖ ≤ K a * w.im ^ (-α₀))
    (hh : h ∈ Ioo 0 (c N)) :
    ContinuousOn (fun w : ℂ => if 0 < w.im then C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) a w
      else C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) a (w.re + h * I)
        - I * ∫ t in (0:ℝ)..h, C4a.iterPrim f ((x₀ : ℂ) + c' * I) N a (w.re + t * I))
      (Ioo (A N) (B N) ×ℂ Ico 0 h) := by
  have hz0 : (x₀ : ℂ) + c' * I ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) :=
    C4a3.mem_rect (hx₀ 0) ⟨hc'0, hc' 0⟩
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hsub : Ioo (A N) (B N) ×ℂ Ioo 0 (c N) ⊆ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨(hAm (Nat.zero_le N)).trans_lt hw.1.1, hw.1.2.trans_le (hBm (Nat.zero_le N))⟩,
      ⟨hw.2.1, hw.2.2.trans_le (hcm (Nat.zero_le N))⟩⟩
  have hD := C4a4.iterPrim_hasDerivAt_open hf hz0 N
  exact B3bplus.edge_continuousOn (α := α₀ - (N : ℝ))
    (K := K a * ∏ j ∈ Finset.range N, C4a3.gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j))
    (fun w hw => hD.2 w (hsub hw)) ((hD.1.mono hsub).continuousOn) hh hαN
    (fun w hw => C4a4.iterPrim_bound a hA hB hc hc'0 hc' hx₀ hα hK hf hb N le_rfl w hw)

end C4a5
end C4a5part

section C4a6part
open Complex Set MeasureTheory intervalIntegral

namespace C4a6

variable {X : Type*}

/-- Top-line bound for heights `y ∈ [c', c₂]`, only `0 ≤ α` needed (the exponent may be below 1). -/
theorem norm_upper_le' {A B c A' B' c' c₂ α K x₀ : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hc₂ : c₂ < c) (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ Icc A' B') (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Icc c' c₂,
      ‖G (x + y * I)‖ ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  intro x hx y hy
  have hy' : y ∈ Ioo 0 c := ⟨lt_of_lt_of_le hc'.1 hy.1, lt_of_le_of_lt hy.2 hc₂⟩
  have hftc := C4a3.vertical_ftc hG hgc (hxR x hx) hy' hc'
  have hKc : 0 ≤ K * c' ^ (-α) := mul_nonneg hK (Real.rpow_nonneg hc'.1.le _)
  have htop : ‖G (x + c' * I)‖ ≤ K * c' ^ (-α) * (B' - A') := by
    refine (C4a3.norm_top_le hG hgc (hxR x₀ hx₀) (hxR x hx) hc' hG0 hb).trans ?_
    apply mul_le_mul_of_nonneg_left _ hKc
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx₀.1, hx₀.2]
  have hint : ‖∫ t in y..c', g (x + t * I)‖ ≤ K * c' ^ (-α) * |c' - y| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht1 : t ∈ uIcc y c' := uIoc_subset_uIcc ht
    rw [uIcc_of_ge hy.1] at ht1
    have ht' : t ∈ Ioo 0 c := ⟨lt_of_lt_of_le hc'.1 ht1.1, lt_of_le_of_lt (ht1.2.trans hy.2) hc₂⟩
    have h1 := hb _ (C4a3.mem_rect (hxR x hx) ht')
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact Real.rpow_le_rpow_of_nonpos hc'.1 ht1.1 (by linarith)
  have hcy : |c' - y| ≤ c₂ - c' := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  rw [hftc]
  calc ‖G (x + c' * I) - I * ∫ t in y..c', g (x + t * I)‖
      ≤ ‖G (x + c' * I)‖ + ‖I * ∫ t in y..c', g (x + t * I)‖ := norm_sub_le _ _
    _ = ‖G (x + c' * I)‖ + ‖∫ t in y..c', g (x + t * I)‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ K * c' ^ (-α) * (B' - A') + K * c' ^ (-α) * (c₂ - c') :=
        add_le_add htop (hint.trans (mul_le_mul_of_nonneg_left hcy hKc))
    _ = K * c' ^ (-α) * ((B' - A') + (c₂ - c')) := by ring

/-- α < 1: the vertical integral from height `y > 0` up to `h` is bounded uniformly in `y`. -/
theorem norm_vert_le {A B c x y h α K : ℝ} {g : ℂ → ℂ} (hx : x ∈ Ioo A B) (hy : 0 < y)
    (hyh : y ≤ h) (hh : h < c) (hα : α < 1) (hK : 0 ≤ K)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ‖∫ t in y..h, g (x + t * I)‖ ≤ K * (h ^ (1 - α) / (1 - α)) := by
  have hle : ‖∫ t in y..h, g (x + t * I)‖ ≤ ∫ t in y..h, K * t ^ (-α) := by
    refine norm_integral_le_of_norm_le hyh (Filter.Eventually.of_forall fun t ht => ?_) ?_
    · have ht' : t ∈ Ioo 0 c := ⟨hy.trans ht.1, lt_of_le_of_lt ht.2 hh⟩
      simpa using hb _ (C4a3.mem_rect hx ht')
    · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul K
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))] at hle
  have e1 : -α + 1 = 1 - α := by ring
  rw [e1] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ hK)
  have h1 : 0 ≤ y ^ (1 - α) := Real.rpow_nonneg hy.le _
  have h2 : 0 < 1 - α := by linarith
  exact div_le_div_of_nonneg_right (by linarith) h2.le

/-- **Edge bound, generic form.** `G` is a primitive of `g` on `(A, B) ×ℂ (0, c)`, vanishing at the base
point `x₀ + c' i`, and `‖g‖ ≤ K (Im)^(-α)` with `0 ≤ α < 1`. Then the edge extension of `G` (vertical
integral from the cut height `h`) is bounded by `K` times a geometric constant on `[A', B'] ×ℂ [0, h)`. -/
theorem edge_bound {A B c A' B' c' h α K x₀ : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hch : c' ≤ h) (hh : h < c)
    (hα0 : 0 ≤ α) (hα : α < 1) (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ Icc A' B') (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∀ w ∈ Icc A' B' ×ℂ Ico 0 h,
      ‖(if 0 < w.im then G w else G (w.re + h * I) - I * ∫ t in (0:ℝ)..h, g (w.re + t * I))‖
        ≤ K * (c' ^ (-α) * ((B' - A') + (h - c')) + 2 * (h ^ (1 - α) / (1 - α))) := by
  intro w hw
  rw [mem_reProdIm] at hw
  obtain ⟨hx, hy⟩ := hw
  have hxR : w.re ∈ Ioo A B := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hhc : h ∈ Ioo 0 c := ⟨lt_of_lt_of_le hc'.1 hch, hh⟩
  have htop : ‖G (w.re + h * I)‖ ≤ K * c' ^ (-α) * ((B' - A') + (h - c')) :=
    norm_upper_le' hG hgc hA hB hc' hh hα0 hK hx₀ hG0 hb w.re hx h ⟨hch, le_rfl⟩
  have hKt : 0 ≤ K * (h ^ (1 - α) / (1 - α)) :=
    mul_nonneg hK (div_nonneg (Real.rpow_nonneg hhc.1.le _) (by linarith))
  split_ifs with hpos
  · have hv := norm_vert_le hxR hpos hy.2.le hh hα hK hb
    calc ‖G w‖ = ‖G (w.re + w.im * I)‖ := by rw [re_add_im]
      _ = ‖G (w.re + h * I) - I * ∫ t in w.im..h, g (w.re + t * I)‖ := by
          rw [C4a3.vertical_ftc hG hgc hxR ⟨hpos, hy.2.trans hh⟩ hhc]
      _ ≤ ‖G (w.re + h * I)‖ + ‖∫ t in w.im..h, g (w.re + t * I)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_I, one_mul]
      _ ≤ K * c' ^ (-α) * ((B' - A') + (h - c')) + K * (h ^ (1 - α) / (1 - α)) :=
          add_le_add htop hv
      _ = K * (c' ^ (-α) * ((B' - A') + (h - c')) + 2 * (h ^ (1 - α) / (1 - α)))
            - K * (h ^ (1 - α) / (1 - α)) := by ring
      _ ≤ K * (c' ^ (-α) * ((B' - A') + (h - c')) + 2 * (h ^ (1 - α) / (1 - α))) :=
          sub_le_self _ hKt
  · have hs := B3bplus.norm_slice_integral_le hxR ⟨hhc.1.le, le_rfl⟩ hhc hα hb
    calc ‖G (w.re + h * I) - I * ∫ t in (0:ℝ)..h, g (w.re + t * I)‖
        ≤ ‖G (w.re + h * I)‖ + ‖∫ t in (0:ℝ)..h, g (w.re + t * I)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_I, one_mul]
      _ ≤ K * c' ^ (-α) * ((B' - A') + (h - c')) + K * (h ^ (1 - α) / (1 - α)) :=
          add_le_add htop hs
      _ = K * (c' ^ (-α) * ((B' - A') + (h - c')) + 2 * (h ^ (1 - α) / (1 - α)))
            - K * (h ^ (1 - α) / (1 - α)) := by ring
      _ ≤ K * (c' ^ (-α) * ((B' - A') + (h - c')) + 2 * (h ^ (1 - α) / (1 - α))) :=
          sub_le_self _ hKt

/-- **Edge bound for the explicit iterated primitive, linear in `K a`.** Hypotheses of part 5, plus
`0 ≤ α₀ - N`, a closed sub-interval `[A', B'] ⊂ (A N, B N)` containing `x₀`, and `c' ≤ h < c N`. The
geometric factor multiplying `K a` does not depend on `a` or `f`. -/
theorem iterPrim_edge_bound {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' : ℝ} {f : X → ℂ → ℂ}
    {K : X → ℝ} (a : X)
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1) (hK : 0 ≤ K a)
    (hf : DifferentiableOn ℂ (f a) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f a w‖ ≤ K a * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N) :
    ∀ w ∈ Icc A' B' ×ℂ Ico 0 h,
      ‖(if 0 < w.im then C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) a w
        else C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) a (w.re + h * I)
          - I * ∫ t in (0:ℝ)..h, C4a.iterPrim f ((x₀ : ℂ) + c' * I) N a (w.re + t * I))‖
        ≤ K a * (∏ j ∈ Finset.range N, C4a3.gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j))
          * (c' ^ (-(α₀ - (N : ℝ))) * ((B' - A') + (h - c'))
            + 2 * (h ^ (1 - (α₀ - (N : ℝ))) / (1 - (α₀ - (N : ℝ))))) := by
  have hz0 : (x₀ : ℂ) + c' * I ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) :=
    C4a3.mem_rect (hx₀ 0) ⟨hc'0, hc' 0⟩
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hsub : Ioo (A N) (B N) ×ℂ Ioo 0 (c N) ⊆ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨(hAm (Nat.zero_le N)).trans_lt hw.1.1, hw.1.2.trans_le (hBm (Nat.zero_le N))⟩,
      ⟨hw.2.1, hw.2.2.trans_le (hcm (Nat.zero_le N))⟩⟩
  have hP : 0 ≤ ∏ j ∈ Finset.range N, C4a3.gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j) :=
    Finset.prod_nonneg fun j hj => C4a3.gam2_nonneg
      ((hx₀ (j + 1)).1.le.trans (hx₀ (j + 1)).2.le) hc'0 (hc' (j + 1)).le
      (hα j (Finset.mem_range.1 hj))
  have hD := C4a4.iterPrim_hasDerivAt_open hf hz0 N
  exact edge_bound (A := A N) (B := B N) (c := c N)
    (fun w hw => hD.2 w (hsub hw)) ((hD.1.mono hsub).continuousOn) hA' hB' ⟨hc'0, hc' N⟩ hch hh
    hαN0 hαN (mul_nonneg hK hP) hx₀' (C4a4.iterPrim_base_eq_zero f _ N a)
    (fun w hw => C4a4.iterPrim_bound a hA hB hc hc'0 hc' hx₀ hα hK hf hb N le_rfl w hw)

end C4a6
end C4a6part


/-! # C4b: integration by parts and the edge limit under a parameter integral (camp 3, pure Mathlib)

Two glue steps for the two-variable boundary-value uniqueness argument. A family `G p k` of iterated
primitives depends on a parameter `p` in a measure space. (1) At a fixed height `y`, repeated integration
by parts against a smooth compactly supported real test function holds after integrating against any
weight `ψ p` in the parameter. (2) If each `F p` is continuous up to the real edge on a closed rectangle and
is bounded there by `M p` with `‖ψ‖ · M` integrable, the weighted parameter integral of the line integrals
`∫ F p (x + iy) χ(x) dx` tends, as `y → 0+`, to the same expression at the edge (dominated convergence).

The file first repeats, unchanged, the one-variable integration-by-parts and edge-limit pieces of B4. -/

section PartIBP
open Complex Set MeasureTheory
open scoped ContDiff

namespace B4

lemma tsupport_iteratedDeriv_subset {φ : ℝ → ℝ} :
    ∀ m : ℕ, tsupport (iteratedDeriv m φ) ⊆ tsupport φ
  | 0 => by simp
  | m + 1 => by
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans (tsupport_iteratedDeriv_subset m)

lemma iteratedDeriv_eq_zero_of_notMem {φ : ℝ → ℝ} {x : ℝ} (h : x ∉ tsupport φ) (k : ℕ) :
    iteratedDeriv k φ x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hx => h (tsupport_iteratedDeriv_subset k hx))

lemma contDiff_iteratedDeriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m φ) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv m hφ

/-- A complex derivative of `G` at `x + iy` is the real derivative of `s ↦ G (s + iy)` at `x`. -/
lemma hasDerivAt_line {G g : ℂ → ℂ} {x y : ℝ} (h : HasDerivAt G (g (x + y * I)) (x + y * I)) :
    HasDerivAt (fun s : ℝ => G (s + y * I)) (g (x + y * I)) x := by
  have h1 : HasDerivAt (fun w : ℂ => w + y * I) 1 (x : ℂ) := (hasDerivAt_id _).add_const _
  have h2 := h.comp (x : ℂ) h1
  rw [mul_one] at h2
  exact h2.comp_ofReal

/-- **One integration by parts on a horizontal segment.** -/
theorem ibp_step {a b y : ℝ} {G g : ℂ → ℂ} {φ : ℝ → ℝ}
    (hG : ∀ x ∈ uIcc a b, HasDerivAt G (g (x + y * I)) (x + y * I))
    (hgc : ContinuousOn (fun x : ℝ => g (x + y * I)) (uIcc a b))
    (hd : Differentiable ℝ φ) (hdc : Continuous (deriv φ)) (ha : φ a = 0) (hb : φ b = 0) :
    ∫ x in a..b, g (x + y * I) * (φ x : ℂ) =
      - ∫ x in a..b, G (x + y * I) * ((deriv φ x : ℝ) : ℂ) := by
  have hv : ∀ x ∈ uIcc a b, HasDerivAt (fun s : ℝ => (φ s : ℂ)) ((deriv φ x : ℝ) : ℂ) x :=
    fun x _ => (hd x).hasDerivAt.ofReal_comp
  have hdc' : Continuous (fun x => ((deriv φ x : ℝ) : ℂ)) := continuous_ofReal.comp hdc
  have key : ∫ x in a..b, G (x + y * I) * ((deriv φ x : ℝ) : ℂ) =
      G (b + y * I) * (φ b : ℂ) - G (a + y * I) * (φ a : ℂ) -
        ∫ x in a..b, g (x + y * I) * (φ x : ℂ) :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun s : ℝ => G (s + y * I)) (u' := fun s => g (s + y * I))
      (v := fun s : ℝ => (φ s : ℂ)) (v' := fun s => ((deriv φ s : ℝ) : ℂ))
      (fun x hx => hasDerivAt_line (hG x hx)) hv hgc.intervalIntegrable
      (hdc'.intervalIntegrable a b)
  rw [key, ha, hb]
  simp

/-- **Repeated integration by parts on a horizontal segment.** If `G (k+1)' = G k` along the
line `Im z = y` over `[a, b]` and all derivatives of the smooth `φ` vanish at `a` and `b`, then
`∫_a^b G 0 (x+iy) φ(x) dx = (-1)^m ∫_a^b G m (x+iy) φ^(m)(x) dx`. -/
theorem ibp_iter {a b y : ℝ} {G : ℕ → ℂ → ℂ} {φ : ℝ → ℝ}
    (hG : ∀ k, ∀ x ∈ uIcc a b, HasDerivAt (G (k + 1)) (G k (x + y * I)) (x + y * I))
    (hc0 : ContinuousOn (fun x : ℝ => G 0 (x + y * I)) (uIcc a b))
    (hφ : ContDiff ℝ ∞ φ) (ha : ∀ k, iteratedDeriv k φ a = 0) (hb : ∀ k, iteratedDeriv k φ b = 0)
    (m : ℕ) :
    ∫ x in a..b, G 0 (x + y * I) * (φ x : ℂ) =
      (-1) ^ m * ∫ x in a..b, G m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih]
    have hcm : ContinuousOn (fun x : ℝ => G m (x + y * I)) (uIcc a b) := by
      cases m with
      | zero => exact hc0
      | succ j => exact fun x hx => (hasDerivAt_line (hG j x hx)).continuousAt.continuousWithinAt
    have hφm : ContDiff ℝ 1 (iteratedDeriv m φ) := by
      have := contDiff_infty.mp (contDiff_iteratedDeriv hφ m) 1
      exact_mod_cast this
    have h1 := ibp_step (G := G (m + 1)) (g := G m) (φ := iteratedDeriv m φ)
      (fun x hx => hG m x hx) hcm (hφm.differentiable one_ne_zero)
      (hφm.continuous_deriv le_rfl) (ha m) (hb m)
    rw [h1, iteratedDeriv_succ, pow_succ]
    ring

/-- **Whole-line form.** For `φ` smooth with `tsupport φ ⊆ (a, b)`, the integrals over `ℝ`
satisfy `∫ G 0 (x+iy) φ(x) dx = (-1)^m ∫ G m (x+iy) φ^(m)(x) dx`. -/
theorem ibp_line {a b y : ℝ} (hab : a ≤ b) {G : ℕ → ℂ → ℂ} {φ : ℝ → ℝ}
    (hG : ∀ k, ∀ x ∈ uIcc a b, HasDerivAt (G (k + 1)) (G k (x + y * I)) (x + y * I))
    (hc0 : ContinuousOn (fun x : ℝ => G 0 (x + y * I)) (uIcc a b))
    (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo a b) (m : ℕ) :
    ∫ x : ℝ, G 0 (x + y * I) * (φ x : ℂ) =
      (-1) ^ m * ∫ x : ℝ, G m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) := by
  have hz : ∀ k, ∀ x, x ∉ Ioo a b → iteratedDeriv k φ x = 0 := fun k x hx =>
    iteratedDeriv_eq_zero_of_notMem (fun h => hx (hsupp h)) k
  have hfull : ∀ (F : ℝ → ℂ) (ψ : ℝ → ℝ), (∀ x, x ∉ Ioo a b → ψ x = 0) →
      ∫ x, F x * (ψ x : ℂ) = ∫ x in a..b, F x * (ψ x : ℂ) := by
    intro F ψ hψ
    rw [intervalIntegral.integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [hψ x (fun h => hx (Ioo_subset_Ioc_self h)), ofReal_zero, mul_zero]
  have h0 : ∫ x : ℝ, G 0 (x + y * I) * (φ x : ℂ) = ∫ x in a..b, G 0 (x + y * I) * (φ x : ℂ) :=
    hfull _ φ (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h)))
  have hm : ∫ x : ℝ, G m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) =
      ∫ x in a..b, G m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) :=
    hfull _ (iteratedDeriv m φ) (hz m)
  rw [h0, hm]
  exact ibp_iter hG hc0 hφ (fun k => hz k a (by simp)) (fun k => hz k b (by simp)) m

end B4
end PartIBP

section PartEdge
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
end PartEdge

section PartC4b
open Complex Set MeasureTheory Filter Topology
open scoped ContDiff

namespace C4b

/-- **Parametric integration by parts at a fixed height.** Weighted by any `ψ` on the parameter space,
`∫ ψ p ∫ G p 0 (x+iy) φ(x) dx dμ = (-1)^m ∫ ψ p ∫ G p m (x+iy) φ^(m)(x) dx dμ`. -/
theorem param_ibp {X : Type*} [MeasurableSpace X] (μ : Measure X) {a b y : ℝ} (hab : a ≤ b)
    {G : X → ℕ → ℂ → ℂ} {φ : ℝ → ℝ}
    (hG : ∀ p k, ∀ x ∈ uIcc a b, HasDerivAt (G p (k + 1)) (G p k (x + y * I)) (x + y * I))
    (hc0 : ∀ p, ContinuousOn (fun x : ℝ => G p 0 (x + y * I)) (uIcc a b))
    (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo a b) (ψ : X → ℂ) (m : ℕ) :
    ∫ p, ψ p * (∫ x : ℝ, G p 0 (x + y * I) * (φ x : ℂ)) ∂μ =
      (-1) ^ m * ∫ p, ψ p * (∫ x : ℝ, G p m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ)) ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [B4.ibp_line hab (hG p) (hc0 p) hφ hsupp m]
  ring

lemma mem_rect_line {a b c x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc 0 c) :
    (x : ℂ) + y * I ∈ Icc a b ×ℂ Icc 0 c := by
  rw [mem_reProdIm]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  exact ⟨hx, hy⟩

/-- **Edge limit under a parameter integral (dominated convergence).** -/
theorem tendsto_param_line_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) {F : X → ℂ → ℂ}
    (hF : ∀ p, ContinuousOn (F p) (Icc a b ×ℂ Icc 0 c)) {χ : ℝ → ℂ} (hχ : Continuous χ)
    {Cχ : ℝ} (hCχ : ∀ x, ‖χ x‖ ≤ Cχ) {M : X → ℝ}
    (hM : ∀ p, ∀ w ∈ Icc a b ×ℂ Icc 0 c, ‖F p w‖ ≤ M p) {ψ : X → ℂ}
    (hint : Integrable (fun p => ‖ψ p‖ * M p) μ)
    (hmeas : ∀ y ∈ Ioo 0 c,
      AEStronglyMeasurable (fun p => ψ p * ∫ x in a..b, F p (x + y * I) * χ x) μ) :
    Tendsto (fun y : ℝ => ∫ p, ψ p * (∫ x in a..b, F p (x + y * I) * χ x) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ p, ψ p * (∫ x in a..b, F p (x + (0:ℝ) * I) * χ x) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => ‖ψ p‖ * M p * (Cχ * |b - a|)) ?_ ?_ (hint.mul_const _) ?_
  · filter_upwards [Ioo_mem_nhdsGT hc] with y hy
    exact hmeas y hy
  · filter_upwards [Ioo_mem_nhdsGT hc] with y hy
    refine Eventually.of_forall fun p => ?_
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← mul_assoc]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hab] at hx
    have hw := mem_rect_line (c := c) ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2.le⟩
    have h1 := hM p _ hw
    rw [norm_mul]
    exact mul_le_mul h1 (hCχ x) (norm_nonneg _) ((norm_nonneg _).trans h1)
  · exact Eventually.of_forall fun p =>
      (B4.tendsto_line_integral hab hc (hF p) hχ).const_mul (ψ p)

/-- **IBP followed by the edge limit, under a parameter integral.** If `G p (k+1)` is a primitive of
`G p k` on every line of height `y ∈ (0, c)`, and `E p` is a function that is continuous up to the edge and agrees with
`G p m` above it (e.g. the edge extension of the iterated primitive), then the weighted pairings of `G p 0`
with `φ` converge, as `y → 0+`, to `(-1)^m` times the weighted pairing of the edge values of `E p` with `φ^(m)`. -/
theorem tendsto_param_ibp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) {G : X → ℕ → ℂ → ℂ} {E : X → ℂ → ℂ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo a b) (m : ℕ)
    (hG : ∀ y ∈ Ioo 0 c, ∀ p k, ∀ x ∈ uIcc a b,
      HasDerivAt (G p (k + 1)) (G p k (x + y * I)) (x + y * I))
    (hc0 : ∀ y ∈ Ioo 0 c, ∀ p, ContinuousOn (fun x : ℝ => G p 0 (x + y * I)) (uIcc a b))
    (hE : ∀ p, ∀ y ∈ Ioo 0 c, ∀ x : ℝ, E p (x + y * I) = G p m (x + y * I))
    (hF : ∀ p, ContinuousOn (E p) (Icc a b ×ℂ Icc 0 c))
    {Cχ : ℝ} (hCχ : ∀ x, ‖((iteratedDeriv m φ x : ℝ) : ℂ)‖ ≤ Cχ) {M : X → ℝ}
    (hM : ∀ p, ∀ w ∈ Icc a b ×ℂ Icc 0 c, ‖E p w‖ ≤ M p) {ψ : X → ℂ}
    (hint : Integrable (fun p => ‖ψ p‖ * M p) μ)
    (hmeas : ∀ y ∈ Ioo 0 c, AEStronglyMeasurable
      (fun p => ψ p * ∫ x in a..b, E p (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ)) μ) :
    Tendsto (fun y : ℝ => ∫ p, ψ p * (∫ x : ℝ, G p 0 (x + y * I) * (φ x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ m * ∫ p, ψ p *
        (∫ x in a..b, E p (x + (0:ℝ) * I) * ((iteratedDeriv m φ x : ℝ) : ℂ)) ∂μ)) := by
  have hχ : Continuous (fun x => ((iteratedDeriv m φ x : ℝ) : ℂ)) :=
    continuous_ofReal.comp (B4.contDiff_iteratedDeriv hφ m).continuous
  have hlim := (tendsto_param_line_integral hab hc hF hχ hCχ hM hint hmeas).const_mul ((-1) ^ m)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hc] with y hy
  rw [param_ibp μ hab (hG y hy) (hc0 y hy) hφ hsupp ψ m]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  have e1 : ∫ x : ℝ, G p m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) =
      ∫ x in a..b, G p m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [B4.iteratedDeriv_eq_zero_of_notMem (fun h => hx (Ioo_subset_Ioc_self (hsupp h))) m,
      ofReal_zero, mul_zero]
  have e2 : ∫ x in a..b, E p (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) =
      ∫ x in a..b, G p m (x + y * I) * ((iteratedDeriv m φ x : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    rw [hE p y hy x]
  rw [e2, e1]

end C4b
end PartC4b

section C4adpart
open Complex Set MeasureTheory Filter Topology
open scoped ContDiff

namespace C4ad

variable {X : Type*}

/-- The edge extension of the `(N+1)`-st explicit iterated primitive with cut height `h`. -/
noncomputable def edgeExt (f : X → ℂ → ℂ) (z : ℂ) (N : ℕ) (h : ℝ) (p : X) (w : ℂ) : ℂ :=
  if 0 < w.im then C4a.iterPrim f z (N + 1) p w
  else C4a.iterPrim f z (N + 1) p (w.re + h * I)
    - I * ∫ t in (0:ℝ)..h, C4a.iterPrim f z N p (w.re + t * I)

/-- **Adapter C4a → C4b.** Under the per-parameter hypotheses of parts 4-6 (uniform geometry), a smooth
test function supported in `(A', B')`, integrability of `‖ψ‖ · K`, and measurability in `p` of the
weighted line integrals, the weighted pairings converge to the weighted edge pairing. -/
theorem tendsto_iterPrim_ibp [MeasurableSpace X] {μ : Measure X}
    {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' c'' : ℝ} {f : X → ℂ → ℂ} {K : X → ℝ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hK : ∀ p, 0 ≤ K p)
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ p, ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N)
    (hc''0 : 0 < c'') (hc'' : c'' < h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo A' B')
    {Cχ : ℝ} (hCχ : ∀ x, ‖((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)‖ ≤ Cχ)
    {ψ : X → ℂ} (hint : Integrable (fun p => ‖ψ p‖ * K p) μ)
    (hmeas : ∀ y ∈ Ioo 0 c'', AEStronglyMeasurable (fun p => ψ p *
      ∫ x in A'..B', edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + y * I)
        * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) μ) :
    Tendsto (fun y : ℝ => ∫ p, ψ p * (∫ x : ℝ, f p (x + y * I) * (φ x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ (N + 1) * ∫ p, ψ p *
        (∫ x in A'..B', edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I)
          * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) ∂μ)) := by
  have hz0 : (x₀ : ℂ) + c' * I ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) :=
    C4a3.mem_rect (hx₀ 0) ⟨hc'0, hc' 0⟩
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hab : A' ≤ B' := hx₀'.1.trans hx₀'.2
  have hxR : ∀ x ∈ uIcc A' B', x ∈ Ioo (A 0) (B 0) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact ⟨(hAm (Nat.zero_le N)).trans_lt (hA'.trans_le hx.1),
      (hx.2.trans_lt hB').trans_le (hBm (Nat.zero_le N))⟩
  have hyc : ∀ y ∈ Ioo 0 c'', y < c 0 := fun y hy =>
    ((hy.2.trans hc'').trans hh).trans_le (hcm (Nat.zero_le N))
  have hsubR : Icc A' B' ×ℂ Icc 0 c'' ⊆ Ioo (A N) (B N) ×ℂ Ico 0 h := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨hA'.trans_le hw.1.1, hw.1.2.trans_lt hB'⟩, ⟨hw.2.1, hw.2.2.trans_lt hc''⟩⟩
  have hsubR' : Icc A' B' ×ℂ Icc 0 c'' ⊆ Icc A' B' ×ℂ Ico 0 h := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨hw.1, ⟨hw.2.1, hw.2.2.trans_lt hc''⟩⟩
  have hG : ∀ y ∈ Ioo 0 c'', ∀ (p : X) (k : ℕ), ∀ x ∈ uIcc A' B',
      HasDerivAt (C4a.iterPrim f ((x₀ : ℂ) + c' * I) (k + 1) p)
        (C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I)) (x + y * I) :=
    fun y hy p k x hx => (C4a4.iterPrim_hasDerivAt_open (hf p) hz0 k).2 _
      (C4a3.mem_rect (hxR x hx) ⟨hy.1, hyc y hy⟩)
  have hc0 : ∀ y ∈ Ioo 0 c'', ∀ p, ContinuousOn
      (fun x : ℝ => C4a.iterPrim f ((x₀ : ℂ) + c' * I) 0 p (x + y * I)) (uIcc A' B') :=
    fun y hy p => (hf p).continuousOn.comp (by fun_prop)
      (fun x hx => C4a3.mem_rect (hxR x hx) ⟨hy.1, hyc y hy⟩)
  have hE : ∀ p, ∀ y ∈ Ioo 0 c'', ∀ x : ℝ, edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + y * I)
      = C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) p (x + y * I) := by
    intro p y hy x
    have hpos : 0 < ((x : ℂ) + y * I).im := by simpa using hy.1
    unfold edgeExt
    rw [if_pos hpos]
  have hF : ∀ p, ContinuousOn (edgeExt f ((x₀ : ℂ) + c' * I) N h p) (Icc A' B' ×ℂ Icc 0 c'') :=
    fun p => (C4a5.iterPrim_edge_continuousOn p hA hB hc hc'0 hc' hx₀ hα hαN (hK p) (hf p) (hb p)
      ⟨hc''0.trans hc'', hh⟩).mono hsubR
  obtain ⟨Γ, hM⟩ : ∃ Γ : ℝ, ∀ p, ∀ w ∈ Icc A' B' ×ℂ Icc 0 c'',
      ‖edgeExt f ((x₀ : ℂ) + c' * I) N h p w‖ ≤ K p * Γ :=
    ⟨_, fun p w hw => (C4a6.iterPrim_edge_bound p hA hB hc hc'0 hc' hx₀ hα hαN0 hαN (hK p) (hf p)
      (hb p) hA' hB' hx₀' hch hh w (hsubR' hw)).trans_eq (mul_assoc _ _ _)⟩
  have hint' : Integrable (fun p => ‖ψ p‖ * (K p * Γ)) μ :=
    (hint.mul_const Γ).congr (Filter.Eventually.of_forall fun p => mul_assoc _ _ _)
  exact C4b.tendsto_param_ibp (G := fun p k => C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p)
    (E := edgeExt f ((x₀ : ℂ) + c' * I) N h) (M := fun p => K p * Γ)
    hab hc''0 hφ hsupp (N + 1) hG hc0 hE hF hCχ hM hint' hmeas

end C4ad
end C4adpart






section C4mpart
open Complex Set MeasureTheory Filter Topology Function

namespace C4m

variable {X : Type*} [MeasurableSpace X]

lemma mem_line {s t : Set ℝ} {x y : ℝ} (hx : x ∈ s) (hy : y ∈ t) :
    (x : ℂ) + y * I ∈ s ×ℂ t := by
  rw [mem_reProdIm]
  simpa using And.intro hx hy

/-- **Line integrals of a jointly measurable integrand are measurable in the parameter.** -/
theorem stronglyMeasurable_line_integral {F : X × ℂ → ℂ} (hF : StronglyMeasurable F)
    {χ : ℝ → ℂ} (hχ : Measurable χ) (a b y : ℝ) :
    StronglyMeasurable (fun p => ∫ x in a..b, F (p, x + y * I) * χ x) := by
  have hm : Measurable fun q : X × ℝ => (q.1, (q.2 : ℂ) + y * I) :=
    measurable_fst.prodMk ((Complex.measurable_ofReal.comp measurable_snd).add_const _)
  have hG : StronglyMeasurable (fun q : X × ℝ => F (q.1, (q.2 : ℂ) + y * I) * χ q.2) :=
    (hF.comp_measurable hm).mul (hχ.comp measurable_snd).stronglyMeasurable
  have h1 := hG.integral_prod_right' (ν := volume.restrict (Ioc a b))
  have h2 := hG.integral_prod_right' (ν := volume.restrict (Ioc b a))
  exact h1.sub h2

/-- **Measurability of the line integrals of the explicit iterated primitive.** If `f` is jointly
strongly measurable and every `f p` is holomorphic on the open rectangle `(A0, B0) ×ℂ (0, c0)`, then for
every height `y ∈ (0, c0)`, every closed segment `[A', B'] ⊂ (A0, B0)` containing `Re z` with `z = x₀ + i c'`,
`0 < c' < c0`, and every step `k`, the line integral against a measurable `χ` is strongly measurable in `p`. -/
theorem stronglyMeasurable_iterPrim_line {A0 B0 c0 c' x₀ A' B' y : ℝ} {f : X → ℂ → ℂ}
    (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo A0 B0 ×ℂ Ioo 0 c0))
    (hc'0 : 0 < c') (hc'c : c' < c0) (hA' : A0 < A') (hB' : B' < B0) (hx₀' : x₀ ∈ Icc A' B')
    (hy : 0 < y) (hyc : y < c0) {χ : ℝ → ℂ} (hχ : Measurable χ) (k : ℕ) :
    StronglyMeasurable (fun p =>
      ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I) * χ x) := by
  have hab : A' ≤ B' := hx₀'.1.trans hx₀'.2
  have hlohi : min y c' ≤ max y c' := min_le_max
  have hsub : Icc A' B' ×ℂ Icc (min y c') (max y c') ⊆ Ioo A0 B0 ×ℂ Ioo 0 c0 := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨hA'.trans_le hw.1.1, hw.1.2.trans_lt hB'⟩,
      ⟨(lt_min hy hc'0).trans_le hw.2.1, hw.2.2.trans_lt (max_lt hyc hc'c)⟩⟩
  have hz : (x₀ : ℂ) + c' * I ∈ Icc A' B' ×ℂ Icc (min y c') (max y c') :=
    mem_line hx₀' ⟨min_le_right _ _, le_max_right _ _⟩
  have hcont : ∀ p, ContinuousOn (f p) (Icc A' B' ×ℂ Icc (min y c') (max y c')) :=
    fun p => (hf p).continuousOn.mono hsub
  obtain ⟨F, hF, hFeq⟩ := C4a4.iterPrim_measurable_on_rect hab hlohi hfm hcont hz k
  have e : (fun p => ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I) * χ x) =
      fun p => ∫ x in A'..B', F (p, x + y * I) * χ x := by
    funext p
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [hFeq p _ (mem_line hx ⟨min_le_left _ _, le_max_left _ _⟩)]
  rw [e]
  exact stronglyMeasurable_line_integral hF hχ A' B' y

/-- **The measurability hypothesis of the parametric DCT step**, for every height in `(0, c'')`
with `c'' ≤ c0`, given an a.e.-strongly measurable weight `ψ`. -/
theorem aestronglyMeasurable_weighted {μ : Measure X} {A0 B0 c0 c' c'' x₀ A' B' : ℝ}
    {f : X → ℂ → ℂ} (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo A0 B0 ×ℂ Ioo 0 c0))
    (hc'0 : 0 < c') (hc'c : c' < c0) (hA' : A0 < A') (hB' : B' < B0) (hx₀' : x₀ ∈ Icc A' B')
    (hc'' : c'' ≤ c0) {χ : ℝ → ℂ} (hχ : Measurable χ) {ψ : X → ℂ}
    (hψ : AEStronglyMeasurable ψ μ) (k : ℕ) :
    ∀ y ∈ Ioo 0 c'', AEStronglyMeasurable (fun p => ψ p *
      ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I) * χ x) μ :=
  fun y hy => hψ.mul (stronglyMeasurable_iterPrim_line hfm hf hc'0 hc'c hA' hB' hx₀' hy.1
    (hy.2.trans_le hc'') hχ k).aestronglyMeasurable

end C4m
end C4mpart


section C4admpart
open Complex Set MeasureTheory Filter Topology Function
open scoped ContDiff

namespace C4adm

variable {X : Type*}

/-- **Adapter without the measurability hypothesis.** -/
theorem tendsto_iterPrim_ibp [MeasurableSpace X] {μ : Measure X}
    {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' c'' : ℝ} {f : X → ℂ → ℂ} {K : X → ℝ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hK : ∀ p, 0 ≤ K p)
    (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ p, ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N)
    (hc''0 : 0 < c'') (hc'' : c'' < h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo A' B')
    {Cχ : ℝ} (hCχ : ∀ x, ‖((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)‖ ≤ Cχ)
    {ψ : X → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hint : Integrable (fun p => ‖ψ p‖ * K p) μ) :
    Tendsto (fun y : ℝ => ∫ p, ψ p * (∫ x : ℝ, f p (x + y * I) * (φ x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ (N + 1) * ∫ p, ψ p *
        (∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I)
          * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) ∂μ)) := by
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hA0 : A 0 < A' := (hAm (Nat.zero_le N)).trans_lt hA'
  have hB0 : B' < B 0 := hB'.trans_le (hBm (Nat.zero_le N))
  have hc0 : c'' ≤ c 0 := ((hc''.trans hh).trans_le (hcm (Nat.zero_le N))).le
  have hχ : Measurable (fun x => ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) :=
    (continuous_ofReal.comp (B4.contDiff_iteratedDeriv hφ (N + 1)).continuous).measurable
  have hmeas0 := C4m.aestronglyMeasurable_weighted (μ := μ) hfm hf hc'0 (hc' 0) hA0 hB0 hx₀' hc0
    hχ hψ (N + 1)
  refine C4ad.tendsto_iterPrim_ibp hA hB hc hc'0 hc' hx₀ hα hαN0 hαN hK hf hb hA' hB' hx₀' hch hh
    hc''0 hc'' hφ hsupp hCχ hint ?_
  intro y hy
  have e : (fun p => ψ p * ∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + y * I)
        * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) =
      fun p => ψ p * ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) p (x + y * I)
        * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ) := by
    funext p
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hpos : 0 < ((x : ℂ) + y * I).im := by simpa using hy.1
    beta_reduce
    unfold C4ad.edgeExt
    rw [if_pos hpos]
  rw [e]
  exact hmeas0 y hy

end C4adm
end C4admpart


section C4ampart
open Complex Set MeasureTheory Filter Topology Function
open scoped ContDiff

namespace C4am

variable {X : Type*}

/-- Every derivative of a smooth function supported in `(a, b)` is bounded (copied unchanged from C4ad2). -/
theorem exists_bound_iteratedDeriv {a b : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ Ioo a b) (m : ℕ) :
    ∃ C : ℝ, ∀ x, ‖((iteratedDeriv m φ x : ℝ) : ℂ)‖ ≤ C := by
  have hcs : HasCompactSupport (iteratedDeriv m φ) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
      ((B4.tsupport_iteratedDeriv_subset m).trans (hsupp.trans Ioo_subset_Icc_self))
  obtain ⟨C, hC⟩ := (B4.contDiff_iteratedDeriv hφ m).continuous.bounded_above_of_compact_support hcs
  exact ⟨C, fun x => by simpa [Complex.norm_real] using hC x⟩

/-- **Merged adapter**: `C4adm.tendsto_iterPrim_ibp` with neither the sup bound `hCχ` nor a measurability
hypothesis in `p`. -/
theorem tendsto_iterPrim_ibp [MeasurableSpace X] {μ : Measure X}
    {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' c'' : ℝ} {f : X → ℂ → ℂ} {K : X → ℝ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hK : ∀ p, 0 ≤ K p)
    (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ p, ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N)
    (hc''0 : 0 < c'') (hc'' : c'' < h)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo A' B')
    {ψ : X → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hint : Integrable (fun p => ‖ψ p‖ * K p) μ) :
    Tendsto (fun y : ℝ => ∫ p, ψ p * (∫ x : ℝ, f p (x + y * I) * (φ x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ (N + 1) * ∫ p, ψ p *
        (∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I)
          * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) ∂μ)) := by
  obtain ⟨Cχ, hCχ⟩ := exists_bound_iteratedDeriv hφ hsupp (N + 1)
  exact C4adm.tendsto_iterPrim_ibp hA hB hc hc'0 hc' hx₀ hα hαN0 hαN hK hfm hf hb hA' hB' hx₀' hch hh
    hc''0 hc'' hφ hsupp hCχ hψ hint

end C4am
end C4ampart

end C4c17_partB

section C4c17part
open Complex Set MeasureTheory Filter Topology Function
open scoped ContDiff

namespace C4c17

/-- The real-line edge value of C4am's edge extension, read at the clamp of `x` into `[A', B']`. -/
noncomputable def edgeVal {X : Type*} (f : X → ℂ → ℂ) (z : ℂ) (N : ℕ) (h : ℝ) {A' B' : ℝ} (hab : A' ≤ B')
    (p : X) (x : ℝ) : ℂ :=
  C4ad.edgeExt f z N h p (((projIcc A' B' hab x : ℝ) : ℂ) + ((0:ℝ) : ℂ) * I)

lemma edgeVal_eq {X : Type*} (f : X → ℂ → ℂ) (z : ℂ) (N : ℕ) (h : ℝ) {A' B' : ℝ} (hab : A' ≤ B')
    (p : X) {x : ℝ} (hx : x ∈ Icc A' B') :
    edgeVal f z N h hab p x = C4ad.edgeExt f z N h p ((x : ℂ) + ((0:ℝ) : ℂ) * I) := by
  simp only [edgeVal, projIcc_of_mem hab hx]

/-- **Joint measurability of the clamped edge value**, as a pointwise limit of the jointly measurable
versions of the `(N+1)`-st primitive at heights `c''/(n+2) → 0+` (continuity up to the edge, C4a5). -/
theorem stronglyMeasurable_edgeVal {X : Type*} [MeasurableSpace X]
    {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' c'' : ℝ} {f : X → ℂ → ℂ} {K : X → ℝ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN : α₀ - (N : ℝ) < 1)
    (hK : ∀ p, 0 ≤ K p)
    (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ p, ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hh : h < c N)
    (hc''0 : 0 < c'') (hc'' : c'' < h) :
    StronglyMeasurable (fun q : X × ℝ =>
      edgeVal f ((x₀ : ℂ) + c' * I) N h (hx₀'.1.trans hx₀'.2) q.1 q.2) := by
  have hab : A' ≤ B' := hx₀'.1.trans hx₀'.2
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hA0 : A 0 < A' := (hAm (Nat.zero_le N)).trans_lt hA'
  have hB0 : B' < B 0 := hB'.trans_le (hBm (Nat.zero_le N))
  have hc''c0 : c'' < c 0 := (hc''.trans hh).trans_le (hcm (Nat.zero_le N))
  set y : ℕ → ℝ := fun n => c'' / ((n : ℝ) + 2) with hy_def
  have hy0 : ∀ n, 0 < y n := fun n => div_pos hc''0 (by positivity)
  have hyc : ∀ n, y n < c'' := fun n => by
    simp only [hy_def]
    rw [div_lt_iff₀ (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hylim : Tendsto y atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- jointly measurable versions on the rectangles `[A', B'] × [min (y n) c', max (y n) c']`
  have hex : ∀ n, ∃ F : X × ℂ → ℂ, StronglyMeasurable F ∧
      ∀ a, ∀ w ∈ Icc A' B' ×ℂ Icc (min (y n) c') (max (y n) c'),
        F (a, w) = C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) a w := by
    intro n
    have hsub : Icc A' B' ×ℂ Icc (min (y n) c') (max (y n) c') ⊆ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) := by
      intro w hw
      rw [mem_reProdIm] at hw ⊢
      exact ⟨⟨hA0.trans_le hw.1.1, hw.1.2.trans_lt hB0⟩,
        ⟨(lt_min (hy0 n) hc'0).trans_le hw.2.1,
          hw.2.2.trans_lt (max_lt ((hyc n).trans hc''c0) (hc' 0))⟩⟩
    exact C4a4.iterPrim_measurable_on_rect hab min_le_max hfm (fun p => (hf p).continuousOn.mono hsub)
      (C4m.mem_line hx₀' ⟨min_le_right _ _, le_max_right _ _⟩) (N + 1)
  choose F hFm hFeq using hex
  set P : ℝ → ℝ := fun x => (projIcc A' B' hab x : ℝ) with hP_def
  have hPm : Measurable P := (continuous_subtype_val.comp continuous_projIcc).measurable
  have hPmem : ∀ x, P x ∈ Icc A' B' := fun x => (projIcc A' B' hab x).2
  have hGm : ∀ n, StronglyMeasurable (fun q : X × ℝ => F n (q.1, (P q.2 : ℂ) + (y n : ℂ) * I)) :=
    fun n => (hFm n).comp_measurable (measurable_fst.prodMk
      ((Complex.measurable_ofReal.comp (hPm.comp measurable_snd)).add_const _))
  -- continuity of the edge extension on the closed strip
  have hsubR : Icc A' B' ×ℂ Icc 0 c'' ⊆ Ioo (A N) (B N) ×ℂ Ico 0 h := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨hA'.trans_le hw.1.1, hw.1.2.trans_lt hB'⟩, ⟨hw.2.1, hw.2.2.trans_lt hc''⟩⟩
  have hFc : ∀ p, ContinuousOn (C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p) (Icc A' B' ×ℂ Icc 0 c'') :=
    fun p => (C4a5.iterPrim_edge_continuousOn p hA hB hc hc'0 hc' hx₀ hα hαN (hK p) (hf p) (hb p)
      ⟨hc''0.trans hc'', hh⟩).mono hsubR
  refine stronglyMeasurable_of_tendsto atTop hGm (tendsto_pi_nhds.2 fun q => ?_)
  have hmem : ∀ n, (P q.2 : ℂ) + (y n : ℂ) * I ∈ Icc A' B' ×ℂ Icc 0 c'' :=
    fun n => C4m.mem_line (hPmem q.2) ⟨(hy0 n).le, (hyc n).le⟩
  have hmem0 : (P q.2 : ℂ) + ((0:ℝ) : ℂ) * I ∈ Icc A' B' ×ℂ Icc 0 c'' :=
    C4m.mem_line (hPmem q.2) ⟨le_refl 0, hc''0.le⟩
  have hw : Tendsto (fun n => (P q.2 : ℂ) + (y n : ℂ) * I) atTop
      (𝓝[Icc A' B' ×ℂ Icc 0 c''] ((P q.2 : ℂ) + ((0:ℝ) : ℂ) * I)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.add
      ((Complex.continuous_ofReal.tendsto 0 |>.comp hylim).mul_const I), Eventually.of_forall hmem⟩
  have hlim := ((hFc q.1) _ hmem0).tendsto.comp hw
  refine hlim.congr fun n => ?_
  have hpos : 0 < ((P q.2 : ℂ) + (y n : ℂ) * I).im := by simpa using hy0 n
  have hrect : (P q.2 : ℂ) + (y n : ℂ) * I ∈ Icc A' B' ×ℂ Icc (min (y n) c') (max (y n) c') :=
    C4m.mem_line (hPmem q.2) ⟨min_le_left _ _, le_max_left _ _⟩
  simp only [Function.comp, C4ad.edgeExt, if_pos hpos]
  exact (hFeq n q.1 _ hrect).symm

/-- **C4c16 for C4am's edge value.** Under C4am's hypotheses, `K` locally integrable, and the boundary
pairing identity (the C4am limit is `0` for all tensor tests), for a.e. `p` the edge value of the
`(N+1)`-st primitive is a polynomial of degree `≤ N` on `(A', B')`. -/
theorem ae_exists_poly_edge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ]
    {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' : ℝ} {f : E → ℂ → ℂ} {K : E → ℝ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hK : ∀ p, 0 ≤ K p) (hKl : LocallyIntegrable K μ)
    (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ p, ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N)
    (hpair : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo A' B' →
      ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ p, ((g p : ℝ) : ℂ) * (∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I)
          * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) ∂μ = 0) :
    ∀ᵐ p ∂μ, ∃ a : Fin (N + 1) → ℂ, ∀ x ∈ Ioo A' B',
      C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I) = ∑ i, a i * (x : ℂ) ^ (i : ℕ) := by
  have hab : A' ≤ B' := hx₀'.1.trans hx₀'.2
  have hh0 : 0 < h := hc'0.trans_le hch
  have hc''0 : 0 < h / 2 := half_pos hh0
  have hc'' : h / 2 < h := half_lt_self hh0
  have hsubR : Icc A' B' ×ℂ Icc 0 (h / 2) ⊆ Ioo (A N) (B N) ×ℂ Ico 0 h := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨hA'.trans_le hw.1.1, hw.1.2.trans_lt hB'⟩, ⟨hw.2.1, hw.2.2.trans_lt hc''⟩⟩
  have hFc : ∀ p, ContinuousOn (C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p) (Icc A' B' ×ℂ Icc 0 (h / 2)) :=
    fun p => (C4a5.iterPrim_edge_continuousOn p hA hB hc hc'0 hc' hx₀ hα hαN (hK p) (hf p) (hb p)
      ⟨hh0, hh⟩).mono hsubR
  have hPmem : ∀ x, ((projIcc A' B' hab x : ℝ) : ℂ) + ((0:ℝ) : ℂ) * I ∈ Icc A' B' ×ℂ Icc 0 (h / 2) :=
    fun x => C4m.mem_line (projIcc A' B' hab x).2 ⟨le_refl 0, hc''0.le⟩
  have hcont : ∀ p, ContinuousOn (edgeVal f ((x₀ : ℂ) + c' * I) N h hab p) (Icc A' B') := fun p =>
    ((hFc p).comp_continuous (by fun_prop) hPmem).continuousOn
  obtain ⟨Γ, hM⟩ : ∃ Γ : ℝ, ∀ p, ∀ w ∈ Icc A' B' ×ℂ Ico 0 h,
      ‖C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p w‖ ≤ K p * Γ :=
    ⟨_, fun p w hw => (C4a6.iterPrim_edge_bound p hA hB hc hc'0 hc' hx₀ hα hαN0 hαN (hK p) (hf p)
      (hb p) hA' hB' hx₀' hch hh w hw).trans_eq (mul_assoc _ _ _)⟩
  have hbd : ∀ p, ∀ x ∈ Icc A' B', ‖edgeVal f ((x₀ : ℂ) + c' * I) N h hab p x‖ ≤ K p * Γ :=
    fun p x _ => hM p _ (C4m.mem_line (projIcc A' B' hab x).2 ⟨le_refl 0, hh0⟩)
  have hKΓ : LocallyIntegrable (fun p => K p * Γ) μ := by
    have hfun : (fun p => K p * Γ) = Γ • K := by
      funext p
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact hKl.smul Γ
  have hm := stronglyMeasurable_edgeVal hA hB hc hc'0 hc' hx₀ hα hαN hK hfm hf hb hA' hB' hx₀' hh hc''0 hc''
  have hpair' : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo A' B' →
      ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ p, ((g p : ℝ) : ℂ) * (∫ x in A'..B', edgeVal f ((x₀ : ℂ) + c' * I) N h hab p x
          * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) ∂μ = 0 := by
    intro φ hφ hsupp g hg hgs
    have hrw : ∀ p, (∫ x in A'..B', edgeVal f ((x₀ : ℂ) + c' * I) N h hab p x
          * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ))
        = ∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I)
          * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ) := fun p =>
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le hab] at hx
        simp only [edgeVal_eq f _ N h hab p hx]
    simp only [hrw]
    exact hpair φ hφ hsupp g hg hgs
  filter_upwards [C4c16.ae_exists_poly_of_interval_pairing hab hcont hm hbd hKΓ (N + 1) hpair']
    with p ⟨a, ha⟩
  exact ⟨a, fun x hx => (edgeVal_eq f _ N h hab p (Ioo_subset_Icc_self hx)).symm.trans (ha x hx)⟩

end C4c17
end C4c17part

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

section C4dpart
open Complex Set MeasureTheory Filter Topology Function Polynomial
open scoped ContDiff

namespace C4d

/-- **Step (v): polynomial edge value forces `f p = 0`.** Under C4c17's hypotheses (C4am's geometry, `K` locally
integrable, interval edge pairing = 0 for all tensor tests), for a.e. `p` the function `f p` vanishes on
`(A', B') × (0, h)` (C4c17.ae_exists_poly_edge + B4.zero_of_edge_poly with the chain `G k = iterPrim k`). -/
theorem ae_eq_zero_on_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ]
    {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' : ℝ} {f : E → ℂ → ℂ} {K : E → ℝ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hK : ∀ p, 0 ≤ K p) (hKl : LocallyIntegrable K μ)
    (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ p, ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N)
    (hpair : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo A' B' →
      ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ p, ((g p : ℝ) : ℂ) * (∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I)
          * ((iteratedDeriv (N + 1) φ x : ℝ) : ℂ)) ∂μ = 0) :
    ∀ᵐ p ∂μ, ∀ w ∈ Ioo A' B' ×ℂ Ioo 0 h, f p w = 0 := by
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hA0 : A 0 < A' := (hAm (Nat.zero_le N)).trans_lt hA'
  have hB0 : B' < B 0 := hB'.trans_le (hBm (Nat.zero_le N))
  have hh0 : 0 < h := hc'0.trans_le hch
  have hhc0 : h < c 0 := hh.trans_le (hcm (Nat.zero_le N))
  have hz0 : (x₀ : ℂ) + c' * I ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) :=
    C4m.mem_line (hx₀ 0) ⟨hc'0, hc' 0⟩
  have hsubU : Ioo A' B' ×ℂ Ioo 0 h ⊆ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨hA0.trans hw.1.1, hw.1.2.trans hB0⟩, ⟨hw.2.1, hw.2.2.trans hhc0⟩⟩
  have hsubR : Ioo A' B' ×ℂ Ico 0 h ⊆ Ioo (A N) (B N) ×ℂ Ico 0 h := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨hA'.trans hw.1.1, hw.1.2.trans hB'⟩, hw.2⟩
  filter_upwards [C4c17.ae_exists_poly_edge hA hB hc hc'0 hc' hx₀ hα hαN0 hαN hK hKl hfm hf hb hA' hB' hx₀'
    hch hh hpair] with p ⟨a, ha⟩
  intro w hw
  have key := B4.zero_of_edge_poly (a := A') (b := B') (c := h) (N := N)
    (G := fun k => C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p)
    (F := C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p)
    (P := ∑ i : Fin (N + 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) hh0
    (by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le (a i) (i : ℕ)).trans (Nat.lt_succ_iff.mp i.2))
    (fun k w hw => (C4a4.iterPrim_hasDerivAt_open (hf p) hz0 k).2 w (hsubU hw))
    ((C4a5.iterPrim_edge_continuousOn p hA hB hc hc'0 hc' hx₀ hα hαN (hK p) (hf p) (hb p)
      ⟨hh0, hh⟩).mono hsubR)
    (fun w hw => by
      have hpos : 0 < w.im := by
        rw [mem_reProdIm] at hw
        exact hw.2.1
      simp only [C4ad.edgeExt, if_pos hpos])
    (fun x hx => by
      have hx' : ((x : ℝ) : ℂ) = (x : ℂ) + ((0:ℝ) : ℂ) * I := by simp
      rw [hx', ha x hx, Polynomial.eval_finset_sum]
      simp)
    w hw
  simpa [C4a.iterPrim] using key

end C4d
end C4dpart


namespace C4e29

open Set

/-- A function `ℝ → ℂ` that is continuous on an open interval around every point is continuous. -/
theorem continuous_of_local {g : ℝ → ℂ}
    (h : ∀ u : ℝ, ∃ A B : ℝ, u ∈ Ioo A B ∧ ContinuousOn g (Ioo A B)) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨A, B, hu, hg⟩ := h u
  exact hg.continuousAt (Ioo_mem_nhds hu.1 hu.2)

/-- **Local edge pieces give a continuous slice.** If around every real point `u` there is an interval `(A, B)` and a
function `F`, continuous on `(A, B) × [0, c)`, whose real-edge values agree with `g` on `(A, B)`, then `g` is
continuous on `ℝ`. -/
theorem continuous_of_local_edge {c : ℝ} (hc : 0 < c) {g : ℝ → ℂ}
    (h : ∀ u : ℝ, ∃ A B : ℝ, ∃ F : ℂ → ℂ, u ∈ Ioo A B ∧
      ContinuousOn F (Ioo A B ×ℂ Ico 0 c) ∧ ∀ x ∈ Ioo A B, g x = F x) :
    Continuous g := by
  refine continuous_of_local fun u => ?_
  obtain ⟨A, B, F, hu, hF, hgF⟩ := h u
  refine ⟨A, B, hu, ?_⟩
  have hmap : MapsTo (fun x : ℝ => (x : ℂ)) (Ioo A B) (Ioo A B ×ℂ Ico 0 c) := by
    intro x hx
    rw [Complex.mem_reProdIm]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hx, le_refl 0, hc⟩
  exact (hF.comp Complex.continuous_ofReal.continuousOn hmap).congr fun x hx => hgF x hx

end C4e29

section C4e30part
open Complex Set

namespace C4e30

/-- **Global edge slice is continuous.** For a fixed parameter `p`, if `f p` is holomorphic on every box
`(-R, R) × (0, c₀)` with a bound `‖f p w‖ ≤ K_R · (Im w)^(-α₀)` there, then for any base `x₀ + c' i` with
`0 < c' ≤ h < c₀` the real-edge slice `u ↦ edgeExt f (x₀ + c' i) N h p u` is continuous on `ℝ`. -/
theorem edgeExt_slice_continuous {X : Type*} {N : ℕ} {c₀ c' x₀ α₀ h : ℝ} {f : X → ℂ → ℂ} (p : X)
    (hc'0 : 0 < c') (hc'h : c' ≤ h) (hhc : h < c₀)
    (hα : ∀ k < N, 1 < α₀ - k) (hαN : α₀ - (N : ℝ) < 1)
    (hf : ∀ R : ℝ, DifferentiableOn ℂ (f p) (Ioo (-R) R ×ℂ Ioo 0 c₀))
    (hb : ∀ R : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ Ioo (-R) R ×ℂ Ioo 0 c₀, ‖f p w‖ ≤ K * w.im ^ (-α₀)) :
    Continuous (fun u : ℝ => C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (u : ℂ)) := by
  have hh0 : 0 < h := hc'0.trans_le hc'h
  apply C4e29.continuous_of_local_edge (c := h) hh0
  intro u
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = |u| + |x₀| + 2 := ⟨_, rfl⟩
  obtain ⟨K0, hK0, hbR⟩ := hb R
  have hu1 := neg_abs_le u
  have hu2 := le_abs_self u
  have hx1 := neg_abs_le x₀
  have hx2 := le_abs_self x₀
  have hinv : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  have hA : ∀ k : ℕ, -R + 1 - 1 / ((k : ℝ) + 1) < -R + 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 1 / ((k : ℝ) + 1 + 1) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    push_cast
    linarith
  have hB : ∀ k : ℕ, R - 1 + 1 / (((k + 1 : ℕ) : ℝ) + 1) < R - 1 + 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 1 / ((k : ℝ) + 1 + 1) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    push_cast
    linarith
  have hcpos : 0 < c₀ - h := by linarith
  have hc : ∀ k : ℕ, h + (c₀ - h) / (((k + 1 : ℕ) : ℝ) + 2) < h + (c₀ - h) / ((k : ℝ) + 2) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (c₀ - h) / ((k : ℝ) + 1 + 2) < (c₀ - h) / ((k : ℝ) + 2) :=
      div_lt_div_of_pos_left hcpos (by positivity) (by linarith)
    push_cast
    linarith
  have hc' : ∀ k : ℕ, c' < h + (c₀ - h) / ((k : ℝ) + 2) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 0 < (c₀ - h) / ((k : ℝ) + 2) := div_pos hcpos (by positivity)
    linarith
  have hx₀ : ∀ k : ℕ, x₀ ∈ Ioo (-R + 1 - 1 / ((k : ℝ) + 1)) (R - 1 + 1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨h1, _⟩ := hinv k
    exact ⟨by linarith, by linarith⟩
  have hsub : Ioo (-R + 1 - 1 / (((0 : ℕ) : ℝ) + 1)) (R - 1 + 1 / (((0 : ℕ) : ℝ) + 1)) ×ℂ
      Ioo 0 (h + (c₀ - h) / (((0 : ℕ) : ℝ) + 2)) ⊆ Ioo (-R) R ×ℂ Ioo 0 c₀ := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hw
    norm_num at h1 h2 h4
    exact ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩
  obtain ⟨hN1, _⟩ := hinv N
  refine ⟨-R + 1 - 1 / ((N : ℝ) + 1), R - 1 + 1 / ((N : ℝ) + 1),
    C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p, ⟨by linarith, by linarith⟩, ?_, fun x _ => rfl⟩
  have hNc : h < h + (c₀ - h) / ((N : ℝ) + 2) := by
    have hk : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have : 0 < (c₀ - h) / ((N : ℝ) + 2) := div_pos hcpos (by positivity)
    linarith
  exact C4a5.iterPrim_edge_continuousOn (N := N)
    (A := fun k : ℕ => -R + 1 - 1 / ((k : ℝ) + 1)) (B := fun k : ℕ => R - 1 + 1 / ((k : ℝ) + 1))
    (c := fun k : ℕ => h + (c₀ - h) / ((k : ℝ) + 2)) (c' := c') (x₀ := x₀) (α₀ := α₀) (h := h)
    (K := fun _ => K0) p hA hB hc hc'0 hc' hx₀ hα hαN hK0 ((hf R).mono hsub)
    (fun w hw => hbR w (hsub hw)) ⟨hh0, hNc⟩

end C4e30
end C4e30part

open MeasureTheory Set Filter
open scoped ContDiff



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

section C4e31part
open Complex Set MeasureTheory Filter Topology Function

namespace C4e31

/-- **Edge extension is continuous on every box.** For a fixed parameter `p`, under the hypotheses of
`C4e30.edgeExt_slice_continuous`, the edge extension `edgeExt f (x₀ + c' i) N h p` is continuous on
`(-R₀, R₀) × [0, h)` for every `R₀`. -/
theorem edgeExt_continuousOn_box {X : Type*} {N : ℕ} {c₀ c' x₀ α₀ h : ℝ} {f : X → ℂ → ℂ} (p : X)
    (hc'0 : 0 < c') (hc'h : c' ≤ h) (hhc : h < c₀)
    (hα : ∀ k < N, 1 < α₀ - k) (hαN : α₀ - (N : ℝ) < 1)
    (hf : ∀ R : ℝ, DifferentiableOn ℂ (f p) (Ioo (-R) R ×ℂ Ioo 0 c₀))
    (hb : ∀ R : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ Ioo (-R) R ×ℂ Ioo 0 c₀, ‖f p w‖ ≤ K * w.im ^ (-α₀))
    (R₀ : ℝ) :
    ContinuousOn (C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p) (Ioo (-R₀) R₀ ×ℂ Ico 0 h) := by
  have hh0 : 0 < h := hc'0.trans_le hc'h
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = |R₀| + |x₀| + 2 := ⟨_, rfl⟩
  obtain ⟨K0, hK0, hbR⟩ := hb R
  have hr1 := neg_abs_le R₀
  have hr2 := le_abs_self R₀
  have hx1 := neg_abs_le x₀
  have hx2 := le_abs_self x₀
  have hinv : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  have hA : ∀ k : ℕ, -R + 1 - 1 / ((k : ℝ) + 1) < -R + 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 1 / ((k : ℝ) + 1 + 1) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    push_cast
    linarith
  have hB : ∀ k : ℕ, R - 1 + 1 / (((k + 1 : ℕ) : ℝ) + 1) < R - 1 + 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 1 / ((k : ℝ) + 1 + 1) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    push_cast
    linarith
  have hcpos : 0 < c₀ - h := by linarith
  have hc : ∀ k : ℕ, h + (c₀ - h) / (((k + 1 : ℕ) : ℝ) + 2) < h + (c₀ - h) / ((k : ℝ) + 2) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (c₀ - h) / ((k : ℝ) + 1 + 2) < (c₀ - h) / ((k : ℝ) + 2) :=
      div_lt_div_of_pos_left hcpos (by positivity) (by linarith)
    push_cast
    linarith
  have hc' : ∀ k : ℕ, c' < h + (c₀ - h) / ((k : ℝ) + 2) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 0 < (c₀ - h) / ((k : ℝ) + 2) := div_pos hcpos (by positivity)
    linarith
  have hx₀ : ∀ k : ℕ, x₀ ∈ Ioo (-R + 1 - 1 / ((k : ℝ) + 1)) (R - 1 + 1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨h1, _⟩ := hinv k
    exact ⟨by linarith, by linarith⟩
  have hsub : Ioo (-R + 1 - 1 / (((0 : ℕ) : ℝ) + 1)) (R - 1 + 1 / (((0 : ℕ) : ℝ) + 1)) ×ℂ
      Ioo 0 (h + (c₀ - h) / (((0 : ℕ) : ℝ) + 2)) ⊆ Ioo (-R) R ×ℂ Ioo 0 c₀ := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hw
    norm_num at h1 h2 h4
    exact ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩
  obtain ⟨hN1, hN2⟩ := hinv N
  have hNc : h < h + (c₀ - h) / ((N : ℝ) + 2) := by
    have hk : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have : 0 < (c₀ - h) / ((N : ℝ) + 2) := div_pos hcpos (by positivity)
    linarith
  have hbox : Ioo (-R₀) R₀ ×ℂ Ico 0 h ⊆
      Ioo (-R + 1 - 1 / ((N : ℝ) + 1)) (R - 1 + 1 / ((N : ℝ) + 1)) ×ℂ Ico 0 h := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  exact (C4a5.iterPrim_edge_continuousOn (N := N)
    (A := fun k : ℕ => -R + 1 - 1 / ((k : ℝ) + 1)) (B := fun k : ℕ => R - 1 + 1 / ((k : ℝ) + 1))
    (c := fun k : ℕ => h + (c₀ - h) / ((k : ℝ) + 2)) (c' := c') (x₀ := x₀) (α₀ := α₀) (h := h)
    (K := fun _ => K0) p hA hB hc hc'0 hc' hx₀ hα hαN hK0 ((hf R).mono hsub)
    (fun w hw => hbR w (hsub hw)) ⟨hh0, hNc⟩).mono hbox

/-- **The edge function forces `f p = 0` on a strip.** Let `E (p, u)` be the real-edge value of the edge
extension of the primitive chain of `f p`. If `E` is locally integrable and its pairing with `(d/du)^(N+1)` of
every shear-class test supported in `[-R, R]` (in the parameter) vanishes, then for almost every `p`, `f p`
vanishes on the strip `(a, b) × (0, h)`. -/
theorem ae_eq_zero_on_strip {N : ℕ} {c₀ c' x₀ α₀ h : ℝ} {f : ℝ → ℂ → ℂ}
    (hc'0 : 0 < c') (hc'h : c' ≤ h) (hhc : h < c₀)
    (hα : ∀ k < N, 1 < α₀ - k) (hαN : α₀ - (N : ℝ) < 1)
    (hf : ∀ p, ∀ R : ℝ, DifferentiableOn ℂ (f p) (Ioo (-R) R ×ℂ Ioo 0 c₀))
    (hb : ∀ p, ∀ R : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ Ioo (-R) R ×ℂ Ioo 0 c₀, ‖f p w‖ ≤ K * w.im ^ (-α₀))
    (hE : LocallyIntegrable (fun q : ℝ × ℝ => C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h q.1 (q.2 : ℂ)))
    (hzero : ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      ∫ q : ℝ × ℝ, C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h q.1 (q.2 : ℂ)
        * ((iteratedDeriv (N + 1) (Φ q.1) q.2 : ℝ) : ℂ) = 0)
    (a b : ℝ) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ w ∈ Ioo a b ×ℂ Ioo 0 h, f p w = 0 := by
  have hh0 : 0 < h := hc'0.trans_le hc'h
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = |a| + |b| + |x₀| + 1 := ⟨_, rfl⟩
  have ha1 := neg_abs_le a
  have ha2 := le_abs_self a
  have hb1 := neg_abs_le b
  have hb2 := le_abs_self b
  have hx1 := neg_abs_le x₀
  have hx2 := le_abs_self x₀
  have hz0 : (x₀ : ℂ) + c' * I ∈ Ioo (-R₀) R₀ ×ℂ Ioo 0 c₀ :=
    C4m.mem_line ⟨by linarith, by linarith⟩ ⟨hc'0, by linarith⟩
  have hsubU : Ioo a b ×ℂ Ioo 0 h ⊆ Ioo (-R₀) R₀ ×ℂ Ioo 0 c₀ := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hw
    exact ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩
  have hsubR : Ioo a b ×ℂ Ico 0 h ⊆ Ioo (-R₀) R₀ ×ℂ Ico 0 h := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have key := C4e28.ae_strip_zero (a := a) (b := b) (c := h) hE
    (fun p => C4e30.edgeExt_slice_continuous (x₀ := x₀) p hc'0 hc'h hhc hα hαN (hf p) (hb p))
    N hzero hh0
    (G := fun p k => C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p)
    (F := fun p => C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p)
    (fun p k w hw => (C4a4.iterPrim_hasDerivAt_open (hf p R₀) hz0 k).2 w (hsubU hw))
    (fun p => (edgeExt_continuousOn_box p hc'0 hc'h hhc hα hαN (hf p) (hb p) R₀).mono hsubR)
    (fun p w hw => by
      have hpos : 0 < w.im := by
        rw [mem_reProdIm] at hw
        exact hw.2.1
      simp only [C4ad.edgeExt, if_pos hpos])
    (fun p x _ => rfl)
  filter_upwards [key] with p hp w hw
  simpa [C4a.iterPrim] using hp w hw

/-- **Whole half-strip.** Same hypotheses: for almost every `p`, `f p` vanishes on `ℝ × (0, h)`. -/
theorem ae_eq_zero_on_halfStrip {N : ℕ} {c₀ c' x₀ α₀ h : ℝ} {f : ℝ → ℂ → ℂ}
    (hc'0 : 0 < c') (hc'h : c' ≤ h) (hhc : h < c₀)
    (hα : ∀ k < N, 1 < α₀ - k) (hαN : α₀ - (N : ℝ) < 1)
    (hf : ∀ p, ∀ R : ℝ, DifferentiableOn ℂ (f p) (Ioo (-R) R ×ℂ Ioo 0 c₀))
    (hb : ∀ p, ∀ R : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ Ioo (-R) R ×ℂ Ioo 0 c₀, ‖f p w‖ ≤ K * w.im ^ (-α₀))
    (hE : LocallyIntegrable (fun q : ℝ × ℝ => C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h q.1 (q.2 : ℂ)))
    (hzero : ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      ∫ q : ℝ × ℝ, C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h q.1 (q.2 : ℂ)
        * ((iteratedDeriv (N + 1) (Φ q.1) q.2 : ℝ) : ℂ) = 0) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h → f p w = 0 := by
  have hall : ∀ᵐ p ∂(volume : Measure ℝ), ∀ n : ℕ, ∀ w ∈ Ioo (-(n : ℝ)) n ×ℂ Ioo 0 h, f p w = 0 :=
    ae_all_iff.2 fun n => ae_eq_zero_on_strip hc'0 hc'h hhc hα hαN hf hb hE hzero (-(n : ℝ)) n
  filter_upwards [hall] with p hp w hw1 hw2
  obtain ⟨n, hn⟩ := exists_nat_gt |w.re|
  refine hp n w ?_
  rw [mem_reProdIm]
  exact ⟨⟨by linarith [neg_abs_le w.re], by linarith [le_abs_self w.re]⟩, hw1, hw2⟩

end C4e31
end C4e31part

/-! # C4e32: local integrability of a function dominated on boxes by an integrable parameter weight (camp 3, pure Mathlib)

If `E : ℝ × ℝ → ℂ` is a.e. strongly measurable and on every box `[-R, R] × [A, B]` satisfies
`‖E (p, u)‖ ≤ M · K p` with `K` integrable on `[-R, R]`, then `E` is locally integrable on `ℝ × ℝ`. This is the
shape the edge bound of the primitive chain gives (linear in the parameter weight), so it discharges the
local-integrability input of the strip argument. The C4loc theorems are repeated unchanged below. -/

open MeasureTheory Set

namespace C4loc

theorem locallyIntegrable_of_boxes {E : ℝ × ℝ → ℂ}
    (hE : ∀ R A B : ℝ, IntegrableOn E (Prod.fst ⁻¹' Icc (-R) R ∩ Prod.snd ⁻¹' Icc A B)) :
    LocallyIntegrable E := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨r, hr⟩ := hk.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine (hE r (-r) r).mono_set ?_
  intro p hp
  have hp' : ‖p‖ ≤ r := by simpa [dist_zero_right] using hr hp
  have h1 : |p.1| ≤ r := le_trans (by simpa using norm_fst_le p) hp'
  have h2 : |p.2| ≤ r := le_trans (by simpa using norm_snd_le p) hp'
  exact ⟨abs_le.1 h1, abs_le.1 h2⟩

/-- The converse direction (any locally integrable `E` satisfies the box hypothesis of `C4e16` for every `R`). -/
theorem boxes_of_locallyIntegrable {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (R A B : ℝ) :
    IntegrableOn E (Prod.fst ⁻¹' Icc (-R) R ∩ Prod.snd ⁻¹' Icc A B) := by
  have hc : IsCompact (Icc (-R) R ×ˢ Icc A B) := isCompact_Icc.prod isCompact_Icc
  exact hE.integrableOn_isCompact hc

end C4loc

section C4e32part
open MeasureTheory Set

namespace C4e32

/-- **Box domination gives local integrability.** -/
theorem locallyIntegrable_of_dom {E : ℝ × ℝ → ℂ} (hm : AEStronglyMeasurable E)
    (hb : ∀ R A B : ℝ, ∃ M : ℝ, ∃ K : ℝ → ℝ, IntegrableOn K (Icc (-R) R) ∧
      ∀ q ∈ Icc (-R) R ×ˢ Icc A B, ‖E q‖ ≤ M * K q.1) :
    LocallyIntegrable E := by
  refine C4loc.locallyIntegrable_of_boxes fun R A B => ?_
  obtain ⟨M, K, hK, hle⟩ := hb R A B
  show IntegrableOn E (Icc (-R) R ×ˢ Icc A B)
  have hone : IntegrableOn (fun _ : ℝ => (M : ℝ)) (Icc A B) := continuous_const.integrableOn_Icc
  have hg : Integrable (fun q : ℝ × ℝ => K q.1 * M)
      (Measure.prod ((volume : Measure ℝ).restrict (Icc (-R) R)) ((volume : Measure ℝ).restrict (Icc A B))) :=
    Integrable.mul_prod hK hone
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hg
  refine hg.mono' hm.restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
  rw [mul_comm]
  exact hle q hq

end C4e32
end C4e32part


section C4e33part
open Complex Set MeasureTheory Filter Topology

namespace C4e33

/-- **Box domination with per-box measurability.** As `C4e32.locallyIntegrable_of_dom`, but measurability is
only required on each box. -/
theorem locallyIntegrable_of_dom_box {E : ℝ × ℝ → ℂ}
    (hm : ∀ R A B : ℝ,
      AEStronglyMeasurable E ((volume : Measure (ℝ × ℝ)).restrict (Icc (-R) R ×ˢ Icc A B)))
    (hb : ∀ R A B : ℝ, ∃ M : ℝ, ∃ K : ℝ → ℝ, IntegrableOn K (Icc (-R) R) ∧
      ∀ q ∈ Icc (-R) R ×ˢ Icc A B, ‖E q‖ ≤ M * K q.1) :
    LocallyIntegrable E := by
  refine C4loc.locallyIntegrable_of_boxes fun R A B => ?_
  obtain ⟨M, K, hK, hle⟩ := hb R A B
  show IntegrableOn E (Icc (-R) R ×ˢ Icc A B)
  have hone : IntegrableOn (fun _ : ℝ => (M : ℝ)) (Icc A B) := continuous_const.integrableOn_Icc
  have hg : Integrable (fun q : ℝ × ℝ => K q.1 * M)
      (Measure.prod ((volume : Measure ℝ).restrict (Icc (-R) R))
        ((volume : Measure ℝ).restrict (Icc A B))) :=
    Integrable.mul_prod hK hone
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hg
  refine hg.mono' (hm R A B) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
  rw [mul_comm]
  exact hle q hq

/-- **Local integrability of the real edge extension.** If `f` is jointly strongly measurable, each `f p` is
holomorphic on every box `(-R, R) × (0, c₀)`, and on each such box `‖f p w‖ ≤ K_R p · (Im w)^(-α₀)` for one
nonnegative locally integrable weight `K_R`, then `(p, u) ↦ edgeExt f (x₀ + c' i) N h p u` is locally
integrable on `ℝ × ℝ`. -/
theorem locallyIntegrable_edgeExt {N : ℕ} {c₀ c' x₀ α₀ h : ℝ} {f : ℝ → ℂ → ℂ}
    (hc'0 : 0 < c') (hc'h : c' ≤ h) (hhc : h < c₀)
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hfm : StronglyMeasurable (Function.uncurry f))
    (hf : ∀ p, ∀ R : ℝ, DifferentiableOn ℂ (f p) (Ioo (-R) R ×ℂ Ioo 0 c₀))
    (hbK : ∀ R : ℝ, ∃ K : ℝ → ℝ, (∀ p, 0 ≤ K p) ∧ LocallyIntegrable K ∧
      ∀ p, ∀ w ∈ Ioo (-R) R ×ℂ Ioo 0 c₀, ‖f p w‖ ≤ K p * w.im ^ (-α₀)) :
    LocallyIntegrable
      (fun q : ℝ × ℝ => C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h q.1 (q.2 : ℂ)) := by
  have hh0 : 0 < h := hc'0.trans_le hc'h
  have key : ∀ R A B : ℝ,
      AEStronglyMeasurable
        (fun q : ℝ × ℝ => C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h q.1 (q.2 : ℂ))
        ((volume : Measure (ℝ × ℝ)).restrict (Icc (-R) R ×ˢ Icc A B)) ∧
      ∃ M : ℝ, ∃ K : ℝ → ℝ, IntegrableOn K (Icc (-R) R) ∧
        ∀ q ∈ Icc (-R) R ×ˢ Icc A B,
          ‖C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h q.1 (q.2 : ℂ)‖ ≤ M * K q.1 := by
    intro R A B
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = |A| + |B| + |x₀| := ⟨_, rfl⟩
    obtain ⟨K, hK0, hKloc, hbR⟩ := hbK (S + 2)
    have ha1 := neg_abs_le A
    have hb2 := le_abs_self B
    have hx1 := neg_abs_le x₀
    have hx2 := le_abs_self x₀
    have hA0 := abs_nonneg A
    have hB0 := abs_nonneg B
    have hinv : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := by
      intro k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      linarith
    have hA : ∀ k : ℕ, -(S + 2) + 1 - 1 / ((k : ℝ) + 1)
        < -(S + 2) + 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
      intro k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : 1 / ((k : ℝ) + 1 + 1) < 1 / ((k : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      push_cast
      linarith
    have hB : ∀ k : ℕ, (S + 2) - 1 + 1 / (((k + 1 : ℕ) : ℝ) + 1)
        < (S + 2) - 1 + 1 / ((k : ℝ) + 1) := by
      intro k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : 1 / ((k : ℝ) + 1 + 1) < 1 / ((k : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      push_cast
      linarith
    have hcpos : 0 < c₀ - h := by linarith
    have hc : ∀ k : ℕ, h + (c₀ - h) / (((k + 1 : ℕ) : ℝ) + 2) < h + (c₀ - h) / ((k : ℝ) + 2) := by
      intro k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : (c₀ - h) / ((k : ℝ) + 1 + 2) < (c₀ - h) / ((k : ℝ) + 2) :=
        div_lt_div_of_pos_left hcpos (by positivity) (by linarith)
      push_cast
      linarith
    have hc' : ∀ k : ℕ, c' < h + (c₀ - h) / ((k : ℝ) + 2) := by
      intro k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : 0 < (c₀ - h) / ((k : ℝ) + 2) := div_pos hcpos (by positivity)
      linarith
    have hx₀ : ∀ k : ℕ, x₀ ∈ Ioo (-(S + 2) + 1 - 1 / ((k : ℝ) + 1)) ((S + 2) - 1 + 1 / ((k : ℝ) + 1)) := by
      intro k
      obtain ⟨h1, _⟩ := hinv k
      exact ⟨by linarith, by linarith⟩
    have hsub : Ioo (-(S + 2) + 1 - 1 / (((0 : ℕ) : ℝ) + 1)) ((S + 2) - 1 + 1 / (((0 : ℕ) : ℝ) + 1)) ×ℂ
        Ioo 0 (h + (c₀ - h) / (((0 : ℕ) : ℝ) + 2)) ⊆ Ioo (-(S + 2)) (S + 2) ×ℂ Ioo 0 c₀ := by
      intro w hw
      rw [mem_reProdIm] at hw ⊢
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hw
      norm_num at h1 h2 h4
      exact ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩
    obtain ⟨hN1, _⟩ := hinv N
    have hNc : h < h + (c₀ - h) / ((N : ℝ) + 2) := by
      have hk : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have : 0 < (c₀ - h) / ((N : ℝ) + 2) := div_pos hcpos (by positivity)
      linarith
    have hA' : -(S + 2) + 1 - 1 / ((N : ℝ) + 1) < -S := by linarith
    have hB' : S < (S + 2) - 1 + 1 / ((N : ℝ) + 1) := by linarith
    have hx₀' : x₀ ∈ Icc (-S) S := ⟨by linarith, by linarith⟩
    have hab : -S ≤ S := hx₀'.1.trans hx₀'.2
    have hf0 : ∀ p, DifferentiableOn ℂ (f p) (Ioo (-(S + 2) + 1 - 1 / (((0 : ℕ) : ℝ) + 1))
        ((S + 2) - 1 + 1 / (((0 : ℕ) : ℝ) + 1)) ×ℂ Ioo 0 (h + (c₀ - h) / (((0 : ℕ) : ℝ) + 2))) :=
      fun p => (hf p (S + 2)).mono hsub
    have hb0 : ∀ p, ∀ w ∈ Ioo (-(S + 2) + 1 - 1 / (((0 : ℕ) : ℝ) + 1))
        ((S + 2) - 1 + 1 / (((0 : ℕ) : ℝ) + 1)) ×ℂ Ioo 0 (h + (c₀ - h) / (((0 : ℕ) : ℝ) + 2)),
        ‖f p w‖ ≤ K p * w.im ^ (-α₀) :=
      fun p w hw => hbR p w (hsub hw)
    have hbox : ∀ q ∈ Icc (-R) R ×ˢ Icc A B, q.2 ∈ Icc (-S) S := by
      intro q hq
      obtain ⟨_, hq2, hq3⟩ := hq
      exact ⟨by linarith, by linarith⟩
    have hsm := C4c17.stronglyMeasurable_edgeVal
      (A := fun k : ℕ => -(S + 2) + 1 - 1 / ((k : ℝ) + 1))
      (B := fun k : ℕ => (S + 2) - 1 + 1 / ((k : ℝ) + 1))
      (c := fun k : ℕ => h + (c₀ - h) / ((k : ℝ) + 2)) (c' := c') (x₀ := x₀) (α₀ := α₀) (h := h)
      (c'' := h / 2) (K := K)
      hA hB hc hc'0 hc' hx₀ hα hαN hK0 hfm hf0 hb0 hA' hB' hx₀' hNc (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · refine (hsm.aestronglyMeasurable.restrict).congr ?_
      refine ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun q hq => ?_
      simp only [C4c17.edgeVal_eq f ((x₀ : ℂ) + c' * I) N h hab q.1 (hbox q hq), ofReal_zero,
        zero_mul, add_zero]
    · refine ⟨(∏ j ∈ Finset.range N, C4a3.gam2 ((fun k : ℕ => -(S + 2) + 1 - 1 / ((k : ℝ) + 1)) (j + 1))
            ((fun k : ℕ => (S + 2) - 1 + 1 / ((k : ℝ) + 1)) (j + 1)) c'
            ((fun k : ℕ => h + (c₀ - h) / ((k : ℝ) + 2)) (j + 1)) (α₀ - j))
          * (c' ^ (-(α₀ - (N : ℝ))) * ((S - -S) + (h - c'))
            + 2 * (h ^ (1 - (α₀ - (N : ℝ))) / (1 - (α₀ - (N : ℝ))))),
        K, hKloc.integrableOn_isCompact isCompact_Icc, fun q hq => ?_⟩
      have hw : (q.2 : ℂ) ∈ Icc (-S) S ×ℂ Ico 0 h := by
        rw [mem_reProdIm]
        simp only [ofReal_re, ofReal_im]
        exact ⟨hbox q hq, le_refl 0, hh0⟩
      have hle := C4a6.iterPrim_edge_bound
        (A := fun k : ℕ => -(S + 2) + 1 - 1 / ((k : ℝ) + 1))
        (B := fun k : ℕ => (S + 2) - 1 + 1 / ((k : ℝ) + 1))
        (c := fun k : ℕ => h + (c₀ - h) / ((k : ℝ) + 2)) (c' := c') (x₀ := x₀) (α₀ := α₀) (h := h)
        (K := K) q.1 hA hB hc hc'0 hc' hx₀ hα hαN0 hαN (hK0 q.1) (hf0 q.1) (hb0 q.1)
        hA' hB' hx₀' hc'h hNc (q.2 : ℂ) hw
      calc ‖C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h q.1 (q.2 : ℂ)‖ ≤ _ := hle
        _ = _ := by ring
  exact locallyIntegrable_of_dom_box (fun R A B => (key R A B).1) (fun R A B => (key R A B).2)

end C4e33
end C4e33part


section C4e34part
open Complex Set MeasureTheory Filter Topology

namespace C4e34

/-- All iterated derivatives of a function vanish off a closed interval outside which the function vanishes. -/
lemma iteratedDeriv_eq_zero_of_notMem {φ : ℝ → ℝ} {a b : ℝ} (hφ : ∀ u, u ∉ Icc a b → φ u = 0)
    (n : ℕ) {x : ℝ} (hx : x ∉ Icc a b) : iteratedDeriv n φ x = 0 := by
  have hopen : IsOpen (Icc a b)ᶜ := isClosed_Icc.isOpen_compl
  have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with u hu
    exact hφ u hu
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_const]
  split_ifs <;> rfl

/-- **From two limits to the derivative pairing.** Let `E` be locally integrable on `ℝ × ℝ` and `Φ` a parameter
family of tests vanishing for parameters off `[-R, R]` and for `u` off `[a, b] ⊆ (A', B')`, with a bounded,
jointly measurable `m`-th `u`-derivative. If some quantity `g y` tends both to `0` and to
`L · ∫_{[-R,R]} ∫_{A'}^{B'} E · ∂_u^m Φ` with `L ≠ 0`, then the pairing of `E` with `∂_u^m Φ` over `ℝ × ℝ` is `0`.
(Use: `g y` = the height-`y` pairing of the boundary difference, which tends to `0` by the vanishing of the boundary
values, and to the edge pairing by integration by parts and dominated convergence.) -/
theorem pairing_eq_zero_of_limits {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E)
    {Φ : ℝ → ℝ → ℝ} {m : ℕ} {R a b A' B' : ℝ} (hab : Icc a b ⊆ Ioo A' B') (hAB : A' ≤ B')
    (hsupp : ∀ p u, u ∉ Icc a b → Φ p u = 0)
    (hpar : ∀ p, p ∉ Icc (-R) R → ∀ u, Φ p u = 0)
    {M : ℝ} (hM : ∀ p x, |iteratedDeriv m (Φ p) x| ≤ M)
    (hmeas : Measurable (Function.uncurry fun p u => iteratedDeriv m (Φ p) u))
    {g : ℝ → ℂ} {L : ℂ} (hL : L ≠ 0)
    (hlim : Tendsto g (𝓝[>] 0) (𝓝 (L * ∫ p in Icc (-R) R,
        (∫ x in A'..B', E (p, x) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ)))))
    (hS2 : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    ∫ q : ℝ × ℝ, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) = 0 := by
  have h1 := tendsto_nhds_unique hlim hS2
  have h2 := (mul_eq_zero.1 h1).resolve_left hL
  -- the integrand vanishes off the box
  have hG0 : ∀ q : ℝ × ℝ, q ∉ Icc (-R) R ×ˢ Icc a b →
      E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) = 0 := by
    intro q hq
    by_cases hq1 : q.1 ∈ Icc (-R) R
    · have hq2 : q.2 ∉ Icc a b := fun h => hq ⟨hq1, h⟩
      rw [iteratedDeriv_eq_zero_of_notMem (hsupp q.1) m hq2]
      simp
    · have h0 : Φ q.1 = fun _ => 0 := funext (hpar q.1 hq1)
      simp [h0, iteratedDeriv_const]
  -- integrability on ℝ × ℝ
  have hχm : AEStronglyMeasurable (fun q : ℝ × ℝ => ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ))
      ((volume : Measure (ℝ × ℝ)).restrict (Icc (-R) R ×ˢ Icc a b)) :=
    (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable
  have hbox : IntegrableOn E (Icc (-R) R ×ˢ Icc a b) :=
    hE.integrableOn_isCompact (isCompact_Icc.prod isCompact_Icc)
  have hGbox : IntegrableOn (fun q : ℝ × ℝ => E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ))
      (Icc (-R) R ×ˢ Icc a b) :=
    Integrable.mul_bdd hbox hχm (Eventually.of_forall fun q => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hM q.1 q.2)
  have hGi : Integrable (fun q : ℝ × ℝ => E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ)) :=
    hGbox.integrable_of_forall_notMem_eq_zero hG0
  -- Fubini
  have hGi' : Integrable (fun q : ℝ × ℝ => E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact hGi
  have hfub : ∫ q : ℝ × ℝ, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ)
      = ∫ p : ℝ, ∫ x : ℝ, E (p, x) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod _ hGi'
  -- inner integrals: whole line = A'..B'
  have hinner : ∀ p : ℝ, (∫ x : ℝ, E (p, x) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ))
      = ∫ x in A'..B', E (p, x) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ) := by
    intro p
    rw [intervalIntegral.integral_of_le hAB]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have hx' : x ∉ Icc a b := fun h => hx ⟨(hab h).1, (hab h).2.le⟩
    rw [iteratedDeriv_eq_zero_of_notMem (hsupp p) m hx']
    simp
  -- outer integral: whole line = [-R, R]
  have houter : (∫ p : ℝ, ∫ x in A'..B', E (p, x) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ))
      = ∫ p in Icc (-R) R, ∫ x in A'..B', E (p, x) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_).symm
    have h0 : Φ p = fun _ => 0 := funext (hpar p hp)
    simp [h0, iteratedDeriv_const]
  rw [hfub, funext hinner, houter]
  exact h2

end C4e34
end C4e34part

section PartC4e3
open Complex Set MeasureTheory Filter Topology
open scoped ContDiff

namespace C4e3

/-- **IBP under a parameter integral, test depending on the parameter.** Same as `C4b.param_ibp`, but the
smooth compactly supported test `Φ p` may change with `p` (needed for tests that are not products in the
parameter and the line variable). -/
theorem param_ibp_dep {X : Type*} [MeasurableSpace X] (μ : Measure X) {a b y : ℝ} (hab : a ≤ b)
    {G : X → ℕ → ℂ → ℂ} {Φ : X → ℝ → ℝ}
    (hG : ∀ p k, ∀ x ∈ uIcc a b, HasDerivAt (G p (k + 1)) (G p k (x + y * I)) (x + y * I))
    (hc0 : ∀ p, ContinuousOn (fun x : ℝ => G p 0 (x + y * I)) (uIcc a b))
    (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (hsupp : ∀ p, tsupport (Φ p) ⊆ Ioo a b) (m : ℕ) :
    ∫ p, (∫ x : ℝ, G p 0 (x + y * I) * (Φ p x : ℂ)) ∂μ =
      (-1) ^ m * ∫ p, (∫ x : ℝ, G p m (x + y * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ)) ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  exact B4.ibp_line hab (hG p) (hc0 p) (hΦ p) (hsupp p) m

/-- **Edge limit under a parameter integral, weight depending on the parameter.** `χ p` continuous with a
bound `Cχ` uniform in `p`, `F p` continuous up to the edge on a closed rectangle with bound `M p`, `M`
integrable: the parameter integral of `∫_a^b F p (x + iy) χ p x dx` tends to the edge value as `y → 0+`. -/
theorem tendsto_param_line_integral_dep {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) {F : X → ℂ → ℂ}
    (hF : ∀ p, ContinuousOn (F p) (Icc a b ×ℂ Icc 0 c)) {χ : X → ℝ → ℂ} (hχ : ∀ p, Continuous (χ p))
    {Cχ : ℝ} (hCχ : ∀ p x, ‖χ p x‖ ≤ Cχ) {M : X → ℝ}
    (hM : ∀ p, ∀ w ∈ Icc a b ×ℂ Icc 0 c, ‖F p w‖ ≤ M p)
    (hint : Integrable M μ)
    (hmeas : ∀ y ∈ Ioo 0 c,
      AEStronglyMeasurable (fun p => ∫ x in a..b, F p (x + y * I) * χ p x) μ) :
    Tendsto (fun y : ℝ => ∫ p, (∫ x in a..b, F p (x + y * I) * χ p x) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ p, (∫ x in a..b, F p (x + (0:ℝ) * I) * χ p x) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => M p * (Cχ * |b - a|)) ?_ ?_ (hint.mul_const _) ?_
  · filter_upwards [Ioo_mem_nhdsGT hc] with y hy
    exact hmeas y hy
  · filter_upwards [Ioo_mem_nhdsGT hc] with y hy
    refine Eventually.of_forall fun p => ?_
    rw [← mul_assoc]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hab] at hx
    have hw := C4b.mem_rect_line (c := c) ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2.le⟩
    have h1 := hM p _ hw
    rw [norm_mul]
    exact mul_le_mul h1 (hCχ p x) (norm_nonneg _) ((norm_nonneg _).trans h1)
  · exact Eventually.of_forall fun p => B4.tendsto_line_integral hab hc (hF p) (hχ p)

/-- **IBP followed by the edge limit, parameter-dependent test.** As `C4b.tendsto_param_ibp`, with the
test `Φ p` depending on `p` and a bound `Cχ` on all `(Φ p)^(m)` uniform in `p`. -/
theorem tendsto_param_ibp_dep {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) {G : X → ℕ → ℂ → ℂ} {E : X → ℂ → ℂ}
    {Φ : X → ℝ → ℝ} (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (hsupp : ∀ p, tsupport (Φ p) ⊆ Ioo a b) (m : ℕ)
    (hG : ∀ y ∈ Ioo 0 c, ∀ p k, ∀ x ∈ uIcc a b,
      HasDerivAt (G p (k + 1)) (G p k (x + y * I)) (x + y * I))
    (hc0 : ∀ y ∈ Ioo 0 c, ∀ p, ContinuousOn (fun x : ℝ => G p 0 (x + y * I)) (uIcc a b))
    (hE : ∀ p, ∀ y ∈ Ioo 0 c, ∀ x : ℝ, E p (x + y * I) = G p m (x + y * I))
    (hF : ∀ p, ContinuousOn (E p) (Icc a b ×ℂ Icc 0 c))
    {Cχ : ℝ} (hCχ : ∀ p x, ‖((iteratedDeriv m (Φ p) x : ℝ) : ℂ)‖ ≤ Cχ) {M : X → ℝ}
    (hM : ∀ p, ∀ w ∈ Icc a b ×ℂ Icc 0 c, ‖E p w‖ ≤ M p)
    (hint : Integrable M μ)
    (hmeas : ∀ y ∈ Ioo 0 c, AEStronglyMeasurable
      (fun p => ∫ x in a..b, E p (x + y * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ)) μ) :
    Tendsto (fun y : ℝ => ∫ p, (∫ x : ℝ, G p 0 (x + y * I) * (Φ p x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ m * ∫ p,
        (∫ x in a..b, E p (x + (0:ℝ) * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ)) ∂μ)) := by
  have hχ : ∀ p, Continuous (fun x => ((iteratedDeriv m (Φ p) x : ℝ) : ℂ)) := fun p =>
    continuous_ofReal.comp (B4.contDiff_iteratedDeriv (hΦ p) m).continuous
  have hlim := (tendsto_param_line_integral_dep (χ := fun p x => ((iteratedDeriv m (Φ p) x : ℝ) : ℂ))
    hab hc hF hχ hCχ hM hint hmeas).const_mul ((-1) ^ m)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hc] with y hy
  rw [param_ibp_dep μ hab (hG y hy) (hc0 y hy) hΦ hsupp m]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  have e1 : ∫ x : ℝ, G p m (x + y * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ) =
      ∫ x in a..b, G p m (x + y * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [B4.iteratedDeriv_eq_zero_of_notMem (fun h => hx (Ioo_subset_Ioc_self (hsupp p h))) m,
      ofReal_zero, mul_zero]
  have e2 : ∫ x in a..b, E p (x + y * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ) =
      ∫ x in a..b, G p m (x + y * I) * ((iteratedDeriv m (Φ p) x : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    rw [hE p y hy x]
  rw [e2, e1]

end C4e3
end PartC4e3

section C4e5part
open Complex Set MeasureTheory Filter Topology Function
open scoped ContDiff

namespace C4e5

variable {X : Type*}

/-- **Adapter C4a → C4e3 (parameter-dependent test).** As `C4ad.tendsto_iterPrim_ibp`, but the smooth test
`Φ p`, supported in `(A', B')` for every `p`, may depend on the parameter; `K` integrable, a bound on
`(Φ p)^(N+1)` uniform in `p`, and measurability in `p` of the edge line integrals. -/
theorem tendsto_iterPrim_ibp_dep [MeasurableSpace X] {μ : Measure X}
    {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' c'' : ℝ} {f : X → ℂ → ℂ} {K : X → ℝ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hK : ∀ p, 0 ≤ K p)
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ p, ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N)
    (hc''0 : 0 < c'') (hc'' : c'' < h)
    {Φ : X → ℝ → ℝ} (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (hsupp : ∀ p, tsupport (Φ p) ⊆ Ioo A' B')
    {Cχ : ℝ} (hCχ : ∀ p x, ‖((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ)‖ ≤ Cχ)
    (hint : Integrable K μ)
    (hmeas : ∀ y ∈ Ioo 0 c'', AEStronglyMeasurable (fun p =>
      ∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + y * I)
        * ((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ)) μ) :
    Tendsto (fun y : ℝ => ∫ p, (∫ x : ℝ, f p (x + y * I) * (Φ p x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ (N + 1) * ∫ p,
        (∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I)
          * ((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ)) ∂μ)) := by
  have hz0 : (x₀ : ℂ) + c' * I ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0) :=
    C4a3.mem_rect (hx₀ 0) ⟨hc'0, hc' 0⟩
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hab : A' ≤ B' := hx₀'.1.trans hx₀'.2
  have hxR : ∀ x ∈ uIcc A' B', x ∈ Ioo (A 0) (B 0) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact ⟨(hAm (Nat.zero_le N)).trans_lt (hA'.trans_le hx.1),
      (hx.2.trans_lt hB').trans_le (hBm (Nat.zero_le N))⟩
  have hyc : ∀ y ∈ Ioo 0 c'', y < c 0 := fun y hy =>
    ((hy.2.trans hc'').trans hh).trans_le (hcm (Nat.zero_le N))
  have hsubR : Icc A' B' ×ℂ Icc 0 c'' ⊆ Ioo (A N) (B N) ×ℂ Ico 0 h := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨hA'.trans_le hw.1.1, hw.1.2.trans_lt hB'⟩, ⟨hw.2.1, hw.2.2.trans_lt hc''⟩⟩
  have hsubR' : Icc A' B' ×ℂ Icc 0 c'' ⊆ Icc A' B' ×ℂ Ico 0 h := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨hw.1, ⟨hw.2.1, hw.2.2.trans_lt hc''⟩⟩
  have hG : ∀ y ∈ Ioo 0 c'', ∀ (p : X) (k : ℕ), ∀ x ∈ uIcc A' B',
      HasDerivAt (C4a.iterPrim f ((x₀ : ℂ) + c' * I) (k + 1) p)
        (C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I)) (x + y * I) :=
    fun y hy p k x hx => (C4a4.iterPrim_hasDerivAt_open (hf p) hz0 k).2 _
      (C4a3.mem_rect (hxR x hx) ⟨hy.1, hyc y hy⟩)
  have hc0 : ∀ y ∈ Ioo 0 c'', ∀ p, ContinuousOn
      (fun x : ℝ => C4a.iterPrim f ((x₀ : ℂ) + c' * I) 0 p (x + y * I)) (uIcc A' B') :=
    fun y hy p => (hf p).continuousOn.comp (by fun_prop)
      (fun x hx => C4a3.mem_rect (hxR x hx) ⟨hy.1, hyc y hy⟩)
  have hE : ∀ p, ∀ y ∈ Ioo 0 c'', ∀ x : ℝ, C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + y * I)
      = C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) p (x + y * I) := by
    intro p y hy x
    have hpos : 0 < ((x : ℂ) + y * I).im := by simpa using hy.1
    unfold C4ad.edgeExt
    rw [if_pos hpos]
  have hF : ∀ p, ContinuousOn (C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p) (Icc A' B' ×ℂ Icc 0 c'') :=
    fun p => (C4a5.iterPrim_edge_continuousOn p hA hB hc hc'0 hc' hx₀ hα hαN (hK p) (hf p) (hb p)
      ⟨hc''0.trans hc'', hh⟩).mono hsubR
  obtain ⟨Γ, hM⟩ : ∃ Γ : ℝ, ∀ p, ∀ w ∈ Icc A' B' ×ℂ Icc 0 c'',
      ‖C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p w‖ ≤ K p * Γ :=
    ⟨_, fun p w hw => (C4a6.iterPrim_edge_bound p hA hB hc hc'0 hc' hx₀ hα hαN0 hαN (hK p) (hf p)
      (hb p) hA' hB' hx₀' hch hh w (hsubR' hw)).trans_eq (mul_assoc _ _ _)⟩
  exact C4e3.tendsto_param_ibp_dep (G := fun p k => C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p)
    (E := C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h) (M := fun p => K p * Γ)
    hab hc''0 hΦ hsupp (N + 1) hG hc0 hE hF hCχ hM (hint.mul_const Γ) hmeas

end C4e5
end C4e5part


section C4e6part
open Complex Set MeasureTheory Filter Topology Function
open scoped ContDiff

namespace C4e6

variable {X : Type*} [MeasurableSpace X]

/-- **Line integrals with a parameter-dependent weight are measurable in the parameter.** -/
theorem stronglyMeasurable_line_integral_dep {F : X × ℂ → ℂ} (hF : StronglyMeasurable F)
    {χ : X × ℝ → ℂ} (hχ : Measurable χ) (a b y : ℝ) :
    StronglyMeasurable (fun p => ∫ x in a..b, F (p, x + y * I) * χ (p, x)) := by
  have hm : Measurable fun q : X × ℝ => (q.1, (q.2 : ℂ) + y * I) :=
    measurable_fst.prodMk ((Complex.measurable_ofReal.comp measurable_snd).add_const _)
  have hG : StronglyMeasurable (fun q : X × ℝ => F (q.1, (q.2 : ℂ) + y * I) * χ q) :=
    (hF.comp_measurable hm).mul hχ.stronglyMeasurable
  have h1 := hG.integral_prod_right' (ν := volume.restrict (Ioc a b))
  have h2 := hG.integral_prod_right' (ν := volume.restrict (Ioc b a))
  exact h1.sub h2

/-- **Measurability of the line integrals of the iterated primitive against a parameter-dependent weight.** -/
theorem stronglyMeasurable_iterPrim_line_dep {A0 B0 c0 c' x₀ A' B' y : ℝ} {f : X → ℂ → ℂ}
    (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo A0 B0 ×ℂ Ioo 0 c0))
    (hc'0 : 0 < c') (hc'c : c' < c0) (hA' : A0 < A') (hB' : B' < B0) (hx₀' : x₀ ∈ Icc A' B')
    (hy : 0 < y) (hyc : y < c0) {χ : X × ℝ → ℂ} (hχ : Measurable χ) (k : ℕ) :
    StronglyMeasurable (fun p =>
      ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I) * χ (p, x)) := by
  have hab : A' ≤ B' := hx₀'.1.trans hx₀'.2
  have hlohi : min y c' ≤ max y c' := min_le_max
  have hsub : Icc A' B' ×ℂ Icc (min y c') (max y c') ⊆ Ioo A0 B0 ×ℂ Ioo 0 c0 := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    exact ⟨⟨hA'.trans_le hw.1.1, hw.1.2.trans_lt hB'⟩,
      ⟨(lt_min hy hc'0).trans_le hw.2.1, hw.2.2.trans_lt (max_lt hyc hc'c)⟩⟩
  have hz : (x₀ : ℂ) + c' * I ∈ Icc A' B' ×ℂ Icc (min y c') (max y c') :=
    C4m.mem_line hx₀' ⟨min_le_right _ _, le_max_right _ _⟩
  have hcont : ∀ p, ContinuousOn (f p) (Icc A' B' ×ℂ Icc (min y c') (max y c')) :=
    fun p => (hf p).continuousOn.mono hsub
  obtain ⟨F, hF, hFeq⟩ := C4a4.iterPrim_measurable_on_rect hab hlohi hfm hcont hz k
  have e : (fun p => ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) k p (x + y * I) * χ (p, x)) =
      fun p => ∫ x in A'..B', F (p, x + y * I) * χ (p, x) := by
    funext p
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    simp only [hFeq p _ (C4m.mem_line hx ⟨min_le_left _ _, le_max_left _ _⟩)]
  rw [e]
  exact stronglyMeasurable_line_integral_dep hF hχ A' B' y

/-- **Parameter-dependent adapter without the measurability hypothesis.** As
`C4e5.tendsto_iterPrim_ibp_dep`, with `hmeas` replaced by joint strong measurability of `f` and joint
measurability of `(p, x) ↦ (Φ p)^(N+1)(x)`. -/
theorem tendsto_iterPrim_ibp_dep {μ : Measure X}
    {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ h A' B' c'' : ℝ} {f : X → ℂ → ℂ} {K : X → ℝ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hK : ∀ p, 0 ≤ K p)
    (hfm : StronglyMeasurable (uncurry f))
    (hf : ∀ p, DifferentiableOn ℂ (f p) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hb : ∀ p, ∀ w ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hA' : A N < A') (hB' : B' < B N) (hx₀' : x₀ ∈ Icc A' B') (hch : c' ≤ h) (hh : h < c N)
    (hc''0 : 0 < c'') (hc'' : c'' < h)
    {Φ : X → ℝ → ℝ} (hΦ : ∀ p, ContDiff ℝ ∞ (Φ p)) (hsupp : ∀ p, tsupport (Φ p) ⊆ Ioo A' B')
    {Cχ : ℝ} (hCχ : ∀ p x, ‖((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ)‖ ≤ Cχ)
    (hint : Integrable K μ)
    (hΦm : Measurable (fun q : X × ℝ => iteratedDeriv (N + 1) (Φ q.1) q.2)) :
    Tendsto (fun y : ℝ => ∫ p, (∫ x : ℝ, f p (x + y * I) * (Φ p x : ℂ)) ∂μ) (𝓝[>] 0)
      (𝓝 ((-1) ^ (N + 1) * ∫ p,
        (∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + (0:ℝ) * I)
          * ((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ)) ∂μ)) := by
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (hA k).le
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (hB k).le
  have hcm : Antitone c := antitone_nat_of_succ_le fun k => (hc k).le
  have hA0 : A 0 < A' := (hAm (Nat.zero_le N)).trans_lt hA'
  have hB0 : B' < B 0 := hB'.trans_le (hBm (Nat.zero_le N))
  have hc0 : c'' < c 0 := (hc''.trans hh).trans_le (hcm (Nat.zero_le N))
  have hχ : Measurable (fun q : X × ℝ => ((iteratedDeriv (N + 1) (Φ q.1) q.2 : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp hΦm
  refine C4e5.tendsto_iterPrim_ibp_dep hA hB hc hc'0 hc' hx₀ hα hαN0 hαN hK hf hb hA' hB' hx₀' hch hh
    hc''0 hc'' hΦ hsupp hCχ hint ?_
  intro y hy
  have e : (fun p => ∫ x in A'..B', C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h p (x + y * I)
        * ((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ)) =
      fun p => ∫ x in A'..B', C4a.iterPrim f ((x₀ : ℂ) + c' * I) (N + 1) p (x + y * I)
        * ((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ) := by
    funext p
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hpos : 0 < ((x : ℂ) + y * I).im := by simpa using hy.1
    beta_reduce
    unfold C4ad.edgeExt
    rw [if_pos hpos]
  rw [e]
  exact (stronglyMeasurable_iterPrim_line_dep (χ := fun q : X × ℝ =>
    ((iteratedDeriv (N + 1) (Φ q.1) q.2 : ℝ) : ℂ)) hfm hf hc'0 (hc' 0) hA0 hB0 hx₀' hy.1
    (hy.2.trans hc0) hχ (N + 1)).aestronglyMeasurable

end C4e6
end C4e6part

section C4e35part
open Complex Set MeasureTheory Filter Topology

namespace C4e35

/-- **The derivative pairing of the real edge extension vanishes on the shear class.** Hypotheses as in
`C4e33.locallyIntegrable_edgeExt`, plus: for every `R` and every shear test `Φ` vanishing for parameters off
`[-R, R]`, the height-`y` pairing `∫_{[-R,R]} ∫ f p (x + y i) Φ p x dx dp` tends to `0` as `y → 0+`. Then the
pairing of `E (p, u) = edgeExt f (x₀ + c' i) N h p u` with `∂_u^(N+1) Φ` over `ℝ × ℝ` is `0` (the `hzero`
input of `C4e31.ae_eq_zero_on_halfStrip`). -/
theorem hzero_of_limits {N : ℕ} {c₀ c' x₀ α₀ h : ℝ} {f : ℝ → ℂ → ℂ}
    (hc'0 : 0 < c') (hc'h : c' ≤ h) (hhc : h < c₀)
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hfm : StronglyMeasurable (Function.uncurry f))
    (hf : ∀ p, ∀ R : ℝ, DifferentiableOn ℂ (f p) (Ioo (-R) R ×ℂ Ioo 0 c₀))
    (hbK : ∀ R : ℝ, ∃ K : ℝ → ℝ, (∀ p, 0 ≤ K p) ∧ LocallyIntegrable K ∧
      ∀ p, ∀ w ∈ Ioo (-R) R ×ℂ Ioo 0 c₀, ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hS2 : ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      Tendsto (fun y : ℝ => ∫ p in Icc (-R) R, (∫ x : ℝ, f p (x + y * I) * (Φ p x : ℂ)))
        (𝓝[>] 0) (𝓝 0)) :
    ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      ∫ q : ℝ × ℝ, C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h q.1 (q.2 : ℂ)
        * ((iteratedDeriv (N + 1) (Φ q.1) q.2 : ℝ) : ℂ) = 0 := by
  intro R Φ hΦ
  have hh0 : 0 < h := hc'0.trans_le hc'h
  obtain ⟨hs, ⟨a, b, hab⟩, ⟨M, hM⟩, hme⟩ := C4e13.shearClass_subset_testClass (N + 1) hΦ.1
  have hpar : ∀ p, p ∉ Icc (-R) R → ∀ u, Φ p u = 0 :=
    (show ∀ p, p ∉ Icc (-R) R → ∀ u, Φ p u = 0 from hΦ.2)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = |a| + |b| + |x₀| := ⟨_, rfl⟩
  obtain ⟨K, hK0, hKloc, hbR⟩ := hbK (S + 2)
  have ha1 := neg_abs_le a
  have hb2 := le_abs_self b
  have hx1 := neg_abs_le x₀
  have hx2 := le_abs_self x₀
  have hA0 := abs_nonneg a
  have hB0 := abs_nonneg b
  have hinv : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  have hA : ∀ k : ℕ, -(S + 2) + 1 - 1 / ((k : ℝ) + 1)
      < -(S + 2) + 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 1 / ((k : ℝ) + 1 + 1) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    push_cast
    linarith
  have hB : ∀ k : ℕ, (S + 2) - 1 + 1 / (((k + 1 : ℕ) : ℝ) + 1)
      < (S + 2) - 1 + 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 1 / ((k : ℝ) + 1 + 1) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    push_cast
    linarith
  have hcpos : 0 < c₀ - h := by linarith
  have hc : ∀ k : ℕ, h + (c₀ - h) / (((k + 1 : ℕ) : ℝ) + 2) < h + (c₀ - h) / ((k : ℝ) + 2) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (c₀ - h) / ((k : ℝ) + 1 + 2) < (c₀ - h) / ((k : ℝ) + 2) :=
      div_lt_div_of_pos_left hcpos (by positivity) (by linarith)
    push_cast
    linarith
  have hc' : ∀ k : ℕ, c' < h + (c₀ - h) / ((k : ℝ) + 2) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 0 < (c₀ - h) / ((k : ℝ) + 2) := div_pos hcpos (by positivity)
    linarith
  have hx₀ : ∀ k : ℕ, x₀ ∈ Ioo (-(S + 2) + 1 - 1 / ((k : ℝ) + 1)) ((S + 2) - 1 + 1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨h1, _⟩ := hinv k
    exact ⟨by linarith, by linarith⟩
  have hsub : Ioo (-(S + 2) + 1 - 1 / (((0 : ℕ) : ℝ) + 1)) ((S + 2) - 1 + 1 / (((0 : ℕ) : ℝ) + 1)) ×ℂ
      Ioo 0 (h + (c₀ - h) / (((0 : ℕ) : ℝ) + 2)) ⊆ Ioo (-(S + 2)) (S + 2) ×ℂ Ioo 0 c₀ := by
    intro w hw
    rw [mem_reProdIm] at hw ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hw
    norm_num at h1 h2 h4
    exact ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩
  obtain ⟨hN1, _⟩ := hinv N
  have hNc : h < h + (c₀ - h) / ((N : ℝ) + 2) := by
    have hk : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have : 0 < (c₀ - h) / ((N : ℝ) + 2) := div_pos hcpos (by positivity)
    linarith
  have hA' : -(S + 2) + 1 - 1 / ((N : ℝ) + 1) < -(S + 1) := by linarith
  have hB' : S + 1 < (S + 2) - 1 + 1 / ((N : ℝ) + 1) := by linarith
  have hx₀' : x₀ ∈ Icc (-(S + 1)) (S + 1) := ⟨by linarith, by linarith⟩
  have hAB : -(S + 1) ≤ S + 1 := hx₀'.1.trans hx₀'.2
  have hIcc : Icc a b ⊆ Ioo (-(S + 1)) (S + 1) := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hf0 : ∀ p, DifferentiableOn ℂ (f p) (Ioo (-(S + 2) + 1 - 1 / (((0 : ℕ) : ℝ) + 1))
      ((S + 2) - 1 + 1 / (((0 : ℕ) : ℝ) + 1)) ×ℂ Ioo 0 (h + (c₀ - h) / (((0 : ℕ) : ℝ) + 2))) :=
    fun p => (hf p (S + 2)).mono hsub
  have hb0 : ∀ p, ∀ w ∈ Ioo (-(S + 2) + 1 - 1 / (((0 : ℕ) : ℝ) + 1))
      ((S + 2) - 1 + 1 / (((0 : ℕ) : ℝ) + 1)) ×ℂ Ioo 0 (h + (c₀ - h) / (((0 : ℕ) : ℝ) + 2)),
      ‖f p w‖ ≤ K p * w.im ^ (-α₀) :=
    fun p w hw => hbR p w (hsub hw)
  have htsupp : ∀ p, tsupport (Φ p) ⊆ Ioo (-(S + 1)) (S + 1) := by
    intro p
    refine (closure_minimal ?_ isClosed_Icc).trans hIcc
    intro u hu
    by_contra hnot
    exact (Function.mem_support.1 hu) (hab p u hnot)
  have hCχ : ∀ p x, ‖((iteratedDeriv (N + 1) (Φ p) x : ℝ) : ℂ)‖ ≤ M := by
    intro p x
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hM p x
  have hlim := C4e6.tendsto_iterPrim_ibp_dep
    (μ := (volume : Measure ℝ).restrict (Icc (-R) R))
    (A := fun k : ℕ => -(S + 2) + 1 - 1 / ((k : ℝ) + 1))
    (B := fun k : ℕ => (S + 2) - 1 + 1 / ((k : ℝ) + 1))
    (c := fun k : ℕ => h + (c₀ - h) / ((k : ℝ) + 2)) (c' := c') (x₀ := x₀) (α₀ := α₀) (h := h)
    (c'' := h / 2) (K := K)
    hA hB hc hc'0 hc' hx₀ hα hαN0 hαN hK0 hfm hf0 hb0 hA' hB' hx₀' hc'h hNc (by linarith) (by linarith)
    hs htsupp hCχ (hKloc.integrableOn_isCompact isCompact_Icc) hme
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hlim
  have hE := C4e33.locallyIntegrable_edgeExt (x₀ := x₀) (N := N) hc'0 hc'h hhc hα hαN0 hαN hfm hf hbK
  exact C4e34.pairing_eq_zero_of_limits
    (E := fun q : ℝ × ℝ => C4ad.edgeExt f ((x₀ : ℂ) + c' * I) N h q.1 (q.2 : ℂ))
    hE hIcc hAB hab hpar hM hme (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hlim (hS2 R Φ hΦ)

end C4e35
end C4e35part


section C4e36part
open Complex Set MeasureTheory Filter Topology

namespace C4e36

/-- **Strip vanishing from box weights and vanishing boundary pairings.** If `f : ℝ → ℂ → ℂ` is jointly strongly
measurable, holomorphic in `w` on every box `(-R, R) × (0, c₀)`, bounded there by `K_R p · (Im w)^(-α₀)` with a
nonnegative locally integrable weight `K_R`, and its height pairings against every shear test tend to `0`, then for
almost every parameter `p`, `f p` vanishes on the half-strip `ℝ × (0, h)`. -/
theorem ae_eq_zero_of_limits {N : ℕ} {c₀ c' x₀ α₀ h : ℝ} {f : ℝ → ℂ → ℂ}
    (hc'0 : 0 < c') (hc'h : c' ≤ h) (hhc : h < c₀)
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hfm : StronglyMeasurable (Function.uncurry f))
    (hf : ∀ p, ∀ R : ℝ, DifferentiableOn ℂ (f p) (Ioo (-R) R ×ℂ Ioo 0 c₀))
    (hbK : ∀ R : ℝ, ∃ K : ℝ → ℝ, (∀ p, 0 ≤ K p) ∧ LocallyIntegrable K ∧
      ∀ p, ∀ w ∈ Ioo (-R) R ×ℂ Ioo 0 c₀, ‖f p w‖ ≤ K p * w.im ^ (-α₀))
    (hS2 : ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      Tendsto (fun y : ℝ => ∫ p in Icc (-R) R, (∫ x : ℝ, f p (x + y * I) * (Φ p x : ℂ)))
        (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h → f p w = 0 := by
  have hb : ∀ p, ∀ R : ℝ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ w ∈ Ioo (-R) R ×ℂ Ioo 0 c₀, ‖f p w‖ ≤ K * w.im ^ (-α₀) := by
    intro p R
    obtain ⟨K, hK0, _, hbR⟩ := hbK R
    exact ⟨K p, hK0 p, hbR p⟩
  exact C4e31.ae_eq_zero_on_halfStrip (x₀ := x₀) (N := N) hc'0 hc'h hhc hα hαN hf hb
    (C4e33.locallyIntegrable_edgeExt (x₀ := x₀) (N := N) hc'0 hc'h hhc hα hαN0 hαN hfm hf hbK)
    (C4e35.hzero_of_limits (x₀ := x₀) (N := N) hc'0 hc'h hhc hα hαN0 hαN hfm hf hbK hS2)

end C4e36
end C4e36part



section C4wpart
/-! # C4w: ℝ≥0∞ weight bound (C4t/C4u shape) ⇒ C4e36's `hbK` after a null-set cut (pure Mathlib)

C4t produces weights `K : ℝ → ℝ≥0∞` that are only a.e. finite. C4e36.ae_eq_zero_of_limits
needs, for every `R`, ONE real weight `K_R ≥ 0`, locally integrable on ℝ, with the bound for EVERY parameter `p`.
Fix: choose the weights for `R = n : ℕ`, let `B = ⋃ n, {K_n = ∞}` (measurable, null), and replace `f p` by `0` for
`p ∈ B`. The cut family `g` equals `f` a.e. in `p`, stays jointly strongly measurable and holomorphic, and satisfies
`hbK` with `K_R := (K_n ·).toReal`, `n ≥ R`. `hS2` and the conclusion transfer between `f` and `g` (a.e. equality). -/

open MeasureTheory Set Complex Filter
open scoped ENNReal Topology

namespace C4w

theorem cut_family {c₀ α₀ : ℝ} {f : ℝ → ℂ → ℂ}
    (hfm : StronglyMeasurable (Function.uncurry f))
    (hf : ∀ p, ∀ R : ℝ, DifferentiableOn ℂ (f p) (Ioo (-R) R ×ℂ Ioo 0 c₀))
    (hA : ∀ n : ℕ, ∃ K : ℝ → ℝ≥0∞, Measurable K ∧
      (∀ T : ℕ, ∫⁻ p in Icc (-(T : ℝ)) T, K p ≠ (∞ : ℝ≥0∞)) ∧
      ∀ p, ∀ w ∈ Ioo (-(n : ℝ)) n ×ℂ Ioo 0 c₀, ‖f p w‖ₑ ≤ ENNReal.ofReal (w.im ^ (-α₀)) * K p) :
    ∃ g : ℝ → ℂ → ℂ, (∀ᵐ p ∂(volume : Measure ℝ), g p = f p) ∧
      StronglyMeasurable (Function.uncurry g) ∧
      (∀ p, ∀ R : ℝ, DifferentiableOn ℂ (g p) (Ioo (-R) R ×ℂ Ioo 0 c₀)) ∧
      (∀ R : ℝ, ∃ K : ℝ → ℝ, (∀ p, 0 ≤ K p) ∧ LocallyIntegrable K ∧
        ∀ p, ∀ w ∈ Ioo (-R) R ×ℂ Ioo 0 c₀, ‖g p w‖ ≤ K p * w.im ^ (-α₀)) := by
  classical
  choose K hKm hKint hKb using hA
  set B : Set ℝ := ⋃ n, {p | K n p = (∞ : ℝ≥0∞)} with hB
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun n => hKm n (measurableSet_singleton (∞ : ℝ≥0∞))
  have hnull_n : ∀ n, (volume : Measure ℝ) {p | K n p = (∞ : ℝ≥0∞)} = 0 := by
    intro n
    have hT : ∀ T : ℕ, (volume : Measure ℝ) ({p | K n p = (∞ : ℝ≥0∞)} ∩ Icc (-(T : ℝ)) T) = 0 := by
      intro T
      have h1 := ae_lt_top (μ := (volume : Measure ℝ).restrict (Icc (-(T : ℝ)) T)) (hKm n) (hKint n T)
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc] at h1
      have hset : {a | ¬K n a < (∞ : ℝ≥0∞)} = {p | K n p = (∞ : ℝ≥0∞)} := by
        ext a; simp only [mem_setOf_eq, not_lt, top_le_iff]
      rw [hset] at h1
      exact h1
    refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null hT)
    obtain ⟨T, hT'⟩ := exists_nat_ge |p|
    exact mem_iUnion.2 ⟨T, hp, (abs_le.1 hT').1, (abs_le.1 hT').2⟩
  have hBnull : (volume : Measure ℝ) B = 0 := measure_iUnion_null hnull_n
  have hnotB : ∀ᵐ p ∂(volume : Measure ℝ), p ∉ B := by
    rw [ae_iff]
    have hset : {a | ¬a ∉ B} = B := by ext a; simp only [mem_setOf_eq, not_not]
    rw [hset]
    exact hBnull
  let g : ℝ → ℂ → ℂ := fun p w => if p ∈ B then 0 else f p w
  have hg_in : ∀ p, p ∈ B → g p = fun _ => 0 := by
    intro p hp; funext w; simp only [g, if_pos hp]
  have hg_out : ∀ p, p ∉ B → g p = f p := by
    intro p hp; funext w; simp only [g, if_neg hp]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hnotB] with p hp
    exact hg_out p hp
  · show StronglyMeasurable (fun q : ℝ × ℂ => if q.1 ∈ B then (0 : ℂ) else f q.1 q.2)
    exact StronglyMeasurable.ite (measurable_fst hBm) stronglyMeasurable_const hfm
  · intro p R
    by_cases hp : p ∈ B
    · rw [hg_in p hp]; exact differentiableOn_const 0
    · rw [hg_out p hp]; exact hf p R
  · intro R
    obtain ⟨n, hn⟩ := exists_nat_ge R
    refine ⟨fun p => (K n p).toReal, fun p => ENNReal.toReal_nonneg, ?_, ?_⟩
    · rw [locallyIntegrable_iff]
      intro k hk
      obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hk.isBounded
      obtain ⟨T, hT⟩ := exists_nat_ge r
      have hsub : k ⊆ Icc (-(T : ℝ)) T := by
        intro x hx
        have hx' := hr hx
        rw [Real.closedBall_eq_Icc] at hx'
        exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      refine IntegrableOn.mono_set ?_ hsub
      exact integrable_toReal_of_lintegral_ne_top (hKm n).aemeasurable (hKint n T)
    · intro p w hw
      have hw' : w ∈ Ioo (-(n : ℝ)) n ×ℂ Ioo 0 c₀ :=
        ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hw.2⟩
      have him : 0 < w.im := hw.2.1
      have hpos : 0 ≤ w.im ^ (-α₀) := Real.rpow_nonneg him.le _
      by_cases hp : p ∈ B
      · simp only [hg_in p hp, norm_zero]
        exact mul_nonneg ENNReal.toReal_nonneg hpos
      · have hKp : K n p ≠ (∞ : ℝ≥0∞) := fun h => hp (mem_iUnion.2 ⟨n, h⟩)
        rw [hg_out p hp]
        have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKp) (hKb n p w hw')
        rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos] at h2
        rw [mul_comm]
        exact h2

/-- `hS2`-type limits are the same for `f` and an a.e.-equal family `g`. -/
theorem pairing_congr {f g : ℝ → ℂ → ℂ} (hfg : ∀ᵐ p ∂(volume : Measure ℝ), g p = f p)
    (s : Set ℝ) (Φ : ℝ → ℝ → ℝ) :
    (fun y : ℝ => ∫ p in s, (∫ x : ℝ, g p (x + y * I) * (Φ p x : ℂ))) =
      (fun y : ℝ => ∫ p in s, (∫ x : ℝ, f p (x + y * I) * (Φ p x : ℂ))) := by
  funext y
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hfg] with p hp
  rw [hp]

/-- Strip vanishing transfers back from `g` to `f`. -/
theorem ae_vanish_congr {f g : ℝ → ℂ → ℂ} {h : ℝ} (hfg : ∀ᵐ p ∂(volume : Measure ℝ), g p = f p)
    (hg : ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h → g p w = 0) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h → f p w = 0 := by
  filter_upwards [hfg, hg] with p hp hgp
  rw [← hp]
  exact hgp

end C4w

end C4wpart

section C4e37part
/-! # C4e37: the strip theorem with the ℝ≥0∞ weight hypothesis of C4t/C4u (a.e. finite weights)
Same as C4e36.ae_eq_zero_of_limits, but `hbK` (real weights, bound for EVERY p) is replaced by `hA` (measurable
ℝ≥0∞ weights for R = n, finite lintegral on every [-T,T], bound in ‖·‖ₑ). Proof: C4w.cut_family gives an a.e.-equal
family g satisfying C4e36's hypotheses; hS2 and the conclusion transfer by C4w.pairing_congr / C4w.ae_vanish_congr. -/
open MeasureTheory Set Complex Filter
open scoped ENNReal Topology
namespace C4e37

theorem ae_eq_zero_of_enn {N : ℕ} {c₀ c' x₀ α₀ h : ℝ} {f : ℝ → ℂ → ℂ}
    (hc'0 : 0 < c') (hc'h : c' ≤ h) (hhc : h < c₀)
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hfm : StronglyMeasurable (Function.uncurry f))
    (hf : ∀ p, ∀ R : ℝ, DifferentiableOn ℂ (f p) (Ioo (-R) R ×ℂ Ioo 0 c₀))
    (hA : ∀ n : ℕ, ∃ K : ℝ → ℝ≥0∞, Measurable K ∧
      (∀ T : ℕ, ∫⁻ p in Icc (-(T : ℝ)) T, K p ≠ (∞ : ℝ≥0∞)) ∧
      ∀ p, ∀ w ∈ Ioo (-(n : ℝ)) n ×ℂ Ioo 0 c₀, ‖f p w‖ₑ ≤ ENNReal.ofReal (w.im ^ (-α₀)) * K p)
    (hS2 : ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      Tendsto (fun y : ℝ => ∫ p in Icc (-R) R, (∫ x : ℝ, f p (x + y * I) * (Φ p x : ℂ)))
        (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h → f p w = 0 := by
  obtain ⟨g, hfg, hgm, hgf, hgK⟩ := C4w.cut_family hfm hf hA
  have hS2g : ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      Tendsto (fun y : ℝ => ∫ p in Icc (-R) R, (∫ x : ℝ, g p (x + y * I) * (Φ p x : ℂ)))
        (𝓝[>] 0) (𝓝 0) := by
    intro R Φ hΦ
    rw [C4w.pairing_congr hfg (Icc (-R) R) Φ]
    exact hS2 R Φ hΦ
  exact C4w.ae_vanish_congr hfg
    (C4e36.ae_eq_zero_of_limits (x₀ := x₀) (N := N) hc'0 hc'h hhc hα hαN0 hαN hgm hgf hgK hS2g)

end C4e37
end C4e37part


section C4y2part
/-! # C4t: pointwise-in-parameter bound K(s)·(Im w)^(-α) from an (A)-shaped L¹ bound (camp 3, pure Mathlib)

Assembly of C4q (dyadic domination), C4p/C4r (disc sub-mean-value, shell bound) and C4s (Tonelli hint),
all copied unchanged below. Result: if F(·,s) is holomorphic on the upper half plane and, on every dyadic band,
∫_{Sset} ‖F(w,s)‖ ≤ K0·ρ^j, then there is K with ∫⁻ K < (∞ : ℝ≥0∞) and ‖F(w,s)‖ₑ ≤ (Im w)^(-α)·K(s) for
re w ∈ [a,b], 0 < Im w ≤ 1, whenever 2ρ < 2^α. -/
/-! # C4q: dyadic weighted sum turning an L¹-in-parameter bound into a pointwise bound (camp 3, pure Mathlib)

Gap: (A) bounds `∫_s ‖F(w,s)‖` for each fixed `w` (with `δ ≍ Im w`), while C4a6 needs
`‖F(w,s)‖ ≤ K(s) · (Im w)^(-α)` with ONE integrable `K` for all `w`. After the disc sub-mean-value (C4p) one has,
for each dyadic level `j`, a function `k j` with `∫⁻ k j ≤ C · r^j` (`r = 2^(N+1)` up to constants) and
`‖F(w,s)‖ ≤ k j s` whenever `Im w ∈ (2^-(j+1), 2^-j]`. This file proves the measure-theoretic bookkeeping:
`K := ∑' j, t^j * k j` is a.e.-measurable, has finite integral if `t * r < 1`, and dominates `t^j * k j`.
The real-number step `2^(α j) ≤ y^(-α)` for `y ≤ 2^-j` is `rpow_pow_le_rpow_neg`. No holomorphy here. -/

open MeasureTheory
open scoped ENNReal

namespace C4q

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- Weighted Tonelli bound. -/
theorem lintegral_weighted_tsum_le (k : ℕ → S → ℝ≥0∞) (hk : ∀ j, AEMeasurable (k j) μ)
    (w b : ℕ → ℝ≥0∞) (C : ℝ≥0∞) (hint : ∀ j, ∫⁻ s, k j s ∂μ ≤ C * b j) :
    ∫⁻ s, ∑' j, w j * k j s ∂μ ≤ C * ∑' j, w j * b j := by
  rw [lintegral_tsum (fun j => (hk j).const_mul (w j))]
  calc ∑' j, ∫⁻ s, w j * k j s ∂μ ≤ ∑' j, w j * (C * b j) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [lintegral_const_mul'' (w j) (hk j)]
        exact mul_le_mul_right (hint j) (w j)
    _ = C * ∑' j, w j * b j := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        ext j
        ring

/-- The dominating function is a.e.-measurable. -/
theorem aemeasurable_weighted_tsum (k : ℕ → S → ℝ≥0∞) (hk : ∀ j, AEMeasurable (k j) μ)
    (t : ℝ≥0∞) : AEMeasurable (fun s => ∑' j, t ^ j * k j s) μ :=
  AEMeasurable.ennreal_tsum fun j => (hk j).const_mul (t ^ j)

/-- Geometric case: finite integral when `t * r < 1`. -/
theorem lintegral_geom_tsum_lt_top (k : ℕ → S → ℝ≥0∞) (hk : ∀ j, AEMeasurable (k j) μ)
    {C r t : ℝ≥0∞} (hC : C ≠ (∞ : ℝ≥0∞)) (hint : ∀ j, ∫⁻ s, k j s ∂μ ≤ C * r ^ j) (htr : t * r < 1) :
    ∫⁻ s, ∑' j, t ^ j * k j s ∂μ < (∞ : ℝ≥0∞) := by
  refine (lintegral_weighted_tsum_le k hk (fun j => t ^ j) (fun j => r ^ j) C hint).trans_lt ?_
  have e : (fun j : ℕ => t ^ j * r ^ j) = fun j => (t * r) ^ j := by
    ext j
    rw [mul_pow]
  show C * ∑' j, t ^ j * r ^ j < (∞ : ℝ≥0∞)
  rw [e, ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top hC.lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt htr))

/-- Pointwise domination at level `j`. -/
theorem le_weighted_tsum (k : ℕ → S → ℝ≥0∞) (t : ℝ≥0∞) (j : ℕ) (s : S) {g : ℝ≥0∞}
    (hg : g ≤ k j s) : t ^ j * g ≤ ∑' i, t ^ i * k i s :=
  (mul_le_mul_right hg (t ^ j)).trans (ENNReal.le_tsum (f := fun i => t ^ i * k i s) j)

/-- Every `y ∈ (0,1]` lies in a dyadic shell `(2^-(j+1), 2^-j]`. -/
theorem exists_dyadic_index {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∃ j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) < y ∧ y ≤ (2 : ℝ)⁻¹ ^ j := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near ((one_le_inv₀ hy0).2 hy1) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n, ?_, ?_⟩
  · rw [inv_pow]
    exact (inv_lt_comm₀ (by positivity) hy0).2 h2
  · rw [inv_pow]
    exact (le_inv_comm₀ hy0 (by positivity)).2 h1

/-- Real step: on the shell `y ≤ 2^-j`, the weight `(2^α)^j` is at most `y^(-α)`. -/
theorem rpow_pow_le_rpow_neg {y α : ℝ} (j : ℕ) (hy : 0 < y) (hα : 0 ≤ α)
    (h : y ≤ (2 : ℝ)⁻¹ ^ j) : ((2 : ℝ) ^ α) ^ j ≤ y ^ (-α) := by
  have h1 : (2 : ℝ) ^ j ≤ y⁻¹ := by
    rw [inv_pow] at h
    exact (le_inv_comm₀ hy (by positivity)).1 h
  have e : ((2 : ℝ) ^ α) ^ j = ((2 : ℝ) ^ j) ^ α := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ α) j, ← Real.rpow_natCast (2 : ℝ) j,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  rw [e, Real.rpow_neg hy.le, ← Real.inv_rpow hy.le]
  exact Real.rpow_le_rpow (by positivity) h1 hα

/-- Assembly (abstract form of the K(s) lemma): if `‖F(w,s)‖ₑ ≤ k j s` whenever `im w` is in the `j`-th dyadic
shell, then `K s := ∑' j, t^j * k j s` satisfies `t^j * ‖F(w,s)‖ₑ ≤ K s` for every `w` with `0 < im w ≤ 1`,
for the shell index `j` of `im w`; and `∫⁻ K < (∞ : ℝ≥0∞)` when `t * r < 1`. -/
theorem dyadic_domination {E : Type*} [NormedAddCommGroup E] (F : ℂ → S → E)
    (k : ℕ → S → ℝ≥0∞) (hk : ∀ j, AEMeasurable (k j) μ) {C r t : ℝ≥0∞} (hC : C ≠ (∞ : ℝ≥0∞))
    (hint : ∀ j, ∫⁻ s, k j s ∂μ ≤ C * r ^ j) (htr : t * r < 1)
    (hshell : ∀ j : ℕ, ∀ w : ℂ, (2 : ℝ)⁻¹ ^ (j + 1) < w.im → w.im ≤ (2 : ℝ)⁻¹ ^ j →
      ∀ s, ‖F w s‖ₑ ≤ k j s) :
    AEMeasurable (fun s => ∑' j, t ^ j * k j s) μ ∧
    ∫⁻ s, ∑' j, t ^ j * k j s ∂μ < (∞ : ℝ≥0∞) ∧
    ∀ w : ℂ, 0 < w.im → w.im ≤ 1 → ∃ j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) < w.im ∧ w.im ≤ (2 : ℝ)⁻¹ ^ j ∧
      ∀ s, t ^ j * ‖F w s‖ₑ ≤ ∑' i, t ^ i * k i s := by
  refine ⟨aemeasurable_weighted_tsum k hk t, lintegral_geom_tsum_lt_top k hk hC hint htr, ?_⟩
  intro w h0 h1
  obtain ⟨j, hj1, hj2⟩ := exists_dyadic_index h0 h1
  exact ⟨j, hj1, hj2, fun s => le_weighted_tsum k t j s (hshell j w hj1 hj2 s)⟩

end C4q
/-! # C4p: area sub-mean-value inequality for holomorphic functions (camp 3, pure Mathlib)

`‖f c‖` is at most the average of `‖f‖` over the disc `ball c r`, for `f` complex differentiable on the disc
and continuous on its closure. Mathlib (pin 0df444a) has the CIRCLE mean value property
(`DiffContOnCl.circleAverage`); the disc version below integrates it over radii in polar coordinates.
Used to turn an `L¹`-in-parameter bound on `∫ ‖F(z, s)‖ ds` into a pointwise-in-`w` bound `K(s) · (Im w)^(-α)`. -/

open MeasureTheory Set Real Metric
open scoped ENNReal

namespace C4p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Circle sub-mean-value: `‖f c‖ ≤ circleAverage ‖f‖ c ρ`. -/
theorem norm_le_circleAverage_norm {f : ℂ → E} {c : ℂ} {ρ : ℝ}
    (hf : DiffContOnCl ℂ f (ball c |ρ|)) :
    ‖f c‖ ≤ circleAverage (fun w => ‖f w‖) c ρ := by
  rw [← hf.circleAverage, circleAverage_def, circleAverage_def, norm_smul, smul_eq_mul]
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hinv : ‖(2 * π)⁻¹‖ = (2 * π)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hinv]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm h2π)
    (by positivity)

/-- The same on the symmetric angle interval: `2π ‖f c‖ ≤ ∫_{-π}^{π} ‖f (circleMap c ρ θ)‖ dθ`. -/
theorem two_pi_mul_norm_le {f : ℂ → E} {c : ℂ} {ρ : ℝ}
    (hf : DiffContOnCl ℂ f (ball c |ρ|)) :
    2 * π * ‖f c‖ ≤ ∫ θ in (-π)..π, ‖f (circleMap c ρ θ)‖ := by
  have hshift : ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap c ρ (θ + -π))‖
      = ∫ θ in (-π)..π, ‖f (circleMap c ρ θ)‖ := by
    calc ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap c ρ (θ + -π))‖
        = ∫ θ in (0 + -π)..(2 * π + -π), ‖f (circleMap c ρ θ)‖ :=
          intervalIntegral.integral_comp_add_right (fun θ => ‖f (circleMap c ρ θ)‖) (-π)
      _ = ∫ θ in (-π)..π, ‖f (circleMap c ρ θ)‖ := by congr 1 <;> ring
  have h : ‖f c‖ ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap c ρ (θ + -π))‖ := by
    have h0 := norm_le_circleAverage_norm hf
    rw [circleAverage_eq_integral_add (-π), smul_eq_mul] at h0
    exact h0
  rw [hshift] at h
  have hπ : (0 : ℝ) < 2 * π := by positivity
  calc 2 * π * ‖f c‖ ≤ 2 * π * ((2 * π)⁻¹ * ∫ θ in (-π)..π, ‖f (circleMap c ρ θ)‖) :=
        mul_le_mul_of_nonneg_left h hπ.le
    _ = ∫ θ in (-π)..π, ‖f (circleMap c ρ θ)‖ := by field_simp

/-- Polar coordinates centred at `c` agree with `circleMap`. -/
theorem add_polarCoord_symm (c : ℂ) (p : ℝ × ℝ) :
    c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  push_cast
  ring

/-- Area sub-mean-value inequality (lintegral form, no integrability side conditions):
`π r² ‖f c‖ ≤ ∫⁻_{ball c r} ‖f‖`. -/
theorem ofReal_mul_norm_le_lintegral {f : ℂ → E} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball c r)) :
    ENNReal.ofReal (π * r ^ 2 * ‖f c‖) ≤ ∫⁻ w in ball c r, ‖f w‖ₑ := by
  set g : ℂ → ℝ≥0∞ := (ball c r).indicator (fun w => ‖f w‖ₑ) with hg
  have hcont : ContinuousOn f (closedBall c r) := by
    simpa [closure_ball c hr.ne'] using hf.continuousOn
  -- 1. translate and pass to polar coordinates
  have step1 : ∫⁻ w in ball c r, ‖f w‖ₑ
      = ∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 • g (c + Complex.polarCoord.symm p) := by
    rw [← lintegral_indicator measurableSet_ball, ← hg]
    exact (lintegral_add_left_eq_self g c).symm.trans
      (Complex.lintegral_comp_polarCoord_symm (fun w => g (c + w))).symm
  -- 2. restrict to radii < r, where the indicator is the value
  have hsub : Ioo (0 : ℝ) r ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target := by
    intro p hp; exact ⟨hp.1.1, hp.2⟩
  have step2 : ∫⁻ p in Ioo (0 : ℝ) r ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * ‖f (circleMap c p.1 p.2)‖ₑ
      ≤ ∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 • g (c + Complex.polarCoord.symm p) := by
    calc _ = ∫⁻ p in Ioo (0 : ℝ) r ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 • g (c + Complex.polarCoord.symm p) := by
          refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) ?_
          intro p hp
          show ENNReal.ofReal p.1 * ‖f (circleMap c p.1 p.2)‖ₑ
            = ENNReal.ofReal p.1 • g (c + Complex.polarCoord.symm p)
          have hmem : c + Complex.polarCoord.symm p ∈ ball c r := by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
              abs_of_pos hp.1.1]
            exact hp.1.2
          rw [hg, indicator_of_mem hmem, add_polarCoord_symm, smul_eq_mul]
      _ ≤ _ := lintegral_mono_set hsub
  -- 3. the circle inequality for each radius
  have hcircρ : ∀ ρ ∈ Ioo (0 : ℝ) r, Continuous fun θ => f (circleMap c ρ θ) := by
    intro ρ hρ
    exact (hcont.mono (closedBall_subset_closedBall hρ.2.le)).comp_continuous
      (continuous_circleMap c ρ) (fun θ => circleMap_mem_closedBall c hρ.1.le θ)
  have hrad : ∀ ρ ∈ Ioo (0 : ℝ) r,
      ENNReal.ofReal (2 * π * ‖f c‖) ≤ ∫⁻ θ in Ioo (-π) π, ‖f (circleMap c ρ θ)‖ₑ := by
    intro ρ hρ
    have hfρ : DiffContOnCl ℂ f (ball c |ρ|) := by
      rw [abs_of_pos hρ.1]; exact hf.mono (ball_subset_ball hρ.2.le)
    have hc := (hcircρ ρ hρ).norm
    calc ENNReal.ofReal (2 * π * ‖f c‖)
        ≤ ENNReal.ofReal (∫ θ in (-π)..π, ‖f (circleMap c ρ θ)‖) :=
          ENNReal.ofReal_le_ofReal (two_pi_mul_norm_le hfρ)
      _ = ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal ‖f (circleMap c ρ θ)‖ := by
          rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
            ofReal_integral_eq_lintegral_ofReal
              (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (ae_of_all _ fun _ => norm_nonneg _)]
      _ = ∫⁻ θ in Ioo (-π) π, ‖f (circleMap c ρ θ)‖ₑ := by
          rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
          simp only [ofReal_norm_eq_enorm]
  -- 4. Tonelli on the rectangle of radii and angles
  have hjoint : ContinuousOn (fun p : ℝ × ℝ => f (circleMap c p.1 p.2))
      (Ioo (0 : ℝ) r ×ˢ Ioo (-π) π) := by
    have hcm : Continuous fun p : ℝ × ℝ => circleMap c p.1 p.2 := by
      unfold circleMap; fun_prop
    refine hcont.comp hcm.continuousOn ?_
    intro p hp
    exact closedBall_subset_closedBall hp.1.2.le (circleMap_mem_closedBall c hp.1.1.le p.2)
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * ‖f (circleMap c p.1 p.2)‖ₑ)
      (((volume : Measure ℝ).restrict (Ioo 0 r)).prod ((volume : Measure ℝ).restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    exact (measurable_fst.ennreal_ofReal.aemeasurable).mul
      (hjoint.enorm.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo))
  have hr2 : ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal ρ = ENNReal.ofReal (r ^ 2 / 2) := by
    have hint : IntegrableOn (fun ρ : ℝ => ρ) (Ioo (0 : ℝ) r) :=
      (continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := r)).mono_set Ioo_subset_Icc_self
    have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo (0 : ℝ) r)] fun ρ : ℝ => ρ :=
      (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => hx.1.le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, integral_id]
    congr 1; ring
  have step3 : ENNReal.ofReal (π * r ^ 2 * ‖f c‖)
      ≤ ∫⁻ p in Ioo (0 : ℝ) r ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * ‖f (circleMap c p.1 p.2)‖ₑ := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, lintegral_prod _ hmeas]
    calc ENNReal.ofReal (π * r ^ 2 * ‖f c‖)
        = (∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal ρ) * ENNReal.ofReal (2 * π * ‖f c‖) := by
          rw [hr2, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ = ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal ρ * ENNReal.ofReal (2 * π * ‖f c‖) :=
          (lintegral_mul_const _ measurable_id.ennreal_ofReal).symm
      _ ≤ ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-π) π, ‖f (circleMap c ρ θ)‖ₑ :=
          setLIntegral_mono' measurableSet_Ioo fun ρ hρ => mul_le_mul_right (hrad ρ hρ) _
      _ = ∫⁻ ρ in Ioo (0 : ℝ) r, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * ‖f (circleMap c ρ θ)‖ₑ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
          exact (lintegral_const_mul _ ((hcircρ ρ hρ).enorm.measurable)).symm
  exact step3.trans (step2.trans_eq step1.symm)

end C4p


/-! ## C4r: per-parameter shell bound (disc average ≤ band average), the `hshell` input of C4q.dyadic_domination -/

namespace C4r

open MeasureTheory Set Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A disc inside a closed coordinate box. -/
theorem ball_subset_box {w : ℂ} {ρ a b lo hi : ℝ} (ha : a ≤ w.re - ρ) (hb : w.re + ρ ≤ b)
    (hlo : lo ≤ w.im - ρ) (hhi : w.im + ρ ≤ hi) :
    ball w ρ ⊆ {w' : ℂ | a ≤ w'.re ∧ w'.re ≤ b ∧ lo ≤ w'.im ∧ w'.im ≤ hi} := by
  intro w' hw'
  rw [mem_ball, dist_eq_norm] at hw'
  have h1 := Complex.abs_re_le_norm (w' - w)
  have h2 := Complex.abs_im_le_norm (w' - w)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  obtain ⟨h1a, h1b⟩ := abs_lt.1 (h1.trans_lt hw')
  obtain ⟨h2a, h2b⟩ := abs_lt.1 (h2.trans_lt hw')
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Disc sub-mean-value, enlarged to any set containing the disc:
`‖f w‖ₑ ≤ (π ρ²)⁻¹ · ∫⁻_band ‖f‖ₑ`. -/
theorem enorm_le_band {f : ℂ → E} {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : DiffContOnCl ℂ f (ball w ρ))
    {band : Set ℂ} (hsub : ball w ρ ⊆ band) :
    ‖f w‖ₑ ≤ (ENNReal.ofReal (Real.pi * ρ ^ 2))⁻¹ * ∫⁻ w' in band, ‖f w'‖ₑ := by
  have hpos : 0 < Real.pi * ρ ^ 2 := by positivity
  have h0 : ENNReal.ofReal (Real.pi * ρ ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hpos
  have key : ENNReal.ofReal (Real.pi * ρ ^ 2) * ‖f w‖ₑ ≤ ∫⁻ w' in band, ‖f w'‖ₑ := by
    have h := C4p.ofReal_mul_norm_le_lintegral hρ hf
    rw [ENNReal.ofReal_mul hpos.le, ofReal_norm] at h
    exact h.trans (lintegral_mono_set hsub)
  calc ‖f w‖ₑ = (ENNReal.ofReal (Real.pi * ρ ^ 2))⁻¹ * (ENNReal.ofReal (Real.pi * ρ ^ 2) * ‖f w‖ₑ) :=
        (ENNReal.inv_mul_cancel_left h0 ENNReal.ofReal_ne_top).symm
    _ ≤ _ := mul_le_mul_right key _

/-- Shell form used by C4q: level `j` (`y_j = 2^-j`), radius `ρ_j = y_j/4`, band
`[a-1, b+1] × [y_j/4, 5 y_j/4]`. If `F(·,s)` is holomorphic on the upper half plane, then for every `w` with
`re w ∈ [a, b]` and `im w ∈ (y_j/2, y_j]`: `‖F w s‖ₑ ≤ (π ρ_j²)⁻¹ · ∫⁻_{band_j} ‖F(·,s)‖ₑ`. -/
theorem shell_bound {S : Type*} (F : ℂ → S → E)
    (hF : ∀ s, DifferentiableOn ℂ (fun w => F w s) {w : ℂ | 0 < w.im}) {a b : ℝ} (j : ℕ) (s : S)
    {w : ℂ} (hre1 : a ≤ w.re) (hre2 : w.re ≤ b)
    (him1 : (2 : ℝ)⁻¹ ^ (j + 1) < w.im) (him2 : w.im ≤ (2 : ℝ)⁻¹ ^ j) :
    ‖F w s‖ₑ ≤ (ENNReal.ofReal (Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2))⁻¹ *
      ∫⁻ w' in {w' : ℂ | a - 1 ≤ w'.re ∧ w'.re ≤ b + 1 ∧
        (2 : ℝ)⁻¹ ^ j / 4 ≤ w'.im ∧ w'.im ≤ 5 * (2 : ℝ)⁻¹ ^ j / 4}, ‖F w' s‖ₑ := by
  set y : ℝ := (2 : ℝ)⁻¹ ^ j with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hhalf : (2 : ℝ)⁻¹ ^ (j + 1) = y / 2 := by rw [pow_succ, hy]; ring
  rw [hhalf] at him1
  have hρ : 0 < y / 4 := by positivity
  have hsub : ball w (y / 4) ⊆ {w' : ℂ | a - 1 ≤ w'.re ∧ w'.re ≤ b + 1 ∧
      y / 4 ≤ w'.im ∧ w'.im ≤ 5 * y / 4} :=
    ball_subset_box (by linarith) (by linarith) (by linarith) (by linarith)
  have hupper : closedBall w (y / 4) ⊆ {w : ℂ | 0 < w.im} := by
    intro w' hw'
    rw [mem_closedBall, dist_eq_norm] at hw'
    have h2 := Complex.abs_im_le_norm (w' - w)
    rw [Complex.sub_im] at h2
    have := (abs_le.1 (h2.trans hw')).1
    show 0 < w'.im
    linarith
  have hd : DiffContOnCl ℂ (fun w => F w s) (ball w (y / 4)) :=
    (hF s).diffContOnCl_ball hupper
  exact enorm_le_band hρ hd hsub

end C4r
/-! # C4s: the `hint` input of C4q from an (A)-shaped bound (camp 3, pure Mathlib)

(A) gives, for every `w'` in a band, `IntegrableOn (F w') Sset` and `∫ s in Sset, ‖F w' s‖ ≤ B`. With
`k s := c * ∫⁻ w' in band, ‖F w' s‖ₑ` (C4r's shell function, `c = (π ρ²)⁻¹`) Tonelli gives
`∫⁻ s in Sset, k s ≤ c * (ofReal B * volume band)`. -/

open MeasureTheory Set
open scoped ENNReal

namespace C4s

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] {μ : Measure S} [SFinite μ]

/-- Bochner bound ⇒ lintegral bound. -/
theorem lintegral_enorm_le_ofReal {f : S → E} {B : ℝ} (hf : Integrable f μ) (hB : ∫ s, ‖f s‖ ∂μ ≤ B) :
    ∫⁻ s, ‖f s‖ₑ ∂μ ≤ ENNReal.ofReal B := by
  rw [← ofReal_integral_norm_eq_lintegral_enorm hf]
  exact ENNReal.ofReal_le_ofReal hB

/-- Tonelli over the band. -/
theorem lintegral_band_le (F : ℂ → S → E) {band : Set ℂ} (hband : MeasurableSet band)
    (hmeas : AEMeasurable (fun p : S × ℂ => ‖F p.2 p.1‖ₑ) (μ.prod (volume.restrict band)))
    {B : ℝ≥0∞} (hB : ∀ w ∈ band, ∫⁻ s, ‖F w s‖ₑ ∂μ ≤ B) :
    ∫⁻ s, (∫⁻ w in band, ‖F w s‖ₑ) ∂μ ≤ B * volume band := by
  rw [lintegral_lintegral_swap (f := fun s w => ‖F w s‖ₑ) hmeas]
  calc ∫⁻ w in band, ∫⁻ s, ‖F w s‖ₑ ∂μ ≤ ∫⁻ _ in band, B := setLIntegral_mono' hband hB
    _ = B * volume band := setLIntegral_const band B

/-- The `hint` of C4q for one level, (A)-shaped hypotheses on the restricted parameter measure. -/
theorem shell_hint (F : ℂ → S → E) {band : Set ℂ} (hband : MeasurableSet band) {Sset : Set S}
    (hmeas : AEMeasurable (fun p : S × ℂ => ‖F p.2 p.1‖ₑ) ((μ.restrict Sset).prod (volume.restrict band)))
    {B : ℝ} (hint : ∀ w ∈ band, IntegrableOn (F w) Sset μ)
    (hbd : ∀ w ∈ band, ∫ s in Sset, ‖F w s‖ ∂μ ≤ B) (c : ℝ≥0∞) (hc : c ≠ (∞ : ℝ≥0∞)) :
    ∫⁻ s in Sset, c * (∫⁻ w in band, ‖F w s‖ₑ) ∂μ ≤ c * (ENNReal.ofReal B * volume band) := by
  rw [lintegral_const_mul' c _ hc]
  gcongr
  exact lintegral_band_le (μ := μ.restrict Sset) F hband hmeas
    (fun w hw => lintegral_enorm_le_ofReal (hint w hw) (hbd w hw))

end C4s

/-! ## C4t: assembly -/

namespace C4t

open MeasureTheory Set
open scoped ENNReal

/-- The `j`-th dyadic band `[a-1, b+1] × [y_j/4, 5 y_j/4]`, `y_j = 2^-j` (the set in C4r.shell_bound). -/
def band (a b : ℝ) (j : ℕ) : Set ℂ :=
  {w' : ℂ | a - 1 ≤ w'.re ∧ w'.re ≤ b + 1 ∧
    (2 : ℝ)⁻¹ ^ j / 4 ≤ w'.im ∧ w'.im ≤ 5 * (2 : ℝ)⁻¹ ^ j / 4}

theorem band_eq_preimage (a b : ℝ) (j : ℕ) :
    band a b j = Complex.measurableEquivRealProd ⁻¹'
      (Icc (a - 1) (b + 1) ×ˢ Icc ((2 : ℝ)⁻¹ ^ j / 4) (5 * (2 : ℝ)⁻¹ ^ j / 4)) := by
  ext w
  simp only [band, mem_setOf_eq, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Icc]
  tauto

theorem measurableSet_band (a b : ℝ) (j : ℕ) : MeasurableSet (band a b j) := by
  rw [band_eq_preimage]
  exact Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem volume_band (a b : ℝ) (j : ℕ) :
    volume (band a b j) = ENNReal.ofReal (b + 1 - (a - 1)) *
      ENNReal.ofReal (5 * (2 : ℝ)⁻¹ ^ j / 4 - (2 : ℝ)⁻¹ ^ j / 4) := by
  rw [band_eq_preimage, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

/-- The constant of one level: `c_j · (K0 ρ^j) · vol(band_j) = C · (2ρ)^j`, `C = 16 K0 (b-a+2)/π`. -/
theorem level_const {a b K0 ρ : ℝ} (hab : a ≤ b) (hK0 : 0 ≤ K0) (hρ : 0 < ρ) (j : ℕ) :
    (ENNReal.ofReal (Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2))⁻¹ *
      (ENNReal.ofReal (K0 * ρ ^ j) * volume (band a b j)) =
    ENNReal.ofReal (16 * K0 * (b - a + 2) / Real.pi) * ENNReal.ofReal (2 * ρ) ^ j := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hy0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
  have h2 : (2 : ℝ) ^ j = ((2 : ℝ)⁻¹ ^ j)⁻¹ := by rw [inv_pow, inv_inv]
  have hX : 0 < Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2 := by positivity
  have e1 : (ENNReal.ofReal (Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2))⁻¹ =
      ENNReal.ofReal (Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2)⁻¹ := (ENNReal.ofReal_inv_of_pos hX).symm
  have e2 : ENNReal.ofReal (2 * ρ) ^ j = ENNReal.ofReal ((2 * ρ) ^ j) :=
    (ENNReal.ofReal_pow (by positivity) j).symm
  have hL1 : (0 : ℝ) ≤ b + 1 - (a - 1) := by linarith
  have hKr : (0 : ℝ) ≤ K0 * ρ ^ j := by positivity
  have hXi : (0 : ℝ) ≤ (Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2)⁻¹ := (inv_pos.2 hX).le
  have hC : (0 : ℝ) ≤ 16 * K0 * (b - a + 2) / Real.pi := by
    have : (0 : ℝ) ≤ b - a + 2 := by linarith
    positivity
  rw [volume_band, e1, e2, ← ENNReal.ofReal_mul hL1, ← ENNReal.ofReal_mul hKr, ← ENNReal.ofReal_mul hXi,
    ← ENNReal.ofReal_mul hC]
  congr 1
  rw [mul_pow, h2]
  generalize (2 : ℝ)⁻¹ ^ j = y at hy0 ⊢
  have hy' : y ≠ 0 := hy0.ne'
  have hpi' : Real.pi ≠ 0 := hpi.ne'
  field_simp
  ring

/-- Main assembly. `Sset` = the local `s`-region of (A); `hmeas`, `hint`, `hbd` are (A)'s three inputs per band. -/
theorem pointwise_domination {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {μ : Measure S} [SFinite μ] (F : ℂ → S → E)
    (hF : ∀ s, DifferentiableOn ℂ (fun w => F w s) {w : ℂ | 0 < w.im})
    {a b : ℝ} (hab : a ≤ b) (Sset : Set S)
    (hmeas : ∀ j, AEMeasurable (fun p : S × ℂ => ‖F p.2 p.1‖ₑ)
      ((μ.restrict Sset).prod (volume.restrict (band a b j))))
    (hint : ∀ j, ∀ w ∈ band a b j, IntegrableOn (F w) Sset μ)
    {K0 ρ : ℝ} (hK0 : 0 ≤ K0) (hρ : 0 < ρ)
    (hbd : ∀ j, ∀ w ∈ band a b j, ∫ s in Sset, ‖F w s‖ ∂μ ≤ K0 * ρ ^ j)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * ρ < (2 : ℝ) ^ α) :
    ∃ K : S → ℝ≥0∞, AEMeasurable K (μ.restrict Sset) ∧ ∫⁻ s in Sset, K s ∂μ < (∞ : ℝ≥0∞) ∧
      ∀ w : ℂ, a ≤ w.re → w.re ≤ b → 0 < w.im → w.im ≤ 1 →
        ∀ s, ‖F w s‖ₑ ≤ ENNReal.ofReal (w.im ^ (-α)) * K s := by
  classical
  set c : ℕ → ℝ≥0∞ := fun j => (ENNReal.ofReal (Real.pi * ((2 : ℝ)⁻¹ ^ j / 4) ^ 2))⁻¹ with hc
  set k : ℕ → S → ℝ≥0∞ := fun j s => c j * ∫⁻ w' in band a b j, ‖F w' s‖ₑ with hk
  set F' : ℂ → S → E := fun w s => if a ≤ w.re ∧ w.re ≤ b then F w s else 0 with hF'
  have hcfin : ∀ j, c j ≠ (∞ : ℝ≥0∞) := fun j => by
    simp only [hc, ne_eq, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hkm : ∀ j, AEMeasurable (k j) (μ.restrict Sset) := fun j =>
    ((hmeas j).lintegral_prod_right').const_mul (c j)
  have hkint : ∀ j, ∫⁻ s in Sset, k j s ∂μ ≤
      ENNReal.ofReal (16 * K0 * (b - a + 2) / Real.pi) * ENNReal.ofReal (2 * ρ) ^ j := by
    intro j
    rw [← level_const hab hK0 hρ j]
    exact C4s.shell_hint F (measurableSet_band a b j) (hmeas j) (hint j) (hbd j) (c j) (hcfin j)
  have hshell : ∀ j : ℕ, ∀ w : ℂ, (2 : ℝ)⁻¹ ^ (j + 1) < w.im → w.im ≤ (2 : ℝ)⁻¹ ^ j →
      ∀ s, ‖F' w s‖ₑ ≤ k j s := by
    intro j w h1 h2 s
    by_cases hw : a ≤ w.re ∧ w.re ≤ b
    · simp only [hF', if_pos hw]
      exact C4r.shell_bound F hF j s hw.1 hw.2 h1 h2
    · simp only [hF', if_neg hw, enorm_zero]
      exact zero_le
  have h2α : 0 < (2 : ℝ) ^ α := by positivity
  have htr : ENNReal.ofReal ((2 : ℝ) ^ α)⁻¹ * ENNReal.ofReal (2 * ρ) < 1 := by
    rw [← ENNReal.ofReal_mul (p := ((2 : ℝ) ^ α)⁻¹) (by positivity), ENNReal.ofReal_lt_one, inv_mul_lt_iff₀ h2α, mul_one]
    exact hα
  obtain ⟨hKm, hKint, hdom⟩ := C4q.dyadic_domination (μ := μ.restrict Sset) F' k hkm
    ENNReal.ofReal_ne_top hkint htr hshell
  refine ⟨_, hKm, hKint, ?_⟩
  intro w hre1 hre2 him0 him1 s
  obtain ⟨j, hj1, hj2, hjs⟩ := hdom w him0 him1
  have hw : a ≤ w.re ∧ w.re ≤ b := ⟨hre1, hre2⟩
  have hjs' := hjs s
  simp only [hF', if_pos hw] at hjs'
  set q : ℝ := ((2 : ℝ) ^ α) ^ j with hq
  have hq0 : 0 < q := by positivity
  have ht : ENNReal.ofReal ((2 : ℝ) ^ α)⁻¹ ^ j = ENNReal.ofReal q⁻¹ := by
    rw [← ENNReal.ofReal_pow (p := ((2 : ℝ) ^ α)⁻¹) (by positivity), hq, inv_pow]
  rw [ht] at hjs'
  calc ‖F w s‖ₑ = ENNReal.ofReal q * (ENNReal.ofReal q⁻¹ * ‖F w s‖ₑ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hq0.le, mul_inv_cancel₀ hq0.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal q * ∑' i, ENNReal.ofReal ((2 : ℝ) ^ α)⁻¹ ^ i * k i s := by gcongr
    _ ≤ ENNReal.ofReal (w.im ^ (-α)) * ∑' i, ENNReal.ofReal ((2 : ℝ) ^ α)⁻¹ ^ i * k i s := by
        gcongr ?_ * _
        exact ENNReal.ofReal_le_ofReal (C4q.rpow_pow_le_rpow_neg j him0 hα0 hj2)

end C4t


/-! ## C4y2: LOCAL (A)-type integrated bound ⇒ the local weight family `hloc`, via C4t.pointwise_domination
Same as an earlier draft, but the hypothesis `hA` is only asked on bounded windows
`-(n+1) ≤ re w ≤ n+1, 0 < im w ≤ 2` (with the constant allowed to depend on `n` and `T`).
This is the form the temperate-growth hypothesis (A) actually gives: its constant depends on a bound `R`
for the complex arguments, and it only covers imaginary separations up to 1 (larger separations are handled
by using separation parameter 1, at the cost of a constant). C4t only evaluates the bound on dyadic bands
`band (-n) n j ⊆ [-(n+1), n+1] × (0, 5/4]`, so nothing outside that window is needed.
Instance: S = ℝ (the parameter p), μ = volume, Sset = [-T,T], F w s := f s w, a = -n, b = n, ρ = 2^N, K0' = K0·4^N.
C4t needs holomorphy of each `f p` on the whole upper half-plane. -/

namespace C4y2

open MeasureTheory Set Complex
open scoped ENNReal

theorem inv_pow_le {N j : ℕ} {t : ℝ} (ht : (2 : ℝ)⁻¹ ^ j / 4 ≤ t) :
    (t ^ N)⁻¹ ≤ 4 ^ N * ((2 : ℝ) ^ N) ^ j := by
  have h0 : 0 < (2 : ℝ)⁻¹ ^ j / 4 := by positivity
  have h1 : (((2 : ℝ)⁻¹ ^ j / 4) ^ N)⁻¹ = 4 ^ N * ((2 : ℝ) ^ N) ^ j := by
    have : (2 : ℝ)⁻¹ ^ j / 4 = ((2 : ℝ) ^ j * 4)⁻¹ := by rw [inv_pow, mul_inv, div_eq_mul_inv]
    rw [this, inv_pow, inv_inv]
    ring
  calc (t ^ N)⁻¹ ≤ (((2 : ℝ)⁻¹ ^ j / 4) ^ N)⁻¹ := by gcongr
    _ = 4 ^ N * ((2 : ℝ) ^ N) ^ j := h1

theorem two_mul_lt {N : ℕ} {α : ℝ} (hα : (N : ℝ) + 1 < α) : 2 * (2 : ℝ) ^ N < (2 : ℝ) ^ α := by
  have h : (2 : ℝ) * 2 ^ N = (2 : ℝ) ^ ((N : ℝ) + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one, mul_comm]
  rw [h]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα

/-- The top of every dyadic band lies below imaginary part 2. -/
theorem band_top_le_two (j : ℕ) : 5 * (2 : ℝ)⁻¹ ^ j / 4 ≤ 2 := by
  have h : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- Membership in a dyadic band of `[-n, n]` puts `w` in the window `[-(n+1), n+1] × (0, 2]`. -/
theorem mem_window_of_mem_band {n : ℝ} {j : ℕ} {w : ℂ} (hw : w ∈ C4t.band (-n) n j) :
    -(n + 1) ≤ w.re ∧ w.re ≤ n + 1 ∧ 0 < w.im ∧ w.im ≤ 2 ∧ (2 : ℝ)⁻¹ ^ j / 4 ≤ w.im := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hpos : 0 < (2 : ℝ)⁻¹ ^ j / 4 := by positivity
  refine ⟨by linarith, h2, lt_of_lt_of_le hpos h3, le_trans h4 (band_top_le_two j), h3⟩

/-- Local (A)-type bound (only on bounded windows) ⇒ local weights with finite integral on `[-T,T]`. -/
theorem hloc_of_A_local {c₀ α₀ : ℝ} {f : ℝ → ℂ → ℂ} (hc₀ : c₀ ≤ 1)
    (hfm : StronglyMeasurable (Function.uncurry f))
    (hF : ∀ p, DifferentiableOn ℂ (f p) {w : ℂ | 0 < w.im})
    {N : ℕ} (hα : (N : ℝ) + 1 < α₀)
    (hA : ∀ n T : ℕ, ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ w : ℂ, -((n : ℝ) + 1) ≤ w.re → w.re ≤ (n : ℝ) + 1 →
      0 < w.im → w.im ≤ 2 →
      IntegrableOn (fun s => f s w) (Icc (-(T : ℝ)) T) ∧
      ∫ s in Icc (-(T : ℝ)) T, ‖f s w‖ ≤ K0 * (w.im ^ N)⁻¹) :
    ∀ n T : ℕ, ∃ K : ℝ → ℝ≥0∞, (∫⁻ p in Icc (-(T : ℝ)) T, K p ≠ (∞ : ℝ≥0∞)) ∧
      ∀ p ∈ Icc (-(T : ℝ)) T, ∀ w ∈ Ioo (-(n : ℝ)) n ×ℂ Ioo 0 c₀,
        ‖f p w‖ₑ ≤ ENNReal.ofReal (w.im ^ (-α₀)) * K p := by
  intro n T
  obtain ⟨K0, hK0, hAw⟩ := hA n T
  have hα0 : 0 ≤ α₀ := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hwin : ∀ j, ∀ w ∈ C4t.band (-(n : ℝ)) n j,
      IntegrableOn (fun s => f s w) (Icc (-(T : ℝ)) T) ∧
      ∫ s in Icc (-(T : ℝ)) T, ‖f s w‖ ≤ K0 * (w.im ^ N)⁻¹ := by
    intro j w hw
    obtain ⟨h1, h2, h3, h4, -⟩ := mem_window_of_mem_band hw
    exact hAw w h1 h2 h3 h4
  have hbd : ∀ j, ∀ w ∈ C4t.band (-(n : ℝ)) n j,
      ∫ s in Icc (-(T : ℝ)) T, ‖f s w‖ ≤ K0 * 4 ^ N * ((2 : ℝ) ^ N) ^ j := by
    intro j w hw
    have hl := (mem_window_of_mem_band hw).2.2.2.2
    calc ∫ s in Icc (-(T : ℝ)) T, ‖f s w‖ ≤ K0 * (w.im ^ N)⁻¹ := (hwin j w hw).2
      _ ≤ K0 * (4 ^ N * ((2 : ℝ) ^ N) ^ j) := by gcongr; exact inv_pow_le hl
      _ = K0 * 4 ^ N * ((2 : ℝ) ^ N) ^ j := by ring
  obtain ⟨K, -, hKint, hKb⟩ := C4t.pointwise_domination (S := ℝ) (E := ℂ) (μ := volume)
    (fun w s => f s w) (fun s => hF s) (a := -(n : ℝ)) (b := n) (by linarith)
    (Icc (-(T : ℝ)) T)
    (fun _ => (hfm.measurable.enorm).aemeasurable)
    (fun j w hw => (hwin j w hw).1)
    (K0 := K0 * 4 ^ N) (ρ := 2 ^ N) (by positivity) (by positivity)
    hbd hα0 (two_mul_lt hα)
  refine ⟨K, hKint.ne, fun p _ w hw => ?_⟩
  exact hKb w (by linarith [hw.1.1]) (by linarith [hw.1.2]) hw.2.1 (by linarith [hw.2.2]) p

end C4y2

end C4y2part

section C4xpart
/-! # C4x: local (per p-window, non-measurable) ℝ≥0∞ weights ⇒ C4w's `hA` (pure Mathlib)

C4t.pointwise_domination gives, for each p-window Sset = [-T,T], a weight K_T that is only
AEMeasurable and depends on T. C4w.cut_family wants ONE Measurable weight per box index n, finite on every [-T,T].
Fix: the minimal weight M_n p := ⨆_{w ∈ D} ofReal (‖f p w‖ · Im w ^ α₀), D a countable dense subset of the box.
M_n is measurable (countable sup), bounds f on the whole box (continuity of f p in w), and M_n ≤ K_T on [-T,T],
so ∫⁻_{[-T,T]} M_n ≤ ∫⁻_{[-T,T]} K_T < (∞ : ℝ≥0∞). No measurability of K_T is needed. -/

open MeasureTheory Set Complex Filter
open scoped ENNReal Topology

namespace C4x

theorem enorm_split (z : ℂ) {t α : ℝ} (ht : 0 < t) :
    ‖z‖ₑ = ENNReal.ofReal (t ^ (-α)) * ENNReal.ofReal (‖z‖ * t ^ α) := by
  have hne : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht α).ne'
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← ofReal_norm z]
  congr 1
  rw [Real.rpow_neg ht.le, mul_comm ‖z‖, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

theorem key_le {z : ℂ} {t α : ℝ} (ht : 0 < t) {k : ℝ≥0∞}
    (h : ‖z‖ₑ ≤ ENNReal.ofReal (t ^ (-α)) * k) : ENNReal.ofReal (‖z‖ * t ^ α) ≤ k := by
  have hsplit : ENNReal.ofReal (‖z‖ * t ^ α) = ‖z‖ₑ * ENNReal.ofReal (t ^ α) := by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  have hone : ENNReal.ofReal (t ^ (-α)) * ENNReal.ofReal (t ^ α) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  rw [hsplit]
  calc ‖z‖ₑ * ENNReal.ofReal (t ^ α) ≤ ENNReal.ofReal (t ^ (-α)) * k * ENNReal.ofReal (t ^ α) := by
        gcongr
    _ = k * (ENNReal.ofReal (t ^ (-α)) * ENNReal.ofReal (t ^ α)) := by ring
    _ = k := by rw [hone, mul_one]

theorem hA_of_local {c₀ α₀ : ℝ} {f : ℝ → ℂ → ℂ}
    (hfm : StronglyMeasurable (Function.uncurry f))
    (hf : ∀ p, ∀ R : ℝ, DifferentiableOn ℂ (f p) (Ioo (-R) R ×ℂ Ioo 0 c₀))
    (hloc : ∀ n T : ℕ, ∃ K : ℝ → ℝ≥0∞, (∫⁻ p in Icc (-(T : ℝ)) T, K p ≠ (∞ : ℝ≥0∞)) ∧
      ∀ p ∈ Icc (-(T : ℝ)) T, ∀ w ∈ Ioo (-(n : ℝ)) n ×ℂ Ioo 0 c₀,
        ‖f p w‖ₑ ≤ ENNReal.ofReal (w.im ^ (-α₀)) * K p) :
    ∀ n : ℕ, ∃ K : ℝ → ℝ≥0∞, Measurable K ∧
      (∀ T : ℕ, ∫⁻ p in Icc (-(T : ℝ)) T, K p ≠ (∞ : ℝ≥0∞)) ∧
      ∀ p, ∀ w ∈ Ioo (-(n : ℝ)) n ×ℂ Ioo 0 c₀, ‖f p w‖ₑ ≤ ENNReal.ofReal (w.im ^ (-α₀)) * K p := by
  intro n
  classical
  set U : Set ℂ := Ioo (-(n : ℝ)) n ×ℂ Ioo 0 c₀ with hU
  have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense ℂ
  set D : Set ℂ := s ∩ U with hD
  have hDc : D.Countable := hsc.mono inter_subset_left
  set ψ : ℝ → ℂ → ℝ≥0∞ := fun p w => ENNReal.ofReal (‖f p w‖ * w.im ^ α₀) with hψ
  set M : ℝ → ℝ≥0∞ := fun p => ⨆ w ∈ D, ψ p w with hM
  have hψm : ∀ w, Measurable fun p => ψ p w := by
    intro w
    have h1 : Measurable fun p => f p w :=
      hfm.measurable.comp (measurable_id.prodMk measurable_const)
    exact ENNReal.measurable_ofReal.comp (h1.norm.mul_const _)
  have hMm : Measurable M := Measurable.biSup D hDc fun w _ => hψm w
  have hle : ∀ p, ∀ w ∈ U, ψ p w ≤ M p := by
    intro p w hw
    have hcont : ContinuousOn (ψ p) U := by
      have hfc : ContinuousOn (f p) U := (hf p n).continuousOn
      have him : ContinuousOn (fun w : ℂ => w.im ^ α₀) U := by
        intro x hx
        exact (Complex.continuous_im.continuousAt.rpow_const (Or.inl hx.2.1.ne')).continuousWithinAt
      exact ENNReal.continuous_ofReal.comp_continuousOn (hfc.norm.mul him)
    have hcl : w ∈ closure D := by
      have h2 := hsd.open_subset_closure_inter hUo hw
      rwa [inter_comm] at h2
    haveI : (𝓝[D] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have ht : Tendsto (ψ p) (𝓝[D] w) (𝓝 (ψ p w)) :=
      ((hcont w hw).mono inter_subset_right).tendsto
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact le_iSup₂ (f := fun w (_ : w ∈ D) => ψ p w) y hy
  refine ⟨M, hMm, ?_, ?_⟩
  · intro T
    obtain ⟨K, hKi, hKb⟩ := hloc n T
    refine ne_top_of_le_ne_top hKi (lintegral_mono_ae ?_)
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun p hp => ?_)
    exact iSup₂_le fun w hw => key_le hw.2.2.1 (hKb p hp w hw.2)
  · intro p w hw
    rw [enorm_split (f p w) (α := α₀) hw.2.1]
    gcongr
    exact hle p w hw

end C4x

end C4xpart

section C4gpart
/-! # C4g: from the local L¹ bound (A) to vanishing on a strip (n = 2 glue, one theorem)
Chains three accepted steps: C4y2.hloc_of_A_local (the (A)-type bound, an integral over the parameter, gives
local ℝ≥0∞ weights), C4x.hA_of_local (one measurable weight per box), C4e37.ae_eq_zero_of_enn (strip vanishing
from the weights and the boundary pairing limits hS2). -/
open MeasureTheory Set Complex Filter
open scoped ENNReal Topology
namespace C4g

/-- **(A) + boundary limits ⇒ vanishing on a strip.** If `f p` is holomorphic on the upper half-plane for every
parameter `p`, jointly measurable, obeys the local (A)-type bound `∫_{[-T,T]} ‖f s w‖ ≤ K₀ · (Im w)^(-M)` on
windows `|Re w| ≤ n + 1`, `0 < Im w ≤ 2`, and its pairings with shear tests tend to `0` at the real edge, then for
almost every `p`, `f p w = 0` whenever `0 < Im w < h`. -/
theorem ae_strip_zero_of_A {N M : ℕ} {c₀ c' x₀ α₀ h : ℝ} {f : ℝ → ℂ → ℂ}
    (hc₀ : c₀ ≤ 1) (hc'0 : 0 < c') (hc'h : c' ≤ h) (hhc : h < c₀)
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hαM : (M : ℝ) + 1 < α₀)
    (hfm : StronglyMeasurable (Function.uncurry f))
    (hF : ∀ p, DifferentiableOn ℂ (f p) {w : ℂ | 0 < w.im})
    (hA : ∀ n T : ℕ, ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ w : ℂ, -((n : ℝ) + 1) ≤ w.re → w.re ≤ (n : ℝ) + 1 →
      0 < w.im → w.im ≤ 2 →
      IntegrableOn (fun s => f s w) (Icc (-(T : ℝ)) T) ∧
      ∫ s in Icc (-(T : ℝ)) T, ‖f s w‖ ≤ K0 * (w.im ^ M)⁻¹)
    (hS2 : ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      Tendsto (fun y : ℝ => ∫ p in Icc (-R) R, (∫ x : ℝ, f p (x + y * I) * (Φ p x : ℂ)))
        (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h → f p w = 0 := by
  have hf : ∀ p, ∀ R : ℝ, DifferentiableOn ℂ (f p) (Ioo (-R) R ×ℂ Ioo 0 c₀) := fun p R =>
    (hF p).mono fun w hw => (Complex.mem_reProdIm.1 hw).2.1
  have hloc := C4y2.hloc_of_A_local (c₀ := c₀) hc₀ hfm hF hαM hA
  have hA' := C4x.hA_of_local hfm hf hloc
  exact C4e37.ae_eq_zero_of_enn (x₀ := x₀) hc'0 hc'h hhc hα hαN0 hαN hfm hf hA' hS2

end C4g
end C4gpart


section C4zpart
open MeasureTheory Set Filter Topology Complex

namespace C4z

/-- Pointwise identity behind the shear change of variables for the kernel `E_y`. -/
lemma shear_point (f : ℝ → ℂ → ℂ) (t0 t1 : ℝ → ℝ) (y : ℝ) (p : ℝ × ℝ) :
    f ((p.1 - p.2 + (p.1 + p.2)) / 2) ((((p.1 + p.2 - (p.1 - p.2)) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 (p.1 - p.2) * t1 (p.1 + p.2) : ℝ) : ℂ)
      = f p.1 (p.2 + y * I) * (C4e13.shear t0 t1 p.1 p.2 : ℂ) := by
  rw [show (p.1 - p.2 + (p.1 + p.2)) / 2 = p.1 by ring,
    show (p.1 + p.2 - (p.1 - p.2)) / 2 = p.2 by ring]
  rfl

/-- For a shear test of tensor form, the truncated iterated shear pairing at height `y` is half the
original-coordinate tensor pairing (given integrability of the latter). -/
theorem pairing_eq_half (f : ℝ → ℂ → ℂ) {t0 t1 : ℝ → ℝ} {R y : ℝ}
    (hpar : ∀ p, p ∉ Icc (-R) R → ∀ u, C4e13.shear t0 t1 p u = 0)
    (hint : Integrable (fun q : ℝ × ℝ => f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * t1 q.2 : ℝ) : ℂ))) :
    ∫ p in Icc (-R) R, (∫ x : ℝ, f p (x + y * I) * (C4e13.shear t0 t1 p x : ℂ))
      = (1 / 2 : ℝ) • ∫ q : ℝ × ℝ, f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * t1 q.2 : ℝ) : ℂ) := by
  have hI : Integrable (fun p : ℝ × ℝ => f p.1 (p.2 + y * I) * (C4e13.shear t0 t1 p.1 p.2 : ℂ)) := by
    refine (C4e14.integrable_comp_shear hint).congr (Eventually.of_forall fun p => ?_)
    exact shear_point f t0 t1 y p
  have hzero_out : ∀ p : ℝ, p ∉ Icc (-R) R →
      (∫ x : ℝ, f p (x + y * I) * (C4e13.shear t0 t1 p x : ℂ)) = 0 := by
    intro p hp
    have h0 : (fun x : ℝ => f p (x + y * I) * (C4e13.shear t0 t1 p x : ℂ)) = fun _ => (0 : ℂ) := by
      funext x
      rw [hpar p hp x]
      simp
    rw [h0, integral_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
  have hprod := integral_prod
    (fun p : ℝ × ℝ => f p.1 (p.2 + y * I) * (C4e13.shear t0 t1 p.1 p.2 : ℂ))
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (by rw [← Measure.volume_eq_prod ℝ ℝ]; exact hI)
  rw [← Measure.volume_eq_prod ℝ ℝ] at hprod
  have h2 := C4e14.integral_shear_tensor
    (fun q : ℝ × ℝ => f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)) t0 t1
  calc ∫ p : ℝ, (∫ x : ℝ, f p (x + y * I) * (C4e13.shear t0 t1 p x : ℂ))
      = ∫ p : ℝ × ℝ, f p.1 (p.2 + y * I) * (C4e13.shear t0 t1 p.1 p.2 : ℂ) := hprod.symm
    _ = ∫ p : ℝ × ℝ, (fun q : ℝ × ℝ => f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I))
          (p.1 - p.2, p.1 + p.2) * ((t0 (p.1 - p.2) * t1 (p.1 + p.2) : ℝ) : ℂ) := by
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        exact (shear_point f t0 t1 y p).symm
    _ = _ := h2

/-- **Original-coordinate tensor limits give the shear-coordinate limits `hS2`** consumed by the
strip-vanishing theorem: if for all factor-class tests `t0, t1` the tensor pairings of
`E_y(x0, x1) = f ((x0 + x1)/2) ((x1 - x0)/2 + y i)` are integrable for `y > 0` and tend to `0` as `y → 0+`,
then for every `R` and every shear test `Φ` vanishing for parameters outside `[-R, R]`,
`∫_{[-R,R]} ∫ f p (x + y i) Φ p x → 0`. -/
theorem hS2_of_tensor (f : ℝ → ℂ → ℂ)
    (hint : ∀ y : ℝ, 0 < y → ∀ t0 ∈ C4e13.factorClass, ∀ t1 ∈ C4e13.factorClass,
      Integrable (fun q : ℝ × ℝ => f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)))
    (hlim : ∀ t0 ∈ C4e13.factorClass, ∀ t1 ∈ C4e13.factorClass,
      Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ, f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0)) :
    ∀ R : ℝ, ∀ Φ ∈ C4e13.shearClass ∩ C4e15.paramSupp (Set.Icc (-R) R),
      Tendsto (fun y : ℝ => ∫ p in Icc (-R) R, (∫ x : ℝ, f p (x + y * I) * (Φ p x : ℂ)))
        (𝓝[>] 0) (𝓝 0) := by
  intro R Φ hΦ
  obtain ⟨⟨t0, h0, t1, h1, rfl⟩, hpar⟩ := hΦ
  have hlim' := (hlim t0 h0 t1 h1).const_smul (1 / 2 : ℝ)
  rw [smul_zero] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (pairing_eq_half f hpar (hint y hy t0 h0 t1 h1)).symm

end C4z
end C4zpart

section C4g2part
/-! # C4g2: strip vanishing from tensor-test boundary pairings (n = 2 glue)
C4z.hS2_of_tensor turns integrability and vanishing limits of the original-coordinate pairings with tensor
tests `t0 ⊗ t1` into the shear-test hypothesis `hS2` of C4g.ae_strip_zero_of_A. -/
open MeasureTheory Set Complex Filter
open scoped ENNReal Topology
namespace C4g2

/-- **(A) + tensor-test boundary limits ⇒ vanishing on a strip.** -/
theorem ae_strip_zero_of_tensor {N M : ℕ} {c₀ c' x₀ α₀ h : ℝ} {f : ℝ → ℂ → ℂ}
    (hc₀ : c₀ ≤ 1) (hc'0 : 0 < c') (hc'h : c' ≤ h) (hhc : h < c₀)
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hαM : (M : ℝ) + 1 < α₀)
    (hfm : StronglyMeasurable (Function.uncurry f))
    (hF : ∀ p, DifferentiableOn ℂ (f p) {w : ℂ | 0 < w.im})
    (hA : ∀ n T : ℕ, ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ w : ℂ, -((n : ℝ) + 1) ≤ w.re → w.re ≤ (n : ℝ) + 1 →
      0 < w.im → w.im ≤ 2 →
      IntegrableOn (fun s => f s w) (Icc (-(T : ℝ)) T) ∧
      ∫ s in Icc (-(T : ℝ)) T, ‖f s w‖ ≤ K0 * (w.im ^ M)⁻¹)
    (hint : ∀ y : ℝ, 0 < y → ∀ t0 ∈ C4e13.factorClass, ∀ t1 ∈ C4e13.factorClass,
      Integrable (fun q : ℝ × ℝ => f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)))
    (hlim : ∀ t0 ∈ C4e13.factorClass, ∀ t1 ∈ C4e13.factorClass,
      Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ, f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h → f p w = 0 :=
  C4g.ae_strip_zero_of_A (x₀ := x₀) hc₀ hc'0 hc'h hhc hα hαN0 hαN hαM hfm hF hA
    (C4z.hS2_of_tensor f hint hlim)

end C4g2
end C4g2part
section C4sgpart
/-! # C4sg: removing the upper-half-plane cut-off
C4g2 needs measurability and holomorphy for the function it is applied to; a smeared continuation has them for
its upper-half-plane cut-off. Apply C4g2 to the cut-off and read off strip vanishing for the function itself. -/
namespace C4sg

open MeasureTheory Filter Set Complex Topology

/-- Cut-off to the upper half-plane (definitionally C4hm's / C4sf's `indicator` form). -/
noncomputable def cut (f : ℝ → ℂ → ℂ) : ℝ → ℂ → ℂ := fun a w => {w : ℂ | 0 < w.im}.indicator (f a) w

lemma cut_eq {f : ℝ → ℂ → ℂ} {a : ℝ} {w : ℂ} (hw : 0 < w.im) : cut f a w = f a w :=
  Set.indicator_of_mem (s := {w : ℂ | 0 < w.im}) hw (f a)

lemma im_shift (q : ℝ × ℝ) (y : ℝ) : ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I).im = y := by
  simp

/-- **Strip vanishing for `f` from hypotheses on its upper-half-plane cut-off.** Measurability and holomorphy are
only needed for `cut f`; the (A) bound and the tensor-test pairings only for `f` itself. -/
theorem ae_strip_zero_of_tensor_cut {N M : ℕ} {c₀ c' x₀ α₀ h : ℝ} {f : ℝ → ℂ → ℂ}
    (hc₀ : c₀ ≤ 1) (hc'0 : 0 < c') (hc'h : c' ≤ h) (hhc : h < c₀)
    (hα : ∀ k < N, 1 < α₀ - k) (hαN0 : 0 ≤ α₀ - (N : ℝ)) (hαN : α₀ - (N : ℝ) < 1)
    (hαM : (M : ℝ) + 1 < α₀)
    (hfm : StronglyMeasurable (Function.uncurry (cut f)))
    (hF : ∀ p, DifferentiableOn ℂ (cut f p) {w : ℂ | 0 < w.im})
    (hA : ∀ n T : ℕ, ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ w : ℂ, -((n : ℝ) + 1) ≤ w.re → w.re ≤ (n : ℝ) + 1 →
      0 < w.im → w.im ≤ 2 →
      IntegrableOn (fun s => f s w) (Icc (-(T : ℝ)) T) ∧
      ∫ s in Icc (-(T : ℝ)) T, ‖f s w‖ ≤ K0 * (w.im ^ M)⁻¹)
    (hint : ∀ y : ℝ, 0 < y → ∀ t0 ∈ C4e13.factorClass, ∀ t1 ∈ C4e13.factorClass,
      Integrable (fun q : ℝ × ℝ => f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)))
    (hlim : ∀ t0 ∈ C4e13.factorClass, ∀ t1 ∈ C4e13.factorClass,
      Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ, f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h → f p w = 0 := by
  have him : ∀ (q : ℝ × ℝ) (y : ℝ), 0 < y →
      cut f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        = f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I) :=
    fun q y hy => cut_eq (by rw [im_shift]; exact hy)
  have key := C4g2.ae_strip_zero_of_tensor (f := cut f) (x₀ := x₀) hc₀ hc'0 hc'h hhc hα hαN0 hαN hαM hfm hF
    (by
      intro n T
      obtain ⟨K0, hK0, hK⟩ := hA n T
      refine ⟨K0, hK0, fun w h1 h2 h3 h4 => ?_⟩
      have he : ∀ s, cut f s w = f s w := fun s => cut_eq h3
      simp only [he]
      exact hK w h1 h2 h3 h4)
    (by
      intro y hy t0 h0 t1 h1
      refine (hint y hy t0 h0 t1 h1).congr (ae_of_all _ fun q => ?_)
      dsimp only
      rw [him q y hy])
    (by
      intro t0 h0 t1 h1
      refine (hlim t0 h0 t1 h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      rw [him q y hy])
  filter_upwards [key] with p hp w hw1 hw2
  have h0 := hp w hw1 hw2
  rwa [cut_eq hw1] at h0

end C4sg
end C4sgpart


#print axioms C4g.ae_strip_zero_of_A

end C4sgPart


-- SPDX-License-Identifier: Apache-2.0

/-!
# Yang–Mills existence and mass gap

Source: Jaffe and Witten, *Quantum Yang–Mills Theory*, §4,
https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf
Credit: @justusklocke-cloud

This statement uses a Wilson lattice continuum limit for the gauge dynamics and
a Wightman reconstruction of a selected phase. The joint energy–momentum
spectral measure gives the spectral projection of its time-translation generator.
A nonzero projection in a bounded positive-energy interval expresses the finite
mass requirement.

The gauge, Wightman, Wilson, and continuum hierarchy definitions are adapted from
OpenAI-YM-20261028, commit 3456e5e, Apache-2.0. The adaptation changes the
namespace and instance declarations, uses one infinite-volume subsequence for
existence, and adds the spectral mass-gap condition to the selected theory.
The curvature-jet coordinate definitions are adapted from
OpenAI-YM-20261104, commit c1bb5a5566b2bad9d593980d470439f815895317, Apache-2.0.
See https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317
and https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e
and the November assessment at
https://github.com/yang-mills-group/YM/blob/main/docs/assessment-1.pdf.
-/

namespace OMA.S_wpc_yang_mills_existence_and_mass_gap


/-! Public gauge and Wightman definitions adapted from an earlier challenge,
commit eea94292e31734d46498be7836d7e8fa50ca8cd2. The symmetry
coordinates cover every proper orthochronous Lorentz transformation and
translation. Their affine action fixes the transformation of test functions. -/

noncomputable section

namespace YangMills

open MeasureTheory Set Function
open scoped Topology InnerProductSpace Matrix.Norms.Frobenius

/-! ## Compact simple matrix gauge groups -/

/-- The fixed faithful unitary representation used to describe a gauge
group. -/
abbrev UnitaryRepresentation (n : ℕ) := Matrix.unitaryGroup (Fin (n + 1)) ℂ

/-- A compact matrix gauge group together with its one-parameter Lie
algebra.  The last field prevents the Lie algebra from being arbitrary: it
consists exactly of the matrices whose exponentials stay in the group. -/
structure GaugeGroup where
  n : ℕ
  image : Subgroup (UnitaryRepresentation n)
  imageClosed : IsClosed (image : Set (UnitaryRepresentation n))
  lieAlgebra : Submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  generates : ∀ X,
    X ∈ lieAlgebra ↔
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈
        Set.range (fun u : image ↦ (u.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))

namespace GaugeGroup

/-- Real simplicity of the Lie algebra, including the nonabelian
condition. -/
def IsSimple (gauge : GaugeGroup) : Prop :=
  (∃ X ∈ gauge.lieAlgebra, ∃ Y ∈ gauge.lieAlgebra,
    X * Y - Y * X ≠ 0) ∧
  ∀ ideal : Submodule ℝ (Matrix (Fin (gauge.n + 1)) (Fin (gauge.n + 1)) ℂ),
    ideal ≤ gauge.lieAlgebra →
    (∀ X ∈ gauge.lieAlgebra, ∀ Y ∈ ideal, X * Y - Y * X ∈ ideal) →
    ideal = ⊥ ∨ ideal = gauge.lieAlgebra

end GaugeGroup

/-! ## Spacetime and test functions -/

abbrev Axis := Fin 4
abbrev SpaceAxis := Fin 3
abbrev timeAxis : Axis := Fin.last 3
abbrev Spacetime := EuclideanSpace ℝ Axis
abbrev Space := EuclideanSpace ℝ SpaceAxis

def time (x : Spacetime) : ℝ := x timeAxis

def spatial (x : Spacetime) : Space :=
  WithLp.toLp 2 fun i ↦ x i.castSucc

/-- The closed forward light cone in the convention where time is the final
coordinate. -/
def forwardCone : Set Spacetime := {x | ‖spatial x‖ ≤ time x}

def minkowskiSquare (x : Spacetime) : ℝ := time x ^ 2 - ‖spatial x‖ ^ 2

def spacelike : Set Spacetime := {x | minkowskiSquare x < 0}

abbrev TestFunction := SchwartzMap Spacetime ℂ

/-- Pointwise complex conjugation of a Schwartz test function. -/
def conjugateTest : TestFunction →L[ℝ] TestFunction :=
  SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-! ## Basic quantum-field structures -/

/-- A bundled complex Hilbert space. -/
structure HilbertSpace where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [completeSpace : CompleteSpace carrier]

instance (H : HilbertSpace) : NormedAddCommGroup H.carrier := H.normedAddCommGroup
instance (H : HilbertSpace) : InnerProductSpace ℂ H.carrier := H.innerProductSpace
instance (H : HilbertSpace) : CompleteSpace H.carrier := H.completeSpace

namespace HilbertSpace

abbrev Operator (H : HilbertSpace) := H.carrier →L[ℂ] H.carrier

end HilbertSpace

/-- A bundled complex vector space of field labels. -/
structure FieldLabels where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℂ carrier]

instance (L : FieldLabels) : AddCommGroup L.carrier := L.addCommGroup
instance (L : FieldLabels) : Module ℂ L.carrier := L.module

/-- Operator-valued tempered fields on one common invariant domain. -/
structure FieldSystem (H : HilbertSpace) (Labels : FieldLabels) where
  domain : Submodule ℂ H.carrier
  vacuum : domain
  field : Labels.carrier →ₗ[ℂ]
    TestFunction →ₗ[ℂ] (domain →ₗ[ℂ] domain)

namespace FieldSystem

variable {H : HilbertSpace} {Labels : FieldLabels}

def vector (fields : FieldSystem H Labels) :
    List (Labels.carrier × TestFunction) → fields.domain
  | [] => fields.vacuum
  | letter :: word => fields.field letter.1 letter.2 (fields.vector word)

/-- The vacuum expectation of an ordered product of smeared fields. -/
def vacuumExpectation (fields : FieldSystem H Labels) {n : ℕ}
    (labels : Fin n → Labels.carrier) (tests : Fin n → TestFunction) : ℂ :=
  inner ℂ fields.vacuum.1
    (fields.vector (List.ofFn fun i ↦ (labels i, tests i))).1

/-- W1's common-domain, temperedness, and cyclic-vacuum requirements. -/
structure DomainAxioms (fields : FieldSystem H Labels) : Prop where
  normalizedVacuum : ‖fields.vacuum.1‖ = 1
  denseDomain : Dense (fields.domain : Set H.carrier)
  cyclicVacuum : fields.domain =
    Submodule.span ℂ (Set.range fun word ↦ (fields.vector word).1)
  tempered (label : Labels.carrier) (state : fields.domain) :
    Continuous fun test ↦ (fields.field label test state).1

/-- The smeared adjoint identity on the common domain. -/
def AdjointAxiom (fields : FieldSystem H Labels)
    (adjointLabel : Labels.carrier →ₛₗ[starRingEnd ℂ] Labels.carrier) : Prop :=
  ∀ label test (left right : fields.domain),
    inner ℂ (fields.field label test left).1 right.1 =
      inner ℂ left.1
        (fields.field (adjointLabel label) (conjugateTest test) right).1

/-- Two test functions are causally disjoint when every difference of
points in their supports is spacelike. -/
def SpacelikeSeparated (left right : TestFunction) : Prop :=
  ∀ x ∈ tsupport left, ∀ y ∈ tsupport right, x - y ∈ spacelike

/-- W3's local commutativity condition. -/
def LocalCommutativity (fields : FieldSystem H Labels) : Prop :=
  ∀ leftLabel rightLabel leftTest rightTest,
    SpacelikeSeparated leftTest rightTest →
    ∀ state : fields.domain,
      fields.field leftLabel leftTest
          (fields.field rightLabel rightTest state) =
        fields.field rightLabel rightTest
          (fields.field leftLabel leftTest state)

/-- Each nonzero label has a nonzero smeared field operator. -/
def Faithful (fields : FieldSystem H Labels) : Prop :=
  ∀ label : Labels.carrier, label ≠ 0 →
    ∃ test : TestFunction, fields.field label test ≠ 0

end FieldSystem

/-! ## Translations, spectrum, and Poincaré covariance -/

/-- A strongly continuous unitary representation of spacetime
translations. -/
structure TranslationAction (H : HilbertSpace) where
  operator : Spacetime → H.Operator
  identity : operator 0 = ContinuousLinearMap.id ℂ _
  add (x y : Spacetime) :
    (operator x).comp (operator y) = operator (x + y)
  unitary (x : Spacetime) (state : H.carrier) :
    ‖operator x state‖ = ‖state‖
  stronglyContinuous (state : H.carrier) :
    Continuous fun x ↦ operator x state

/-- A projection-valued joint energy–momentum measure. -/
structure EnergyMomentumMeasure (H : HilbertSpace) where
  projection : Set Spacetime → H.Operator
  empty : projection ∅ = 0
  univ : projection Set.univ = ContinuousLinearMap.id ℂ _
  intersection {left right : Set Spacetime} :
    MeasurableSet left → MeasurableSet right →
      (projection left).comp (projection right) = projection (left ∩ right)
  selfAdjoint {region : Set Spacetime} :
    MeasurableSet region →
      (projection region).adjoint = projection region
  countablyAdditive (regions : ℕ → Set Spacetime)
      (measurable : ∀ i, MeasurableSet (regions i))
      (disjoint : Pairwise (Disjoint on regions)) (state : H.carrier) :
    HasSum (fun i ↦ projection (regions i) state)
      (projection (⋃ i, regions i) state)
  diagonal : H.carrier → Measure Spacetime
  finite (state : H.carrier) : IsFiniteMeasure (diagonal state)
  diagonalIdentity {region : Set Spacetime} (measurable : MeasurableSet region)
      (state : H.carrier) :
    ↑((diagonal state).real region) =
      inner ℂ state (projection region state)

namespace EnergyMomentumMeasure

instance {H : HilbertSpace} (E : EnergyMomentumMeasure H) (state : H.carrier) :
    IsFiniteMeasure (E.diagonal state) := E.finite state

end EnergyMomentumMeasure

/-- Proper, time-orientation-preserving linear transformations of Minkowski space. -/
abbrev ProperLorentz := {g : (Spacetime →L[ℝ] Spacetime)ˣ //
  LinearMap.det g.val.toLinearMap = 1 ∧
  (∀ x, minkowskiSquare (g.val x) = minkowskiSquare x) ∧
  (∀ x, g.val x ∈ forwardCone ↔ x ∈ forwardCone)}

/-- Standard coordinates on the full proper orthochronous Poincaré group. -/
abbrev PoincareCoordinates := ProperLorentz × Spacetime

/-- An action in any homeomorphic coordinate system, with its group law and
pullback of tests fixed by the ordinary affine action on spacetime. -/
structure PoincareAction (H : HilbertSpace) (Labels : FieldLabels) where
  Symmetry : Type
  [one : One Symmetry]
  [mul : Mul Symmetry]
  [topology : TopologicalSpace Symmetry]
  onStates : Symmetry → H.Operator
  onLabels : Symmetry → Labels.carrier ≃ₗ[ℂ] Labels.carrier
  onTests : Symmetry → TestFunction → TestFunction
  pureTranslation : Spacetime → Symmetry
  identity : onStates 1 = ContinuousLinearMap.id ℂ _
  composition (g h : Symmetry) :
    onStates (g * h) = (onStates g).comp (onStates h)
  unitary (g : Symmetry) (state : H.carrier) :
    ‖onStates g state‖ = ‖state‖
  stronglyContinuous (state : H.carrier) :
    Continuous fun g ↦ onStates g state
  coordinates : Symmetry ≃ₜ PoincareCoordinates
  identityCoordinates : (coordinates 1).1.val = 1 ∧ (coordinates 1).2 = 0
  productCoordinates (g h : Symmetry) :
    (coordinates (g * h)).1.val = (coordinates g).1.val * (coordinates h).1.val ∧
    (coordinates (g * h)).2 = (coordinates g).1.val.val (coordinates h).2 + (coordinates g).2
  translationCoordinates (x : Spacetime) :
    (coordinates (pureTranslation x)).1.val = 1 ∧ (coordinates (pureTranslation x)).2 = x
  pullback (g : Symmetry) (f : TestFunction) (x : Spacetime) :
    onTests g f x = f (((coordinates g).1.val⁻¹).val (x - (coordinates g).2))
  translationZero : pureTranslation 0 = 1
  translationAdd (x y : Spacetime) :
    pureTranslation (x + y) = pureTranslation x * pureTranslation y

instance {H : HilbertSpace} {L : FieldLabels} (A : PoincareAction H L) : One A.Symmetry := A.one
instance {H : HilbertSpace} {L : FieldLabels} (A : PoincareAction H L) : Mul A.Symmetry := A.mul
instance {H : HilbertSpace} {L : FieldLabels} (A : PoincareAction H L) :
    TopologicalSpace A.Symmetry := A.topology

/-! ## Wightman axioms W0–W3 -/

/-- The observable data of a relativistic quantum field theory. -/
structure WightmanTheory (H : HilbertSpace) (Labels : FieldLabels) where
  fields : FieldSystem H Labels
  adjointLabel : Labels.carrier →ₛₗ[starRingEnd ℂ] Labels.carrier
  translations : TranslationAction H
  energyMomentum : EnergyMomentumMeasure H
  poincare : PoincareAction H Labels
  translationCompatibility (x : Spacetime) :
    poincare.onStates (poincare.pureTranslation x) = translations.operator x

namespace WightmanTheory

variable {H : HilbertSpace} {Labels : FieldLabels}

/-- W0: Hilbert-space covariance, the spectrum condition, and uniqueness of
the invariant vacuum. -/
structure W0 (theory : WightmanTheory H Labels) : Prop where
  spectralRepresentation : ∀ state : H.carrier, ∀ momentum : Spacetime,
    charFun (theory.energyMomentum.diagonal state) momentum =
      inner ℂ state (theory.translations.operator momentum state)
  positiveEnergy :
    theory.energyMomentum.projection forwardConeᶜ = 0
  uniqueVacuum (state : H.carrier) :
    (∀ x, theory.translations.operator x state = state) →
      ∃ scalar : ℂ, scalar • theory.fields.vacuum.1 = state

/-- W1: fields are tempered operator-valued distributions on a common dense
invariant domain, with the vacuum cyclic. -/
structure W1 (theory : WightmanTheory H Labels) : Prop where
  domain : theory.fields.DomainAxioms
  adjoint : theory.fields.AdjointAxiom theory.adjointLabel

/-- W2: Poincaré covariance of the fields and their common domain. -/
structure W2 (theory : WightmanTheory H Labels) : Prop where
  labelIdentity (label : Labels.carrier) :
    theory.poincare.onLabels 1 label = label
  labelComposition (g h : theory.poincare.Symmetry)
      (label : Labels.carrier) :
    theory.poincare.onLabels (g * h) label =
      theory.poincare.onLabels g (theory.poincare.onLabels h label)
  domainInvariant (g : theory.poincare.Symmetry) :
    Set.MapsTo (theory.poincare.onStates g)
      (theory.fields.domain : Set H.carrier) theory.fields.domain
  vacuumInvariant (g : theory.poincare.Symmetry) :
    theory.poincare.onStates g theory.fields.vacuum.1 =
      theory.fields.vacuum.1
  fieldCovariance (g : theory.poincare.Symmetry)
      (label : Labels.carrier) (test : TestFunction)
      (state : theory.fields.domain) :
    theory.poincare.onStates g (theory.fields.field label test state).1 =
      (theory.fields.field (theory.poincare.onLabels g label)
        (theory.poincare.onTests g test)
        ⟨theory.poincare.onStates g state.1,
          domainInvariant g state.2⟩).1

/-- W3: local commutativity at spacelike separation. -/
structure W3 (theory : WightmanTheory H Labels) : Prop where
  locality : theory.fields.LocalCommutativity

/-- The four Wightman axioms are separate fields so the Comparator checks
each one explicitly. -/
structure Axioms (theory : WightmanTheory H Labels) : Prop where
  w0 : W0 theory
  w1 : W1 theory
  w2 : W2 theory
  w3 : W3 theory

end WightmanTheory

end YangMills

end


/-! Four-dimensional periodic Wilson lattice and its ordered continuum limit. -/
noncomputable section
namespace YangMills
open MeasureTheory TopologicalSpace Filter Set
open scoped Topology BigOperators Distributions Matrix.Norms.Frobenius

abbrev Points (n : ℕ) := PiLp 2 (fun _ : Fin n => Spacetime)
abbrev Site (l : ℕ+) := Axis → ZMod l.val
abbrev Configuration (g : GaugeGroup) (l : ℕ+) := (Site l × Axis) → g.image
abbrev Directions := {p : Axis × Axis // p.1 < p.2}

namespace GaugeGroup
instance (g : GaugeGroup) : MeasurableSpace g.image := borel _
instance (g : GaugeGroup) : BorelSpace g.image := ⟨rfl⟩
end GaugeGroup

def plaquette {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) (x : Site l)
    (i j : Axis) : g.image :=
  U (x,i) * (U (x + Pi.single i 1,j) *
    ((U (x + Pi.single j 1,i))⁻¹ * (U (x,j))⁻¹))

def wilsonEnergy {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions,
    (1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n+1 : ℕ) : ℝ))

def wilsonLaw (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image) :
    Measure (Configuration g l) :=
  let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  let density := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  prior.withDensity fun U => ENNReal.ofReal (density U / ∫ V, density V ∂prior)

structure WilsonFamily (g : GaugeGroup) where
  period : ℕ → ℕ+
  denominator : ℕ → ℕ+
  periodStrict : StrictMono fun p => (period p).val
  denominatorStrict : StrictMono fun N => (denominator N).val
  beta : ℕ → ℕ → ℝ
  haar : Measure g.image
  probability : IsProbabilityMeasure haar
  invariantHaar : haar.IsHaarMeasure
  Token : Type
  insertion (N p : ℕ) : Token → Site (period p * denominator N) →
    Configuration g (period p * denominator N) → ℂ

namespace WilsonFamily
variable {g : GaugeGroup} (C : WilsonFamily g)
def mesh (N : ℕ) := ((C.denominator N).val : ℝ)⁻¹
def place (N p : ℕ) (y : Site (C.period p * C.denominator N)) : Spacetime :=
  WithLp.toLp 2 fun i => C.mesh N * (ZMod.valMinAbs (y i) : ℝ)

def finiteMoment (N p : ℕ) {n : ℕ} (labels : Fin n → C.Token)
    (x : Fin n → Site (C.period p * C.denominator N)) : ℂ :=
  ∫ U, ∏ i, C.insertion N p (labels i) (x i) U
    ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar

def separated (n : ℕ) : Opens (Points n) :=
  ⟨{x | Function.Injective x.ofLp}, by
    classical
    have eqSet : {x : Points n | Function.Injective x.ofLp} =
        ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {x : Points n | x i ≠ x j} := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i j hij => fun he => hij (h he), fun h i j he => by_contra fun hij => h i j hij he⟩
    rw [eqSet]
    apply isOpen_iInter_of_finite; intro i
    apply isOpen_iInter_of_finite; intro j
    apply isOpen_iInter_of_finite; intro _
    exact isOpen_ne_fun (PiLp.continuous_apply _ _ i) (PiLp.continuous_apply _ _ j)⟩

abbrev SeparatedTest (n : ℕ) := _root_.TestFunction (separated n) ℂ ⊤

def suitable (p : ℕ) {n : ℕ} (t : SeparatedTest n) : Prop :=
  tsupport t ⊆ {x : Points n | ∀ i a, -((C.period p).val / (2:ℝ)) < x i a ∧
    x i a < (C.period p).val / (2:ℝ)}

def smear (N p : ℕ) {n : ℕ} (v : Fin n → C.Token) (t : SeparatedTest n) : ℂ :=
  (C.mesh N : ℂ) ^ (4*n) * ∑ x : Fin n → Site (C.period p * C.denominator N),
    t (WithLp.toLp 2 fun i => C.place N p (x i)) * C.finiteMoment N p v x

/-- Full mesh limit at each suitable fixed physical volume; then the
infinite-volume limit along the indicated strictly increasing sequence. -/
def Converges (volumeOrder : ℕ → ℕ)
    (unselected : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) : Prop :=
  ∀ n (v : Fin n → C.Token) (t : SeparatedTest n),
    (∀ᶠ k : ℕ in atTop, C.suitable (volumeOrder k) t) ∧ ∃ row : ℕ → ℂ,
    (∀ p, C.suitable p t → Tendsto (fun N => C.smear N p v t) atTop (𝓝 (row p))) ∧
    Tendsto (fun k => row (volumeOrder k)) atTop (𝓝 (∫ x, t x * unselected v x))
end WilsonFamily
end YangMills
end


/-! The joint target. All correlation terms, including every spectator in the OPE,
are evaluations of one hierarchy. Finite lattice insertions precede every limit. -/
noncomputable section
namespace YangMills
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology BigOperators InnerProductSpace Distributions Classical NNReal ContDiff

/-- A fixed finite lattice stencil for each insertion works at every spacing and volume. -/
structure WilsonRegularity {g : GaugeGroup} (C : WilsonFamily g) : Prop where
  running : ∃ slope : ℝ, 0 < slope ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∀ p, |C.beta N p / Real.log (C.mesh N)⁻¹ - slope| < ε
  continuous (N p v x) : Continuous (C.insertion N p v x)
  invariant (N p v x) (t : Site (C.period p * C.denominator N) → g.image) (U) :
    C.insertion N p v x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) =
      C.insertion N p v x U
  localSupport (v : C.Token) : ∃ stencil : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N)),
    let sites := stencil.image fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x
    ∀ U V, (∀ e, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites → U e = V e) →
      C.insertion N p v x U = C.insertion N p v x V

structure Hierarchy {g : GaugeGroup} (C : WilsonFamily g) where
  H : HilbertSpace
  labels : FieldLabels
  theory : WightmanTheory H labels
  Field : ℕ → Type
  [fieldAdd (d : ℕ) : NormedAddCommGroup (Field d)]
  [fieldSpace (d : ℕ) : NormedSpace ℂ (Field d)]
  [fieldFinite (d : ℕ) : FiniteDimensional ℂ (Field d)]
  toLabel (d : ℕ) : Field d →ₗ[ℂ] labels.carrier
  project : C.Token → (Σ d, Field d)
  Character : Type
  [characterMetric : MetricSpace Character]
  [characterSets : MeasurableSpace Character]
  [characterBorel : BorelSpace Character]
  [characterCompact : CompactSpace Character]
  phaseMeasure : Measure Character
  selected : Character
  correlation {n : ℕ} : Option Character → (Fin n → Σ d, Field d) → Points n → ℂ
  continuation {n : ℕ} : (Fin n → Σ d, Field d) → (Fin n → ℂ) → (Fin n → Space) → ℂ
  Channel : ℕ → Type
  [finiteChannels (d : ℕ) : Fintype (Channel d)]
  actor (d : ℕ) : Channel d → Field d
  coefficient {I : Type} [Fintype I] (a : I → Σ d, Field d) (j : ℕ) :
    Channel j → (I → Spacetime) → Spacetime → ℂ
  centeredTrace : Field 4
instance {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (d : ℕ) :
    NormedAddCommGroup (T.Field d) := T.fieldAdd d
instance {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (d : ℕ) :
    NormedSpace ℂ (T.Field d) := T.fieldSpace d
instance {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (d : ℕ) :
    FiniteDimensional ℂ (T.Field d) := T.fieldFinite d
instance {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (d : ℕ) :
    Fintype (T.Channel d) := T.finiteChannels d
instance {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) : MetricSpace T.Character :=
  T.characterMetric
instance {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) : MeasurableSpace T.Character :=
  T.characterSets
instance {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) : BorelSpace T.Character :=
  T.characterBorel
instance {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) : CompactSpace T.Character :=
  T.characterCompact

namespace Hierarchy
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
abbrev Tag := Σ d, T.Field d

/-- Enumerate the union of the insertion and spectator slots once, then read the hierarchy. -/
def grouped {I J : Type} [Fintype I] [Fintype J] (s : Option T.Character)
    (a : I → T.Tag) (x : I → Spacetime) (b : J → T.Tag) (y : J → Spacetime) : ℂ :=
  let slots := (Fintype.equivFin (I ⊕ J)).symm
  T.correlation s ((Sum.elim a b) ∘ slots) (WithLp.toLp 2 ((Sum.elim x y) ∘ slots))

def weight {I : Type} [Fintype I] (a : I → T.Tag) : ℝ := ∑ i, ((a i).1 : ℝ)

def Within {I : Type} (r M η : ℝ) (x : I → Spacetime) (o : Spacetime) : Prop :=
  (∀ i, ‖x i - o‖ ≤ M*r) ∧ (∀ i j, i ≠ j → η*r ≤ ‖x i - x j‖)
def Clear {J : Type} (o : Spacetime) (y : J → Spacetime) (c : ℝ) : Prop :=
  (∀ i, c ≤ ‖o - y i‖) ∧ (∀ i j, i ≠ j → c ≤ ‖y i - y j‖)

structure OperatorProductExpansion : Prop where
  coefficients {I : Type} [Fintype I] (a : I → T.Tag) (M η ε : ℝ) :
    0 ≤ M → 0 < η → 0 < ε → ∀ j (i : T.Channel j), ∀ᶠ r : ℝ in 𝓝[>] 0,
    ∀ x o, Within r M η x o → ‖T.coefficient a j i x o‖ ≤ r ^ ((j:ℝ) - T.weight a - ε)
  remainder {I J : Type} [Fintype I] [Fintype J] (a : I → T.Tag) (b : J → T.Tag)
      (M η c ε : ℝ) : 0 ≤ M → 0 < η → 0 < c → 0 < ε → ∀ D : ℕ,
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x o y, Within r M η x o → Clear o y c → ∀ s,
      ‖T.grouped s a x b y -
        ∑ j : Fin (D+1), ∑ i : T.Channel j.val, T.coefficient a j.val i x o *
          T.grouped s (fun _ : Unit => ⟨j.val,T.actor j.val i⟩) (fun _ => o) b y‖
        ≤ r ^ ((D:ℝ) + 1 - T.weight a - ε)

/-- Four-dimensional Euclidean spacetime used by the OPE estimates. -/
abbrev OPEPoint := EuclideanSpace ℝ (Fin 4)

/-- Ordered configurations of `n` insertion points. -/
abbrev OPEPoints (n : ℕ) := PiLp 2 (fun _ : Fin n => OPEPoint)

/-- Complex time coordinates of an analytically continued correlation. -/
abbrev OPEComplexTimes (n : ℕ) := Fin n → ℂ

/-- Spatial coordinates of an analytically continued correlation. -/
abbrev OPESpacePoints (n : ℕ) := Fin n → OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.Space

/-- The tube of complex times with strictly ordered imaginary parts. -/
def orderedTube (n : ℕ) : Set (OPEComplexTimes n) :=
  {z | StrictMono fun i ↦ (z i).im}

/-- Continue a real configuration into ordered imaginary-time directions. -/
def complexShift {n : ℕ} (r : ℝ) (height : Fin n → ℝ)
    (x : OPEPoints n) : OPEComplexTimes n :=
  fun i ↦ (OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp i) : ℂ) +
    ((r * height i : ℝ) : ℂ) * Complex.I

/-- The purely imaginary times associated with a Euclidean configuration. -/
def imaginaryTimes {n : ℕ} (x : OPEPoints n) : OPEComplexTimes n :=
  fun i ↦ (OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp i) : ℂ) * Complex.I

/-- Spatial coordinates of a Euclidean configuration. -/
def spatialPoints {n : ℕ} (x : OPEPoints n) : OPESpacePoints n :=
  fun i ↦ OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.spatial (x.ofLp i)

/-- The product test used to smear an `n`-point correlation. -/
def tensorTest {n : ℕ} (tests : Fin n → OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.TestFunction)
    (x : OPEPoints n) : ℂ :=
  ∏ i, tests i (x.ofLp i)

structure Reconstructed : Prop where
  wightman : T.theory.Axioms
  faithful : T.theory.fields.Faithful
  injective (d : ℕ) : Injective (T.toLabel d)
  acts : ∃ (a : T.Tag) (f : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.TestFunction), T.theory.fields.field (T.toLabel a.1 a.2) f ≠ 0
  covers : Surjective (fun a : T.Tag => T.toLabel a.1 a.2)
  represents : Surjective T.project
  normalized : IsProbabilityMeasure T.phaseMeasure
  fullSupport : T.phaseMeasure.IsOpenPosMeasure
  permutation (s : Option T.Character) {n : ℕ} (a : Fin n → T.Tag)
      (x : Points n) (hx : x ∈ WilsonFamily.separated n) (π : Equiv.Perm (Fin n)) :
    T.correlation s (a ∘ π) (WithLp.toLp 2 (x.ofLp ∘ π)) = T.correlation s a x
  smooth (s : Option T.Character) {n : ℕ} (a : Fin n → T.Tag) :
    ContDiffOn ℝ ∞ (T.correlation s a) (WilsonFamily.separated n)
  characterContinuity {n : ℕ} (a : Fin n → T.Tag) (x : Points n)
      (h : x ∈ WilsonFamily.separated n) : Continuous (fun i => T.correlation (some i) a x)
  mixture {n : ℕ} (a : Fin n → T.Tag) (x : Points n) (h : x ∈ WilsonFamily.separated n) :
    (∫ i, T.correlation (some i) a x ∂T.phaseMeasure) = T.correlation none a x
  analytic {n : ℕ} (v : Fin n → T.Tag) (space : OPESpacePoints n) :
    DifferentiableOn ℂ (fun z => T.continuation v z space) (orderedTube n)
  root {n : ℕ} (v : Fin n → T.Tag) (x : Points n) (h : StrictMono fun i => time (x i)) :
    T.continuation v (imaginaryTimes x) (spatialPoints x) = T.correlation (some T.selected) v x
  boundary {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ) (h : StrictMono height)
      (tests : Fin n → OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.TestFunction) :
    Tendsto (fun r => ∫ x : Points n, T.continuation v (complexShift r height x) (spatialPoints x) *
      tensorTest tests x) (𝓝[>] 0)
      (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests))

/-- Two insertions on the time axis at -r/2 and r/2. -/
def timePair (r : ℝ) : Points 2 :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 (Fin.snoc (fun _ : Fin 3 => (0:ℝ))
    (Fin.append (fun _ : Fin 1 => -(r/2)) (fun _ : Fin 1 => r/2) i))
def traceTwo (r : ℝ) := T.correlation (some T.selected) (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩) (timePair r)

/-- Elementary mass-shell kernels, including finite differential orders. -/
structure Mode where
  mass : ℝ≥0
  spatialOrder : ℕ
  timeOrder : ℕ
  numerator : Space → ℝ
  continuous : Continuous numerator
  homogeneous (p : Space) (r : ℝ) : 0 < r → numerator (r • p) = r^spatialOrder * numerator p
def Mode.kernel (m : Mode) (r : ℝ) (p : Space) : ℝ :=
  let E := Real.sqrt ((m.mass:ℝ)^2 + ‖p‖^2)
  1 / (2*E) * E^m.timeOrder * m.numerator p * Real.exp (-r*E)
structure Track where
  n : ℕ
  modes : Fin n → Mode
def wickProfile (terms : List (ℂ × Track)) (r : ℝ) : ℂ :=
  (terms.map fun (c,t) => c * ((∏ i, ∫ p : Space, (t.modes i).kernel r p : ℝ) : ℂ)).sum

structure TraceTest : Prop where
  centered (f : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.TestFunction) :
    inner ℂ T.theory.fields.vacuum.1
      (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0
  amplitudePositive : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4
  shortDistance : Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
    (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))
  excludes (terms : List (ℂ × Track)) : ¬ T.traceTwo =ᶠ[𝓝[>] 0] wickProfile terms

structure Properties (order : ℕ → ℕ) : Prop where
  wilson : C.Converges order (fun v => T.correlation none (T.project ∘ v))
  reconstruction : T.Reconstructed
  ope : T.OperatorProductExpansion
  nonfree : T.TraceTest
end Hierarchy


end YangMills
end


noncomputable section
namespace YangMills.Maxwell
open Function Set
open scoped BigOperators Topology InnerProductSpace Classical

abbrev Color (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Tensor (m j : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin j => Spacetime) (Color m)
abbrev TwoJet (m j : ℕ) := Axis → Axis → Tensor m j

def partialD {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Axis) (f : Spacetime → V) (x : Spacetime) := fderiv ℝ f x (EuclideanSpace.single a 1)

def diagonal {m j : ℕ} (A : Tensor m j) (x : Spacetime) := A (fun _ => x)

/-- Ordinary curvature derivatives commute. The two form indices are antisymmetric,
and the Taylor two-form is closed and divergence-free. -/
def OnShell {m j : ℕ} (A : TwoJet m j) : Prop :=
  (∀ a b v (σ : Equiv.Perm (Fin j)), A a b (v ∘ σ) = A a b v) ∧
  (∀ a b, A a b = - A b a) ∧
  (∀ a b c x, partialD a (diagonal (A b c)) x + partialD b (diagonal (A c a)) x +
    partialD c (diagonal (A a b)) x = 0) ∧
  ∀ b x, ∑ a, partialD a (diagonal (A a b)) x = 0

/-- Coordinates on the specified shell, in a trace-normalized color frame. -/
structure Coordinates (g : GaugeGroup) where
  m : ℕ
  matrix : Color m →ₗ[ℝ] Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ
  colors : LinearMap.range matrix = g.lieAlgebra
  traceForm (c e : Color m) : -(matrix c * matrix e).trace.re =
    ((g.n+1 : ℕ) : ℝ) * inner ℝ c e
  shell (j : ℕ) : Submodule ℝ (TwoJet m j)
  shell_iff (j) (A : TwoJet m j) : A ∈ shell j ↔ OnShell A
  rank : ℕ → ℕ
  basis (j : ℕ) : Module.Basis (Fin (rank j)) ℝ (shell j)
  rotate (u : g.image) (j : ℕ) : shell j →ₗ[ℝ] shell j
  adjoint (u : g.image) (j) (A : shell j) (a b v) :
    matrix ((rotate u j A).val a b v) = u.val.val * matrix (A.val a b v) * star u.val.val

namespace Coordinates
variable {g : GaugeGroup} (B : Coordinates g)
abbrev Key := (j : ℕ) × Fin (B.rank j)
abbrev Pol := MvPolynomial B.Key ℂ
abbrev Tower := (j : ℕ) → B.shell j

def eval (A : B.Tower) : B.Pol →ₐ[ℂ] ℂ := MvPolynomial.aeval
  fun i => ((B.basis i.1).repr (A i.1) i.2 : ℝ)

/-- The total monomial weight counts each order-j curvature factor with weight j+2. -/
def Admissible (d : ℕ) (p : B.Pol) : Prop :=
  p ∈ MvPolynomial.restrictSupport ℂ {s | Finsupp.weight (fun i : B.Key => i.1+2) s ≤ d} ∧
  ∀ u : g.image, ∀ A : B.Tower, B.eval (fun j => B.rotate u j (A j)) p = B.eval A p

end Coordinates
end YangMills.Maxwell
end


open YangMills MeasureTheory Filter Set
open scoped Topology BigOperators InnerProductSpace ContDiff

/-- Through each engineering dimension, the reconstructed local fields have
the filtered gauge-invariant curvature-polynomial content of the free
short-distance comparison. -/
def HasCurvatureFieldContent {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) : Prop :=
  ∃ (B : Maxwell.Coordinates g) (sector : ℕ → Submodule ℂ B.Pol),
    (∀ d p, p ∈ sector d ↔ B.Admissible d p) ∧
    ∀ d, Nonempty (↥(sector d) ≃ₗ[ℂ] T.Field d)

/-- A window equals one near the first marked field and has compact smooth
support away from the spectator insertion points. -/
def TranslationWindow {n : ℕ} (x : Points (n + 1)) (χ : Spacetime → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ χ =ᶠ[𝓝 (x 0)] (fun _ => 1) ∧
    ∀ i : Fin n, x i.succ ∉ tsupport χ

/-- Correlation with a component of the stress tensor at a new first point. -/
def stressCorrelation {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (phase : Option T.Character) (stress : Axis → Axis → T.Field 4)
    {n : ℕ} (fields : Fin (n + 1) → T.Tag) (x : Points (n + 1))
    (a b : Axis) (y : Spacetime) : ℂ :=
  T.correlation phase (Fin.cons ⟨4, stress a b⟩ fields)
    (WithLp.toLp 2 (Fin.cons y x.ofLp))

/-- The local stress tensor generates translations by its Ward identity, and
its centered trace is the same field used by the short-distance test. -/
def HasTranslationStressTensor {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) : Prop :=
  ∃ (stress : Axis → Axis → T.Field 4) (unit : T.Field 4) (traceMean : ℂ),
    (∀ a b, stress a b = stress b a) ∧
    (∀ f : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.TestFunction,
      T.theory.fields.field (T.toLabel 4 unit) f =
        (∫ x : Spacetime, f x) • LinearMap.id) ∧
    (∑ a : Axis, stress a a) = T.centeredTrace + traceMean • unit ∧
    ∀ (phase : Option T.Character) (n : ℕ) (fields : Fin (n + 1) → T.Tag)
      (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
      ∀ (χ : Spacetime → ℝ), TranslationWindow x χ → ∀ b : Axis,
        (∀ a : Axis, Integrable (fun y : Spacetime =>
          ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y)) ∧
        -(∑ a : Axis, ∫ y : Spacetime,
          ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y) =
        fderiv ℝ (T.correlation phase fields) x (PiLp.single 2 0 (EuclideanSpace.single b 1))

/-- The spectral measure of the reconstructed time translations vanishes for
all energies strictly between zero and the gap, and has positive-energy spectrum
at a finite energy. -/
def PositiveFiniteMassGap {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) : Prop :=
  ∃ gap cutoff : ℝ, 0 < gap ∧ 0 < cutoff ∧
    T.energyMomentum.projection {p | 0 < time p ∧ time p < gap} = 0 ∧
    T.energyMomentum.projection {p | 0 < time p ∧ time p < cutoff} ≠ 0

theorem main :
    ∀ g : GaugeGroup, g.IsSimple →
      ∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory := by
  sorry

end OMA.S_wpc_yang_mills_existence_and_mass_gap

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/


/-!
# R2-v2 (not submitted): Yang–Mills existence and mass gap in two hypotheses

The owner's five parts map onto two hypotheses (v1 had four; Q2 fix gave three; Q3 proved old H3):

* old H1 (`IsSimple → 1 ≤ n`): proved inline as the lemma `simple_one_le_n`, so it is not a hypothesis.
* `H1` := owner's H2a ∧ H2b for ONE hierarchy. H2a: every simple gauge group has a regular Wilson family,
  an ordered continuum limit and a hierarchy `T` with `Properties`, curvature field content, a stress tensor
  and a nonzero trace vector `φ_trace(f) Ω`. H2b, for that same `T`: uniform clustering in Euclidean time,
  one common rate `m > 0`, correlations only ever SMEARED against continuous compactly supported tests,
  `f` in strictly time-ordered negative-time configurations, `h` in strictly time-ordered positive-time
  ones, shift `r ≥ 0`, so no coinciding points; `K` may depend on labels, `f`, `h` (the "vector").
  Q2 fix: v1 stated H2b universally over EVERY hierarchy with `Properties`. That is strictly stronger
  than needed and plausibly false, because `Properties` ties only the `none` mixture to the Wilson
  limit, so the `selected` phase is only weakly constrained by the lattice data.
* `H2` := spectral-measure form. Clustering at rate `m` implies that every diagonal spectral measure,
  pushed forward by `time`, gives zero mass to `(0, m)`.
* old `H3` (unique vacuum + nonzero trace vector ⇒ spectral mass at finite positive energy) is now
  PROVED inline (Q3, 5 Dec 2026) as `positive_energy_of_centered`, from W0 (spectral representation,
  positive energy, unique vacuum), W1's normalised vacuum and `TraceTest.centered`. So two hypotheses.

The pure lemmas `projection_eq_zero_of_diagonal` and `projection_ne_zero_of_diagonal` turn the
spectral-measure statements into the projection statements of `PositiveFiniteMassGap`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set

lemma simple_one_le_n (g : GaugeGroup) (hg : g.IsSimple) : 1 ≤ g.n := by
  obtain ⟨⟨X, _, Y, _, hXY⟩, _⟩ := hg
  by_contra h
  have h0 : g.n = 0 := by omega
  apply hXY
  have key : ∀ (m : ℕ), m = 0 → ∀ X Y : Matrix (Fin (m+1)) (Fin (m+1)) ℂ,
      X * Y - Y * X = 0 := by
    intro m hm
    subst hm
    intro X Y
    ext i j
    obtain rfl : i = 0 := Fin.ext (by omega)
    obtain rfl : j = 0 := Fin.ext (by omega)
    simp [Matrix.mul_apply, mul_comm]
  exact key g.n h0 X Y

lemma time_continuous : Continuous time :=
  PiLp.continuous_apply 2 _ timeAxis

lemma energySet_eq (c : ℝ) : {p : Spacetime | 0 < time p ∧ time p < c} = time ⁻¹' Ioo 0 c := rfl

lemma energySet_measurable (c : ℝ) : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < c} := by
  rw [energySet_eq]; exact time_continuous.measurable measurableSet_Ioo

lemma projection_eq_zero_of_diagonal {H : HilbertSpace} (E : EnergyMomentumMeasure H) (c : ℝ)
    (h : ∀ ψ : H.carrier, (E.diagonal ψ).map time (Ioo 0 c) = 0) :
    E.projection {p | 0 < time p ∧ time p < c} = 0 := by
  have hS := energySet_measurable c
  set P := E.projection {p : Spacetime | 0 < time p ∧ time p < c} with hPdef
  have hidem : P.comp P = P := by rw [hPdef, E.intersection hS hS, Set.inter_self]
  have hadj : P.adjoint = P := E.selfAdjoint hS
  ext ψ
  have hmass : E.diagonal ψ {p : Spacetime | 0 < time p ∧ time p < c} = 0 := by
    have := h ψ
    rwa [Measure.map_apply time_continuous.measurable measurableSet_Ioo, ← energySet_eq] at this
  have hin : inner ℂ ψ (P ψ) = 0 := by
    rw [hPdef, ← E.diagonalIdentity hS ψ]
    simp [Measure.real, hmass]
  have hsq : inner ℂ (P ψ) (P ψ) = (0 : ℂ) := by
    calc inner ℂ (P ψ) (P ψ) = inner ℂ ψ (P.adjoint (P ψ)) :=
          (ContinuousLinearMap.adjoint_inner_right P ψ (P ψ)).symm
      _ = inner ℂ ψ ((P.comp P) ψ) := by rw [hadj]; rfl
      _ = inner ℂ ψ (P ψ) := by rw [hidem]
      _ = 0 := hin
  simpa using inner_self_eq_zero.mp hsq

lemma projection_ne_zero_of_diagonal {H : HilbertSpace} (E : EnergyMomentumMeasure H) (c : ℝ)
    (ψ : H.carrier) (h : (E.diagonal ψ).map time (Ioo 0 c) ≠ 0) :
    E.projection {p | 0 < time p ∧ time p < c} ≠ 0 := by
  intro hP
  apply h
  have hS := energySet_measurable c
  rw [Measure.map_apply time_continuous.measurable measurableSet_Ioo, ← energySet_eq]
  have hid := E.diagonalIdentity hS ψ
  rw [hP] at hid
  simp only [ContinuousLinearMap.zero_apply, inner_zero_right, Complex.ofReal_eq_zero] at hid
  rw [Measure.real] at hid
  exact ((ENNReal.toReal_eq_zero_iff _).mp hid).resolve_right (measure_ne_top _ _)

lemma spatial_continuous : Continuous spatial := by
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ _)

lemma forwardCone_measurable : MeasurableSet forwardCone :=
  (isClosed_le spatial_continuous.norm time_continuous).measurableSet

lemma eq_zero_of_cone {p : Spacetime} (hpc : p ∈ forwardCone) (ht : time p ≤ 0) : p = 0 := by
  have hpc' : ‖spatial p‖ ≤ time p := hpc
  have hn : ‖spatial p‖ = 0 := le_antisymm (hpc'.trans ht) (norm_nonneg _)
  have ht0 : time p = 0 := le_antisymm ht (le_trans (norm_nonneg _) hpc')
  have hs0 : spatial p = 0 := norm_eq_zero.mp hn
  have hall : ∀ i : Axis, p i = 0 := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · first
      | exact ht0
      | (simp only [time] at ht0; exact ht0)
      | (simp only [time, timeAxis] at ht0; simpa using ht0)
    · have := congrArg (fun v : Space => v j) hs0
      simpa [spatial] using this
  first
  | (ext i; simpa using hall i)
  | (apply PiLp.ext; intro i; simpa using hall i)

/-- Old H3, proved (Q3): under W0 and a normalised vacuum, a nonzero vector orthogonal to the
vacuum has spectral mass at some finite positive energy. -/
lemma positive_energy_of_centered {H : HilbertSpace} {L : FieldLabels} (θ : WightmanTheory H L)
    (hW : θ.W0) (hΩ : ‖θ.fields.vacuum.1‖ = 1) (ψ : H.carrier)
    (hc : inner ℂ θ.fields.vacuum.1 ψ = 0) (hψ : ψ ≠ 0) :
    ∃ cutoff : ℝ, 0 < cutoff ∧
      (θ.energyMomentum.diagonal ψ).map time (Ioo 0 cutoff) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hpos : ∀ c : ℝ, 0 < c → (θ.energyMomentum.diagonal ψ) (time ⁻¹' Ioo 0 c) = 0 := fun c hc' => by
    rw [← Measure.map_apply time_continuous.measurable measurableSet_Ioo]; exact hcon c hc'
  have hIoi : (θ.energyMomentum.diagonal ψ) (time ⁻¹' Ioi 0) = 0 := by
    have hU : time ⁻¹' Ioi (0:ℝ) = ⋃ n : ℕ, time ⁻¹' Ioo 0 ((n:ℝ) + 1) := by
      ext p
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_Ioo]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_gt (time p)
        exact ⟨n, h, by linarith⟩
      · rintro ⟨n, h, -⟩; exact h
    rw [hU]
    exact measure_iUnion_null fun n => hpos _ (by positivity)
  have hcone : (θ.energyMomentum.diagonal ψ) forwardConeᶜ = 0 := by
    have hid := θ.energyMomentum.diagonalIdentity forwardCone_measurable.compl ψ
    rw [hW.positiveEnergy] at hid
    simp only [ContinuousLinearMap.zero_apply, inner_zero_right, Complex.ofReal_eq_zero] at hid
    rw [Measure.real] at hid
    exact ((ENNReal.toReal_eq_zero_iff _).mp hid).resolve_right (measure_ne_top _ _)
  have hae : ∀ᵐ p ∂(θ.energyMomentum.diagonal ψ), p = 0 := by
    rw [ae_iff]
    refine measure_mono_null ?_ (measure_union_null hcone hIoi)
    intro p hp
    by_contra hq
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_preimage, mem_Ioi, not_lt] at hq
    exact hp (eq_zero_of_cone hq.1 hq.2)
  have hchar : ∀ x, charFun (θ.energyMomentum.diagonal ψ) x = charFun (θ.energyMomentum.diagonal ψ) 0 := by
    intro x
    simp only [charFun_apply]
    apply integral_congr_ae
    filter_upwards [hae] with p hp
    subst hp
    simp
  have hfix : ∀ x, θ.translations.operator x ψ = ψ := by
    intro x
    have hx := hW.spectralRepresentation ψ x
    have h0 := hW.spectralRepresentation ψ 0
    rw [θ.translations.identity] at h0
    have h1 : inner ℂ ψ (θ.translations.operator x ψ) = inner ℂ ψ ψ := by
      rw [← hx, hchar x, h0]; simp
    have h2 : inner ℂ (θ.translations.operator x ψ) (θ.translations.operator x ψ) =
        inner ℂ ψ ψ := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, θ.translations.unitary]
    have h3 : inner ℂ (θ.translations.operator x ψ) ψ = inner ℂ ψ ψ := by
      rw [← inner_conj_symm, h1, inner_conj_symm]
    have h4 : inner ℂ (θ.translations.operator x ψ - ψ) (θ.translations.operator x ψ - ψ) =
        (0 : ℂ) := by
      simp only [inner_sub_left, inner_sub_right]
      rw [h1, h2, h3]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h4)
  obtain ⟨s, hs⟩ := hW.uniqueVacuum ψ hfix
  rw [← hs, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ] at hc
  simp at hc
  exact hψ (by rw [← hs, hc, zero_smul])

/-- Owner's H2a ∧ H2b for ONE hierarchy: existence (with a nonzero trace vector) and, for that same
hierarchy, uniform smeared clustering in Euclidean time with one common rate `m`
(constant `K` may depend on the vector). Existential, not universal: see header (Q2 fix, 5 Dec). -/
def H1 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧
      (∃ f : YangMills.TestFunction,
        (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 ≠ 0) ∧
    ∃ m : ℝ, 0 < m ∧
    ∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag) (f : Points n → ℂ) (h : Points k → ℂ),
      Continuous f → HasCompactSupport f →
      tsupport f ⊆ {x | StrictMono (fun i => time (x i)) ∧ ∀ i, time (x i) < 0} →
      Continuous h → HasCompactSupport h →
      tsupport h ⊆ {y | StrictMono (fun i => time (y i)) ∧ ∀ i, 0 < time (y i)} →
      ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
        ‖(∫ x : Points n, ∫ y : Points k,
            T.correlation (some T.selected) (Fin.append a b)
              (WithLp.toLp 2 (Fin.append x.ofLp
                (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) * f x * h y) -
          (∫ x : Points n, T.correlation (some T.selected) a x * f x) *
          (∫ y : Points k, T.correlation (some T.selected) b y * h y)‖ ≤
          K * Real.exp (-m * r)

/-- Spectral-measure form: smeared clustering at rate `m` empties `(0, m)` in every diagonal measure. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order → ∀ m : ℝ, 0 < m →
    (∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag) (f : Points n → ℂ) (h : Points k → ℂ),
      Continuous f → HasCompactSupport f →
      tsupport f ⊆ {x | StrictMono (fun i => time (x i)) ∧ ∀ i, time (x i) < 0} →
      Continuous h → HasCompactSupport h →
      tsupport h ⊆ {y | StrictMono (fun i => time (y i)) ∧ ∀ i, 0 < time (y i)} →
      ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
        ‖(∫ x : Points n, ∫ y : Points k,
            T.correlation (some T.selected) (Fin.append a b)
              (WithLp.toLp 2 (Fin.append x.ofLp
                (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) * f x * h y) -
          (∫ x : Points n, T.correlation (some T.selected) a x * f x) *
          (∫ y : Points k, T.correlation (some T.selected) b y * h y)‖ ≤
          K * Real.exp (-m * r)) →
    ∀ ψ : T.H.carrier, (T.theory.energyMomentum.diagonal ψ).map time (Ioo 0 m) = 0

theorem main : H1 → H2 → type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  intro h1 h2 g hg
  obtain ⟨C, hC, order, ho, T, hP, hCur, hS, ⟨f, hf⟩, m, hm, hcl⟩ := h1 g hg
  have hgap := h2 g C order T hP m hm hcl
  obtain ⟨c, hc, hne⟩ := positive_energy_of_centered T.theory hP.reconstruction.wightman.w0
    hP.reconstruction.wightman.w1.domain.normalizedVacuum _ (hP.nonfree.centered f) hf
  exact ⟨C, hC, order, ho, T, hP, hCur, hS, m, c, hm, hc,
    projection_eq_zero_of_diagonal _ m hgap, projection_ne_zero_of_diagonal _ c _ hne⟩

/-- Session 12 scratch lemma (not part of the reduction): for n = 1 `Reconstructed.boundary` with
height 0 is an exact identity, no limit needed. Fix after check 3: names live in `Hierarchy`. -/
theorem n1_boundary_exact {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 1 → T.Tag) (tests : Fin 1 → TestFunction) :
    (∫ x : Points 1, T.continuation v (fun i => ((time (x.ofLp i) : ℝ) : ℂ))
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) =
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests := by
  have hcs : ∀ (r : ℝ) (x : Points 1), Hierarchy.complexShift r (fun _ => (0 : ℝ)) x =
      fun i => ((time (x.ofLp i) : ℝ) : ℂ) := by
    intro r x
    funext i
    first
    | (unfold Hierarchy.complexShift; simp)
    | (simp [Hierarchy.complexShift])
    | (show _ + _ = _; simp)
  have h := hR.boundary v (fun _ => 0) (Subsingleton.strictMono _) tests
  simp only [hcs] at h
  exact tendsto_const_nhds_iff.mp h

open Filter Topology in
/-- Session 13 scratch lemma (not part of the reduction): if the Wightman value is nonzero, the
smeared continuation integrand in `Reconstructed.boundary` is integrable for all small `r > 0`
(otherwise its Bochner integral is junk `0` frequently, contradicting the nonzero limit). -/
theorem integrable_of_boundary_ne_zero {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ)
    (hh : StrictMono height) (tests : Fin n → TestFunction)
    (hne : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun x : Points n =>
      T.continuation v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) := by
  by_contra hc
  rw [Filter.not_eventually] at hc
  have hb := (hR.boundary v height hh tests).eventually_ne hne
  obtain ⟨r, hr1, hr2⟩ := (hc.and_eventually hb).exists
  exact hr2 (integral_undef hr1)

/-! Session 14 scratch lemmas (not part of the reduction): slot additivity and the slot extension. -/

lemma vector_cons14 {H : HilbertSpace} {L : FieldLabels} (F : FieldSystem H L)
    (a : L.carrier × TestFunction) (w : List (L.carrier × TestFunction)) :
    F.vector (a :: w) = F.field a.1 a.2 (F.vector w) := by
  first
  | rfl
  | simp [FieldSystem.vector]

lemma vector_ofFn_add14 {H : HilbertSpace} {L : FieldLabels} (F : FieldSystem H L) :
    ∀ (n : ℕ) (lab : Fin n → L.carrier) (t1 t2 t3 : Fin n → TestFunction) (j : Fin n),
      (∀ i, i ≠ j → t1 i = t3 i) → (∀ i, i ≠ j → t2 i = t3 i) → t3 j = t1 j + t2 j →
      F.vector (List.ofFn fun i => (lab i, t3 i)) =
        F.vector (List.ofFn fun i => (lab i, t1 i)) + F.vector (List.ofFn fun i => (lab i, t2 i)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ j; exact j.elim0
  | succ n ih =>
    intro lab t1 t2 t3 j h1 h2 h3
    simp only [List.ofFn_succ, vector_cons14]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · have e1 : ∀ i : Fin n, t1 i.succ = t3 i.succ := fun i => h1 _ (Fin.succ_ne_zero i)
      have e2 : ∀ i : Fin n, t2 i.succ = t3 i.succ := fun i => h2 _ (Fin.succ_ne_zero i)
      simp only [e1, e2, h3, map_add, LinearMap.add_apply]
    · have hih : F.vector (List.ofFn fun i : Fin n => (lab i.succ, t3 i.succ)) =
          F.vector (List.ofFn fun i : Fin n => (lab i.succ, t1 i.succ)) +
            F.vector (List.ofFn fun i : Fin n => (lab i.succ, t2 i.succ)) :=
        ih (fun i => lab i.succ) (fun i => t1 i.succ) (fun i => t2 i.succ) (fun i => t3 i.succ) j'
          (fun i hi => h1 _ (fun h => hi (Fin.succ_injective _ h)))
          (fun i hi => h2 _ (fun h => hi (Fin.succ_injective _ h))) h3
      rw [h1 0 (Fin.succ_ne_zero j').symm, h2 0 (Fin.succ_ne_zero j').symm, hih, map_add]

/-- VERIFIED target: `vacuumExpectation` is additive in one test slot. -/
lemma vacuumExpectation_slot_add14 {H : HilbertSpace} {L : FieldLabels} (F : FieldSystem H L)
    {n : ℕ} (lab : Fin n → L.carrier) (t1 t2 t3 : Fin n → TestFunction) (j : Fin n)
    (h1 : ∀ i, i ≠ j → t1 i = t3 i) (h2 : ∀ i, i ≠ j → t2 i = t3 i) (h3 : t3 j = t1 j + t2 j) :
    F.vacuumExpectation lab t3 = F.vacuumExpectation lab t1 + F.vacuumExpectation lab t2 := by
  unfold FieldSystem.vacuumExpectation
  rw [vector_ofFn_add14 F n lab t1 t2 t3 j h1 h2 h3, Submodule.coe_add, inner_add_right]

lemma tensorTest_slot_add14 {n : ℕ} (t1 t2 t3 : Fin n → TestFunction) (j : Fin n)
    (h1 : ∀ i, i ≠ j → t1 i = t3 i) (h2 : ∀ i, i ≠ j → t2 i = t3 i) (h3 : t3 j = t1 j + t2 j)
    (x : Points n) :
    Hierarchy.tensorTest t3 x = Hierarchy.tensorTest t1 x + Hierarchy.tensorTest t2 x := by
  unfold Hierarchy.tensorTest
  have e1 : ∏ i ∈ ({j}ᶜ : Finset (Fin n)), t1 i (x.ofLp i) =
      ∏ i ∈ ({j}ᶜ : Finset (Fin n)), t3 i (x.ofLp i) :=
    Finset.prod_congr rfl fun i hi => by rw [h1 i (by simpa using hi)]
  have e2 : ∏ i ∈ ({j}ᶜ : Finset (Fin n)), t2 i (x.ofLp i) =
      ∏ i ∈ ({j}ᶜ : Finset (Fin n)), t3 i (x.ofLp i) :=
    Finset.prod_congr rfl fun i hi => by rw [h2 i (by simpa using hi)]
  rw [Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j,
    Fintype.prod_eq_mul_prod_compl j, e1, e2, h3]
  first
  | (rw [SchwartzMap.add_apply]; ring)
  | (simp only [SchwartzMap.add_apply]; ring)
  | (simp; ring)

open Filter Topology in
/-- Session 14 slot extension: if ONE test in slot `j` (others fixed) has nonzero Wightman value,
then the smeared continuation integrand is eventually integrable for EVERY test in slot `j`. -/
theorem integrable_slot_extension14 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ)
    (hh : StrictMono height) (tests tg : Fin n → TestFunction) (j : Fin n)
    (hoff : ∀ i, i ≠ j → tg i = tests i)
    (hne : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tg ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun x : Points n =>
      T.continuation v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) := by
  by_cases h0 : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests = 0
  · set s : Fin n → TestFunction := Function.update tests j (tests j + tg j) with hsdef
    have s1 : ∀ i, i ≠ j → tests i = s i := fun i hi => by simp [hsdef, Function.update_apply, hi]
    have s2 : ∀ i, i ≠ j → tg i = s i := fun i hi => by
      rw [hoff i hi]; simp [hsdef, Function.update_apply, hi]
    have s3 : s j = tests j + tg j := by simp [hsdef]
    have hs : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) s ≠ 0 := by
      rw [vacuumExpectation_slot_add14 _ _ tests tg s j s1 s2 s3, h0, zero_add]; exact hne
    filter_upwards [integrable_of_boundary_ne_zero T hR v height hh s hs,
      integrable_of_boundary_ne_zero T hR v height hh tg hne] with r is ig
    refine (is.sub ig).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    rw [tensorTest_slot_add14 tests tg s j s1 s2 s3 x]
    ring
  · exact integrable_of_boundary_ne_zero T hR v height hh tests h0


/-! Session 31 scratch (Q7 step E + F glue, NOT a reduction, never submitted). The lint forbids defs other than
H1..H4, so Session 30's Q7E defs become existence lemmas here. -/

theorem q7_points1_equiv : ∃ Φ : Points 1 ≃ᵐ ℝ × Space, MeasurePreserving Φ ∧
    ∀ x : Points 1, Φ x = (time (x.ofLp 0), spatial (x.ofLp 0)) := by
  let p1Iso : Points 1 ≃ₗᵢ[ℝ] Spacetime :=
    { toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 1 → Spacetime)).trans
        (LinearEquiv.funUnique (Fin 1) ℝ Spacetime)
      norm_map' := by
        intro x
        first
          | simp [PiLp.norm_eq_of_L2, LinearEquiv.funUnique]
          | (rw [PiLp.norm_eq_of_L2]; simp [LinearEquiv.funUnique, Real.sqrt_sq (norm_nonneg _)]) }
  have h0 : MeasurePreserving (p1Iso.toHomeomorph.toMeasurableEquiv) := p1Iso.measurePreserving
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))
  have hsa3 : ∀ i : Fin 3, (3 : Fin 4).succAbove i = i.castSucc := fun i => Fin.succAbove_last_apply i
  refine ⟨(p1Iso.toHomeomorph.toMeasurableEquiv).trans
    (((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3))).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))),
    h3.comp (h2.comp (h1.comp h0)), ?_⟩
  intro x
  refine Prod.ext rfl ?_
  first
    | (simp [spatial, p1Iso, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr]
       first
         | (funext i; simp only [Fin.removeNth]; exact congrArg (x.ofLp 0).ofLp (Fin.succAbove_last_apply i))
         | (funext i; exact congrArg (x.ofLp 0).ofLp (hsa3 i))
         | (ext i; simp [Fin.removeNth, hsa3])
         | (ext i; rfl))
    | (ext i; simp [spatial, p1Iso, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr,
        Fin.removeNth, hsa3])
    | (ext i; exact congrArg (x.ofLp 0).ofLp (hsa3 i))

open scoped ContDiff in
theorem q7_pull_test (g0 : ℝ × Space → ℂ) (hg : ContDiff ℝ ∞ g0) (hc : HasCompactSupport g0) :
    ∃ φ : TestFunction, ∀ y : Spacetime, φ y = g0 (time y, spatial y) := by
  let ψlin : Spacetime ≃ₗ[ℝ] ℝ × Space :=
    { toFun := fun y => (time y, spatial y)
      invFun := fun p => WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => p.2.ofLp i) p.1)
      map_add' := fun a b => Prod.ext (by first | simp [time] | rfl) (by first | (ext i; simp [spatial]) | rfl)
      map_smul' := fun c a => Prod.ext (by first | simp [time] | rfl) (by first | (ext i; simp [spatial]) | rfl)
      left_inv := fun y => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · first
            | (simp only [time, spatial, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
            | (simp [time, spatial, timeAxis, Fin.snoc])
            | (simp [time, spatial, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
        · simp [time, spatial]
      right_inv := fun p => Prod.ext (by
          first
            | (simp only [time, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
            | (simp [time, timeAxis, Fin.snoc])
            | (simp [time, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _))
        (by ext i; simp [spatial]) }
  let ψL : Spacetime ≃L[ℝ] ℝ × Space := ψlin.toContinuousLinearEquiv
  exact ⟨HasCompactSupport.toSchwartzMap (f := g0 ∘ ψL) (hc.comp_homeomorph ψL.toHomeomorph)
    (hg.comp ψL.contDiff), fun y => rfl⟩

open scoped ContDiff in
/-- Q7 step F glue: two reconstructed hierarchies with the same one-point Wightman data have the
same smeared real-time one-point continuation, against every C_c^∞ test on ℝ × Space. This is the
hypothesis `h` of the abstract `Q7.n1_unique` (Session 29) for `F z s := T.continuation v (fun _ => z) (fun _ => s)`. -/
theorem q7_n1_smeared {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) (v : Fin 1 → T.Tag) (v' : Fin 1 → T'.Tag)
    (hW : ∀ tests : Fin 1 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    (g0 : ℝ × Space → ℂ) (hg : ContDiff ℝ ∞ g0) (hc : HasCompactSupport g0) :
    ∫ p : ℝ × Space, T.continuation v (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p =
      ∫ p : ℝ × Space, T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p := by
  obtain ⟨Φ, hΦ, hΦx⟩ := q7_points1_equiv
  obtain ⟨φ, hφ⟩ := q7_pull_test g0 hg hc
  have key : ∀ (S : Hierarchy C) (w : Fin 1 → S.Tag) (x : Points 1),
      S.continuation w (fun i => ((time (x.ofLp i) : ℝ) : ℂ)) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest (fun _ => φ) x =
        (fun p : ℝ × Space => S.continuation w (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p) (Φ x) := by
    intro S w x
    rw [hΦx x]
    have k1 : (fun i : Fin 1 => ((time (x.ofLp i) : ℝ) : ℂ)) = fun _ => ((time (x.ofLp 0) : ℝ) : ℂ) := by
      funext i
      first | rw [Subsingleton.elim i 0] | (fin_cases i; rfl)
    have k2 : Hierarchy.spatialPoints x = fun _ : Fin 1 => spatial (x.ofLp 0) := by
      funext i
      first | (rw [Subsingleton.elim i 0]; rfl) | (fin_cases i; rfl) | (simp [Hierarchy.spatialPoints])
    have k3 : Hierarchy.tensorTest (fun _ : Fin 1 => φ) x = g0 (time (x.ofLp 0), spatial (x.ofLp 0)) := by
      rw [← hφ]
      first | rfl | simp [Hierarchy.tensorTest] | (unfold Hierarchy.tensorTest; simp)
    rw [k1, k2, k3]
  calc ∫ p : ℝ × Space, T.continuation v (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p
      = ∫ x : Points 1, (fun p : ℝ × Space =>
          T.continuation v (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p) (Φ x) :=
        (hΦ.integral_comp' _).symm
    _ = ∫ x : Points 1, T.continuation v (fun i => ((time (x.ofLp i) : ℝ) : ℂ))
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest (fun _ => φ) x := by
        congr 1; funext x; exact (key T v x).symm
    _ = T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) (fun _ => φ) :=
        n1_boundary_exact T hR v (fun _ => φ)
    _ = T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) (fun _ => φ) :=
        hW _
    _ = ∫ x : Points 1, T'.continuation v' (fun i => ((time (x.ofLp i) : ℝ) : ℂ))
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest (fun _ => φ) x :=
        (n1_boundary_exact T' hR' v' (fun _ => φ)).symm
    _ = ∫ x : Points 1, (fun p : ℝ × Space =>
          T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p) (Φ x) := by
        congr 1; funext x; exact key T' v' x
    _ = ∫ p : ℝ × Space, T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p := by
        first
          | exact (hΦ.integral_comp' _).symm.symm
          | exact ((hΦ.integral_comp' (fun p : ℝ × Space =>
              T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p)).symm).symm
          | (refine Eq.symm ?_; exact (hΦ.integral_comp' _).symm)
          | (convert hΦ.integral_comp' (fun p : ℝ × Space =>
              T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p) using 0)


/-! Session 32 (Q7 steps (a), (b)): entire real-time slices and smooth Euclidean slices, n = 1. -/

theorem q7_entire_slice {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 1 → T.Tag) (s : Space) :
    Differentiable ℂ (fun z : ℂ => T.continuation v (fun _ => z) (fun _ => s)) := by
  have htube : Hierarchy.orderedTube 1 = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    show StrictMono fun i => (z i).im
    intro i j hij
    exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  have hd : DifferentiableOn ℂ (fun z => T.continuation v z (fun _ => s)) Set.univ := by
    rw [← htube]; exact hR.analytic v (fun _ => s)
  have hd' : Differentiable ℂ (fun z : Fin 1 → ℂ => T.continuation v z (fun _ => s)) :=
    differentiableOn_univ.mp hd
  have hc : Differentiable ℂ (fun z : ℂ => (fun _ : Fin 1 => z)) :=
    differentiable_pi.mpr (fun _ => differentiable_id)
  exact hd'.comp hc

theorem q7_psiL : ∃ ψL : Spacetime ≃L[ℝ] ℝ × Space, ∀ y : Spacetime, ψL y = (time y, spatial y) := by
  let ψlin : Spacetime ≃ₗ[ℝ] ℝ × Space :=
    { toFun := fun y => (time y, spatial y)
      invFun := fun p => WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => p.2.ofLp i) p.1)
      map_add' := fun a b => Prod.ext (by first | simp [time] | rfl) (by first | (ext i; simp [spatial]) | rfl)
      map_smul' := fun c a => Prod.ext (by first | simp [time] | rfl) (by first | (ext i; simp [spatial]) | rfl)
      left_inv := fun y => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · first
            | (simp only [time, spatial, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
            | (simp [time, spatial, timeAxis, Fin.snoc])
            | (simp [time, spatial, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
        · simp [time, spatial]
      right_inv := fun p => Prod.ext (by
          first
            | (simp only [time, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
            | (simp [time, timeAxis, Fin.snoc])
            | (simp [time, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _))
        (by ext i; simp [spatial]) }
  exact ⟨ψlin.toContinuousLinearEquiv, fun y => rfl⟩

open scoped ContDiff in
theorem q7_smooth_slice {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 1 → T.Tag) :
    ContDiff ℝ ∞ (fun p : ℝ × Space =>
      T.continuation v (fun _ => (p.1 : ℂ) * Complex.I) (fun _ => p.2)) := by
  obtain ⟨ψL, hψ⟩ := q7_psiL
  let L : ℝ × Space → Points 1 := fun p => WithLp.toLp 2 (fun _ : Fin 1 => ψL.symm p)
  have hL : ContDiff ℝ ∞ L := by
    first
      | exact (contDiff_piLp 2).mpr (fun _ => ψL.symm.contDiff)
      | exact (contDiff_piLp (p := 2)).mpr (fun _ => ψL.symm.contDiff)
      | exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => Spacetime)).symm.contDiff).comp
          (contDiff_pi.mpr (fun _ => ψL.symm.contDiff))
  have hsm : ContDiff ℝ ∞ (T.correlation (some T.selected) v) := by
    refine contDiffOn_univ.mp ((hR.smooth (some T.selected) v).mono (fun x _ => ?_))
    show Function.Injective x.ofLp
    exact Function.injective_of_subsingleton _
  have heq : (fun p : ℝ × Space =>
      T.continuation v (fun _ => (p.1 : ℂ) * Complex.I) (fun _ => p.2)) =
      fun p => T.correlation (some T.selected) v (L p) := by
    funext p
    have hp := hψ (ψL.symm p)
    rw [ψL.apply_symm_apply] at hp
    have ht : time (ψL.symm p) = p.1 := (congrArg Prod.fst hp).symm
    have hs : spatial (ψL.symm p) = p.2 := (congrArg Prod.snd hp).symm
    have e1 : Hierarchy.imaginaryTimes (L p) = fun _ => (p.1 : ℂ) * Complex.I := by
      funext i
      show ((time ((L p).ofLp i) : ℝ) : ℂ) * Complex.I = _
      rw [show (L p).ofLp i = ψL.symm p from rfl, ht]
    have e2 : Hierarchy.spatialPoints (L p) = fun _ => p.2 := by
      funext i
      show spatial ((L p).ofLp i) = _
      rw [show (L p).ofLp i = ψL.symm p from rfl, hs]
    rw [← hR.root v (L p) (by
      intro i j hij
      exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)), e1, e2]
  rw [heq]
  exact hsm.comp hL

/-! Session 32 (Q7 step (c)): the abstract n = 1 uniqueness argument, with helper defs inlined. -/
section Q7N1
open Filter Topology Complex
open scoped Nat ContDiff
theorem q7n1_slice_taylor (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (z : ℂ) (s : Space) :
    ∑' m, (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m = G z s := by
  first
    | exact Complex.taylorSeries_eq_of_entire' 0 z (hG s)
    | exact Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) (hG s)

theorem q7n1_iteratedDeriv_ofReal_entire (f : ℂ → ℂ) (hf : Differentiable ℂ f) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => f t) = fun t : ℝ => iteratedDeriv k f t := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hd : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) (t : ℂ) := by
      rw [iteratedDeriv_succ]
      exact (hf.contDiff.differentiable_iteratedDeriv' k).differentiableAt.hasDerivAt
    exact hd.comp_ofReal.deriv

theorem q7n1_param_iteratedDeriv_contDiff (S : ℝ × Space → ℂ) (hS : ContDiff ℝ ∞ S) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × Space => iteratedDeriv k (fun t : ℝ => S (t, p.2)) p.1) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hS
  | succ k ih =>
    rw [contDiff_infty]
    intro N
    have hu : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × Space) (t : ℝ) =>
        iteratedDeriv k (fun t : ℝ => S (t, p.2)) t) :=
      ih.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hu' : ContDiff ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry fun (p : ℝ × Space) (t : ℝ) =>
        iteratedDeriv k (fun t : ℝ => S (t, p.2)) t) := contDiff_infty.1 hu (N + 1)
    have h2 := hu'.fderiv (contDiff_fst (n := (N : WithTop ℕ∞)))
      (by first | exact le_of_eq (Nat.cast_succ N).symm | (push_cast; exact le_rfl) | norm_cast)
    have h3 := h2.clm_apply (contDiff_const (c := (1 : ℝ)))
    simp only [iteratedDeriv_succ]
    exact h3

theorem q7n1_coeff_continuous (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2)) (m : ℕ) :
    Continuous ((fun s => iteratedDeriv m (fun z => G z s) 0)) := by
  have hR := q7n1_param_iteratedDeriv_contDiff (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2) hS m
  have hRc : Continuous (fun s : Space => iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0) :=
    hR.continuous.comp (continuous_const.prodMk continuous_id)
  have hkey : ∀ s, iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0 = I ^ m * (iteratedDeriv m (fun z => G z s) 0) := by
    intro s
    have hgI : Differentiable ℂ (fun z => G (z * I) s) := (hG s).comp (differentiable_id.mul_const I)
    have h1 : iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0
        = iteratedDeriv m (fun z => G (z * I) s) ((0 : ℝ) : ℂ) :=
      congrFun (q7n1_iteratedDeriv_ofReal_entire (fun z => G (z * I) s) hgI m) 0
    have h2 : iteratedDeriv m (fun x => G (I * x) s) 0 = I ^ m * iteratedDeriv m (fun z => G z s) (I * 0) :=
      congrFun (iteratedDeriv_comp_const_mul (f := fun z => G z s) ((hG s).contDiff) I) 0
    have hfun : (fun z : ℂ => G (z * I) s) = fun x => G (I * x) s := by
      funext z; rw [mul_comm]
    rw [h1, Complex.ofReal_zero, hfun, h2, mul_zero]
    all_goals rfl
  have hI : (I ^ m : ℂ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have heq : (fun s => iteratedDeriv m (fun z => G z s) 0) = fun s => (I ^ m)⁻¹ * iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0 := by
    funext s
    rw [hkey s, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]
  rw [heq]
  exact continuous_const.mul hRc

theorem q7n1_goodSet_cover (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (ρ : ℝ) (hρ : 0 < ρ) :
    (⋃ N : ℕ, ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m})) = univ := by
  refine eq_univ_of_forall fun s => ?_
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hG s).continuous.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine mem_iUnion.2 ⟨N, fun m => ?_⟩
  have hρm : (0 : ℝ) < ρ ^ m := pow_pos hρ m
  have hf : (0 : ℝ) ≤ (m ! : ℝ) := by positivity
  calc ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ (m ! : ℝ) * C / ρ ^ m :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hρ (hG s).diffContOnCl hC
    _ ≤ (m ! : ℝ) * N / ρ ^ m := by
        apply div_le_div_of_nonneg_right _ hρm.le
        exact mul_le_mul_of_nonneg_left hN hf
    _ = N * (m ! : ℝ) / ρ ^ m := by ring

theorem q7n1_goodSet_closed (G : ℂ → Space → ℂ) (hc : ∀ m, Continuous ((fun s => iteratedDeriv m (fun z => G z s) 0))) (ρ : ℝ) (N : ℕ) :
    IsClosed (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m})) := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun m => isClosed_le (hc m).norm continuous_const

theorem q7n1_good_dense (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2)) (ρ : ℝ) (hρ : 0 < ρ) :
    Dense (⋃ N : ℕ, interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m}))) :=
  dense_iUnion_interior_of_closed (fun N => q7n1_goodSet_closed G (q7n1_coeff_continuous G hG hS) ρ N)
    (q7n1_goodSet_cover G hG ρ hρ)

theorem q7n1_bound_on_good (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (ρ : ℝ) (hρ : 0 < ρ)
    (N : ℕ) (s : Space) (hs : s ∈ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m})) (z : ℂ) (hz : ‖z‖ ≤ ρ / 2) : ‖G z s‖ ≤ 2 * N := by
  have hterm : ∀ m : ℕ, ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖ ≤ (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
    intro m
    rw [sub_zero, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hfp : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hρm : (0 : ℝ) < ρ ^ m := pow_pos hρ m
    have hzm : ‖z‖ ^ m ≤ (ρ / 2) ^ m := pow_le_pow_left₀ (norm_nonneg z) hz m
    have hcm : ‖(iteratedDeriv m (fun z => G z s) 0)‖ ≤ N * (m ! : ℝ) / ρ ^ m := hs m
    have hNn : (0 : ℝ) ≤ N * (m ! : ℝ) / ρ ^ m := by positivity
    calc (m ! : ℝ)⁻¹ * ‖(iteratedDeriv m (fun z => G z s) 0)‖ * ‖z‖ ^ m
        ≤ (m ! : ℝ)⁻¹ * (N * (m ! : ℝ) / ρ ^ m) * (ρ / 2) ^ m := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hcm (by positivity)) hzm (by positivity)
          positivity
      _ = (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
          rw [div_pow, one_div_pow]
          field_simp
  have hsum : Summable (fun m : ℕ => (N : ℝ) * ((1 : ℝ) / 2) ^ m) := summable_geometric_two.mul_left _
  have hsn : Summable (fun m : ℕ => ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  calc ‖G z s‖ = ‖∑' m : ℕ, (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖ := by
        rw [q7n1_slice_taylor G hG z s]
    _ ≤ ∑' m : ℕ, ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' m : ℕ, (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
        first
          | exact hsn.tsum_le_tsum hterm hsum
          | exact tsum_le_tsum hterm hsn hsum
    _ = 2 * N := by rw [tsum_mul_left, tsum_geometric_two]; ring

theorem q7n1_real_slice_measurable (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2)) :
    Measurable (fun p : ℝ × Space => G (p.1 : ℂ) p.2) := by
  have hc := q7n1_coeff_continuous G hG hS
  refine measurable_of_tendsto_metrizable
    (f := fun M (p : ℝ × Space) => ∑ m ∈ Finset.range M, (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m)
    (fun M => ?_) ?_
  · apply Continuous.measurable
    exact continuous_finsetSum _ fun m _ => (continuous_const.mul ((hc m).comp continuous_snd)).mul
      (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).pow m)
  · rw [tendsto_pi_nhds]
    intro p
    have hs : HasSum (fun m : ℕ => (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m) (G (p.1 : ℂ) p.2) := by
      have h0 := Complex.hasSum_taylorSeries_of_entire (hG p.2) 0 (p.1 : ℂ)
      simp only [smul_eq_mul] at h0
      have hterms : (fun m : ℕ => (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m)
          = fun n : ℕ => (n ! : ℂ)⁻¹ * (((p.1 : ℂ) - 0) ^ n * iteratedDeriv n (fun z => G z p.2) 0) := by
        funext m
        ring
      rw [hterms]
      exact h0
    exact hs.tendsto_sum_nat

theorem q7n1_zero_ae_of_tests (f : ℝ × Space → ℂ) (U : Set (ℝ × Space)) (hU : IsOpen U)
    (hf : LocallyIntegrableOn f U volume)
    (h : ∀ g : ℝ × Space → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U → ∫ p, g p • f p = 0) :
    ∀ᵐ p ∂volume, p ∈ U → f p = 0 := by
  first
    | exact hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf h
    | exact IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hU hf h
    | exact ae_eq_zero_of_integral_contDiff_smul_eq_zero hU hf h

theorem q7n1_slice_zero_of_interval (g : ℂ → ℂ) (hg : Differentiable ℂ g) (a b : ℝ) (hab : a < b)
    (h : ∀ t : ℝ, a < t → t < b → g t = 0) : g = 0 := by
  have hA : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  have hmid : ((a + b) / 2 : ℝ) ∈ Ioo a b := ⟨by linarith, by linarith⟩
  set c : ℂ := (((a + b) / 2 : ℝ) : ℂ)
  have hfreq : ∃ᶠ z in 𝓝[≠] c, g z = 0 := by
    have hT : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] ((a + b) / 2)) (𝓝[≠] c) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        first
          | (simp only [mem_compl_iff, mem_singleton_iff] at hx ⊢
             exact fun h' => hx (Complex.ofReal_injective h'))
          | simpa [c] using hx
    apply hT.frequently
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] ((a + b) / 2 : ℝ), g (x : ℂ) = 0 := by
      have hm : Ioo a b ∈ 𝓝[≠] ((a + b) / 2 : ℝ) := nhdsWithin_le_nhds (Ioo_mem_nhds hmid.1 hmid.2)
      filter_upwards [hm] with x hx using h x hx.1 hx.2
    exact hev.frequently
  funext z
  exact hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ c) hfreq
    (mem_univ z)

theorem q7n1_n1_unique_of_dense (F F' : ℂ → Space → ℂ)
    (hF : ∀ s, Differentiable ℂ (fun z => F z s)) (hF' : ∀ s, Differentiable ℂ (fun z => F' z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => F ((p.1 : ℂ) * I) p.2))
    (hS' : ContDiff ℝ ∞ (fun p : ℝ × Space => F' ((p.1 : ℂ) * I) p.2))
    (D : Set Space) (hD : Dense D)
    (h : ∀ s ∈ D, ∃ a b : ℝ, a < b ∧ ∀ t : ℝ, a < t → t < b → F t s = F' t s) : F = F' := by
  have hDz : ∀ s ∈ D, ∀ z, F z s = F' z s := by
    intro s hs z
    obtain ⟨a, b, hab, hz⟩ := h s hs
    have hd : Differentiable ℂ (fun z => F z s - F' z s) := (hF s).sub (hF' s)
    have h0 := q7n1_slice_zero_of_interval (fun z => F z s - F' z s) hd a b hab
      (fun t h1 h2 => by simp only [hz t h1 h2, sub_self])
    have h1 := congrFun h0 z
    simpa [sub_eq_zero] using h1
  have himag : ∀ (t : ℝ) (s : Space), F ((t : ℂ) * I) s = F' ((t : ℂ) * I) s := by
    intro t
    have hc : Continuous (fun s : Space => F ((t : ℂ) * I) s) :=
      hS.continuous.comp (continuous_const.prodMk continuous_id)
    have hc' : Continuous (fun s : Space => F' ((t : ℂ) * I) s) :=
      hS'.continuous.comp (continuous_const.prodMk continuous_id)
    intro s
    exact congrFun (Continuous.ext_on hD hc hc' (fun s hs => hDz s hs _)) s
  funext w s
  have hA : Differentiable ℂ (fun z => F (z * I) s) := (hF s).comp (differentiable_id.mul_const I)
  have hB : Differentiable ℂ (fun z => F' (z * I) s) := (hF' s).comp (differentiable_id.mul_const I)
  have hd : Differentiable ℂ (fun z => F (z * I) s - F' (z * I) s) := hA.sub hB
  have h0 := q7n1_slice_zero_of_interval (fun z => F (z * I) s - F' (z * I) s) hd 0 1 one_pos
    (fun t _ _ => by simp only [himag t s, sub_self])
  have h1 := congrFun h0 (-(w * I))
  have hw : -(w * I) * I = w := by
    first
      | rw [neg_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]
      | (ring_nf; simp [Complex.I_sq])
  simp only [Pi.zero_apply, sub_eq_zero, hw] at h1
  exact h1

theorem q7n1_term_le (G : ℂ → Space → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) (s : Space) (hs : s ∈ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m}))
    (z : ℂ) (hz : ‖z‖ ≤ ρ / 2) (m : ℕ) :
    ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖ ≤ (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
  rw [sub_zero, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hfp : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hρm : (0 : ℝ) < ρ ^ m := pow_pos hρ m
  have hzm : ‖z‖ ^ m ≤ (ρ / 2) ^ m := pow_le_pow_left₀ (norm_nonneg z) hz m
  have hcm : ‖(iteratedDeriv m (fun z => G z s) 0)‖ ≤ N * (m ! : ℝ) / ρ ^ m := hs m
  have hNn : (0 : ℝ) ≤ N * (m ! : ℝ) / ρ ^ m := by positivity
  calc (m ! : ℝ)⁻¹ * ‖(iteratedDeriv m (fun z => G z s) 0)‖ * ‖z‖ ^ m
      ≤ (m ! : ℝ)⁻¹ * (N * (m ! : ℝ) / ρ ^ m) * (ρ / 2) ^ m := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hcm (by positivity)) hzm (by positivity)
        positivity
    _ = (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
        rw [div_pow, one_div_pow]
        field_simp

theorem q7n1_cont_on_good (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2)) (N : ℕ) :
    ContinuousOn (fun p : ℝ × Space => G (p.1 : ℂ) p.2) (Ioo (-1 : ℝ) 1 ×ˢ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) := by
  have hc := q7n1_coeff_continuous G hG hS
  have hu : Summable (fun m : ℕ => (N : ℝ) * ((1 : ℝ) / 2) ^ m) := summable_geometric_two.mul_left _
  have hb : ∀ (m : ℕ) (p : ℝ × Space), p ∈ Ioo (-1 : ℝ) 1 ×ˢ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m}) →
      ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m‖ ≤ (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
    intro m p hp
    have ha : |p.1| < 1 := abs_lt.2 ⟨hp.1.1, hp.1.2⟩
    have hz : ‖(p.1 : ℂ)‖ ≤ 2 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      first | linarith | (norm_num; linarith)
    exact q7n1_term_le G 2 two_pos N p.2 hp.2 (p.1 : ℂ) hz m
  have hT := tendstoUniformlyOn_tsum_nat
    (f := fun (m : ℕ) (p : ℝ × Space) => (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m) hu hb
  have hpc : ∀ M : ℕ, ContinuousOn
      (fun p : ℝ × Space => ∑ m ∈ Finset.range M, (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m)
      (Ioo (-1 : ℝ) 1 ×ˢ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) := fun M =>
    (continuous_finsetSum _ fun m _ => (continuous_const.mul ((hc m).comp continuous_snd)).mul
      (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).pow m)).continuousOn
  have hcont := hT.continuousOn (Filter.Eventually.of_forall hpc).frequently
  refine hcont.congr fun p _ => ?_
  exact (q7n1_slice_taylor G hG (p.1 : ℂ) p.2).symm

theorem q7n1_integrable_mul_of_tsupport (f : ℝ × Space → ℂ) (U : Set (ℝ × Space)) (hf : ContinuousOn f U)
    (g : ℝ × Space → ℂ) (hg : Continuous g) (hgc : HasCompactSupport g) (hsub : tsupport g ⊆ U) :
    Integrable (fun p => f p * g p) := by
  have h1 : IntegrableOn (fun p => f p * g p) (tsupport g) :=
    ((hf.mono hsub).mul hg.continuousOn).integrableOn_compact hgc
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  exact fun p hp => subset_tsupport g (fun h0 => hp (by simp only [h0, mul_zero]))

theorem q7n1_n1_dense_agree (F F' : ℂ → Space → ℂ)
    (hF : ∀ s, Differentiable ℂ (fun z => F z s)) (hF' : ∀ s, Differentiable ℂ (fun z => F' z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => F ((p.1 : ℂ) * I) p.2))
    (hS' : ContDiff ℝ ∞ (fun p : ℝ × Space => F' ((p.1 : ℂ) * I) p.2))
    (h : ∀ g : ℝ × Space → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ p, F (p.1 : ℂ) p.2 * g p = ∫ p, F' (p.1 : ℂ) p.2 * g p) :
    ∃ D : Set Space, Dense D ∧ ∀ s ∈ D, ∃ a b : ℝ, a < b ∧ ∀ t : ℝ, a < t → t < b → F t s = F' t s := by
  have hW1o : IsOpen (⋃ N : ℕ, interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m}))) := isOpen_iUnion fun _ => isOpen_interior
  refine ⟨(⋃ N : ℕ, interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m}))) ∩ (⋃ N : ℕ, interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m}))),
    (q7n1_good_dense F hF hS 2 two_pos).inter_of_isOpen_left (q7n1_good_dense F' hF' hS' 2 two_pos) hW1o, ?_⟩
  rintro s ⟨hs1, hs2⟩
  obtain ⟨N, hN⟩ := mem_iUnion.1 hs1
  obtain ⟨N', hN'⟩ := mem_iUnion.1 hs2
  have hUo : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) :=
    isOpen_Ioo.prod (isOpen_interior.inter isOpen_interior)
  have hcF : ContinuousOn (fun p : ℝ × Space => F (p.1 : ℂ) p.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) :=
    (q7n1_cont_on_good F hF hS N).mono (prod_mono subset_rfl (fun x hx => interior_subset hx.1))
  have hcF' : ContinuousOn (fun p : ℝ × Space => F' (p.1 : ℂ) p.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) :=
    (q7n1_cont_on_good F' hF' hS' N').mono (prod_mono subset_rfl (fun x hx => interior_subset hx.2))
  have hcf : ContinuousOn (fun p : ℝ × Space => F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) := hcF.sub hcF'
  have hae := q7n1_zero_ae_of_tests (fun p : ℝ × Space => F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2) _ hUo
    (hcf.locallyIntegrableOn hUo.measurableSet) (by
      intro g hg hgc hsub
      have hgcd : ContDiff ℝ ∞ (fun p => ((g p : ℝ) : ℂ)) := by
        first
          | exact Complex.ofRealCLM.contDiff.comp hg
          | fun_prop
      have hgcc : HasCompactSupport (fun p => ((g p : ℝ) : ℂ)) := hgc.comp_left Complex.ofReal_zero
      have hts : tsupport (fun p => ((g p : ℝ) : ℂ)) ⊆ _ :=
        (tsupport_comp_subset Complex.ofReal_zero g).trans hsub
      have i1 := q7n1_integrable_mul_of_tsupport _ _ hcF _ hgcd.continuous hgcc hts
      have i2 := q7n1_integrable_mul_of_tsupport _ _ hcF' _ hgcd.continuous hgcc hts
      have heq := h _ hgcd hgcc
      have hfun : (fun p : ℝ × Space => g p • (F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2))
          = fun p => F (p.1 : ℂ) p.2 * ((g p : ℝ) : ℂ) - F' (p.1 : ℂ) p.2 * ((g p : ℝ) : ℂ) := by
        funext p
        rw [Complex.real_smul]
        ring
      rw [hfun, integral_sub i1 i2, heq, sub_self])
  have hz : EqOn (fun p : ℝ × Space => F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2) 0
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) := by
    first
      | exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hUo.measurableSet).2 hae) hUo hcf
          continuousOn_const
  refine ⟨-1, 1, by norm_num, fun t ht1 ht2 => ?_⟩
  have h1 := hz (show ((t, s) : ℝ × Space) ∈ Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩
    interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m}))) from ⟨⟨ht1, ht2⟩, hN, hN'⟩)
  simpa [sub_eq_zero] using h1

theorem q7n1_n1_unique (F F' : ℂ → Space → ℂ)
    (hF : ∀ s, Differentiable ℂ (fun z => F z s)) (hF' : ∀ s, Differentiable ℂ (fun z => F' z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => F ((p.1 : ℂ) * I) p.2))
    (hS' : ContDiff ℝ ∞ (fun p : ℝ × Space => F' ((p.1 : ℂ) * I) p.2))
    (h : ∀ g : ℝ × Space → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ p, F (p.1 : ℂ) p.2 * g p = ∫ p, F' (p.1 : ℂ) p.2 * g p) :
    F = F' := by
  obtain ⟨D, hD, hDa⟩ := q7n1_n1_dense_agree F F' hF hF' hS hS' h
  exact q7n1_n1_unique_of_dense F F' hF hF' hS hS' D hD hDa

/-- Q7 conclusion for n = 1: two reconstructed hierarchies with the same one-point Wightman data
have the same analytic continuation, as a function of complex time and space. -/
theorem q7_n1_continuation_eq {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) (v : Fin 1 → T.Tag) (v' : Fin 1 → T'.Tag)
    (hW : ∀ tests : Fin 1 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    (fun (z : ℂ) (s : Space) => T.continuation v (fun _ => z) (fun _ => s)) =
      (fun (z : ℂ) (s : Space) => T'.continuation v' (fun _ => z) (fun _ => s)) :=
  q7n1_n1_unique (fun (z : ℂ) (s : Space) => T.continuation v (fun _ => z) (fun _ => s))
    (fun (z : ℂ) (s : Space) => T'.continuation v' (fun _ => z) (fun _ => s))
    (fun s => q7_entire_slice T hR v s) (fun s => q7_entire_slice T' hR' v' s)
    (q7_smooth_slice T hR v) (q7_smooth_slice T' hR' v')
    (fun g0 hg hc => q7_n1_smeared T T' hR hR' v v' hW g0 hg hc)

end Q7N1


/-! ### Q8 (Session 33), step D1 for n = 2: shear coordinates ζ, w with z = (ζ - w, ζ + w).
Scratch lemmas only (not part of the reduction's hypotheses). -/
section Q8D1

theorem q8_shear_im0 (ζ w : ℂ) : (ζ + (![-1, 1] : Fin 2 → ℂ) 0 * w).im = ζ.im - w.im := by
  simp [sub_eq_add_neg]

theorem q8_shear_im1 (ζ w : ℂ) : (ζ + (![-1, 1] : Fin 2 → ℂ) 1 * w).im = ζ.im + w.im := by
  simp

theorem q8_mem_orderedTube2 (ζ w : ℂ) (hw : 0 < w.im) :
    (fun i : Fin 2 => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) ∈ Hierarchy.orderedTube 2 := by
  show StrictMono fun i : Fin 2 => (ζ + (![-1, 1] : Fin 2 → ℂ) i * w).im
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  show (ζ + (![-1, 1] : Fin 2 → ℂ) 0 * w).im < (ζ + (![-1, 1] : Fin 2 → ℂ) 1 * w).im
  rw [q8_shear_im0, q8_shear_im1]
  linarith

theorem q8_shear_differentiable_zeta (w : ℂ) :
    Differentiable ℂ (fun ζ : ℂ => fun i : Fin 2 => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) :=
  differentiable_pi.2 fun i => differentiable_id.add (differentiable_const _)

theorem q8_shear_differentiable_w (ζ : ℂ) :
    Differentiable ℂ (fun w : ℂ => fun i : Fin 2 => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) :=
  differentiable_pi.2 fun i => (differentiable_const _).add
    ((differentiable_const _).mul differentiable_id)

/-- D1(a): for fixed `w` in the upper half plane and fixed spatial points, the n = 2 continuation is
ENTIRE in the centre variable `ζ`. -/
theorem q8_zeta_entire {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 2 → T.Tag) (s : Hierarchy.OPESpacePoints 2) (w : ℂ)
    (hw : 0 < w.im) :
    Differentiable ℂ (fun ζ : ℂ => T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s) := by
  have h : DifferentiableOn ℂ
      (fun ζ : ℂ => T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s) Set.univ :=
    (hR.analytic v s).comp (q8_shear_differentiable_zeta w).differentiableOn
      (fun ζ _ => q8_mem_orderedTube2 ζ w hw)
  exact differentiableOn_univ.mp h

/-- D1(b): for fixed `ζ` and spatial points, the n = 2 continuation is holomorphic in the relative
variable `w` on the upper half plane. -/
theorem q8_w_holomorphic {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 2 → T.Tag) (s : Hierarchy.OPESpacePoints 2) (ζ : ℂ) :
    DifferentiableOn ℂ (fun w : ℂ => T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s)
      {w : ℂ | 0 < w.im} :=
  (hR.analytic v s).comp (q8_shear_differentiable_w ζ).differentiableOn
    (fun w hw => q8_mem_orderedTube2 ζ w hw)

/-- D1(c): the height (-1, 1) used with `Reconstructed.boundary` is admissible. -/
theorem q8_height_strictMono : StrictMono (![-1, 1] : Fin 2 → ℝ) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  norm_num

/-- D1(d): along the height (-1, 1) the centre has zero imaginary part and the relative
variable has imaginary part `2 r` (so `r → 0+` is a pure one-variable boundary value in `w`). -/
theorem q8_complexShift_im (r : ℝ) (x : Hierarchy.OPEPoints 2) :
    (Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x 0 +
      Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x 1).im = 0 ∧
    (Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x 1 -
      Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x 0).im = 2 * r := by
  constructor
  · simp [Hierarchy.complexShift]
  · simp [Hierarchy.complexShift]; ring

end Q8D1

/-! ### Q8 (Session 33), step S5: Euclidean vanishing ⇒ vanishing on the whole n = 2 tube,
via two ONE-variable identity theorems in the shear coordinates (no several-variable identity
theorem needed). -/
section Q8S5
open Filter Topology

theorem q8_freq_vertical (f : ℂ → ℂ) (c : ℂ)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → f (c + (ρ : ℂ) * Complex.I) = 0) :
    ∃ᶠ z in 𝓝[≠] c, f z = 0 := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h3 : Tendsto (fun n : ℕ => c + (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I) atTop
      (𝓝 (c + ((0 : ℝ) : ℂ) * Complex.I)) :=
    (((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const Complex.I).const_add c
  have ht : Tendsto (fun n : ℕ => c + (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I) atTop (𝓝[≠] c) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · convert h3 using 2
      simp
    · refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
      show c + (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I ≠ c
      intro heq
      have h0 : (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I = 0 := by linear_combination heq
      have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hpos : (0 : ℝ) < 1 / n := div_pos one_pos hn'
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (Complex.ofReal_eq_zero.1 h) hpos.ne'
      · exact Complex.I_ne_zero h
  refine ht.frequently (Eventually.frequently (eventually_atTop.2 ⟨2, fun n hn => ?_⟩))
  show f (c + (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I) = 0
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact h _ (div_pos one_pos hn') ((div_lt_one hn').2 (by exact_mod_cast (by omega : 1 < n)))

/-- S5: a function holomorphic on `orderedTube 2` that vanishes at all purely imaginary
(Euclidean) ordered points vanishes on the whole tube (stated in shear coordinates
z = (ζ - w, ζ + w); Euclidean points are exactly ζ, w ∈ iℝ, Im w > 0). -/
theorem q8_tube_zero (H : (Fin 2 → ℂ) → ℂ) (hH : DifferentiableOn ℂ H (Hierarchy.orderedTube 2))
    (h0 : ∀ ζ w : ℂ, ζ.re = 0 → w.re = 0 → 0 < w.im →
      H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) = 0) :
    ∀ ζ w : ℂ, 0 < w.im → H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) = 0 := by
  -- Step A: for imaginary `w`, the entire function of `ζ` vanishes on `iℝ`, hence everywhere.
  have hA : ∀ w : ℂ, w.re = 0 → 0 < w.im → ∀ ζ : ℂ,
      H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) = 0 := by
    intro w hwre hwim
    have hd : DifferentiableOn ℂ
        (fun ζ : ℂ => H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)) Set.univ :=
      hH.comp (q8_shear_differentiable_zeta w).differentiableOn
        (fun ζ _ => q8_mem_orderedTube2 ζ w hwim)
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
        (fun ζ : ℂ => H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)) z = 0 :=
      q8_freq_vertical _ 0 (fun ρ _ _ => h0 _ w (by simp) hwre hwim)
    have hEq := (hd.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ 0) hfreq
    intro ζ
    exact hEq (Set.mem_univ ζ)
  -- Step B: for fixed `ζ`, the function of `w` on the upper half plane vanishes on `i(1, 2)`.
  intro ζ w hw
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ
      (fun w : ℂ => H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)) {w : ℂ | 0 < w.im} :=
    hH.comp (q8_shear_differentiable_w ζ).differentiableOn
      (fun w hw => q8_mem_orderedTube2 ζ w hw)
  have hfreq : ∃ᶠ z in 𝓝[≠] Complex.I,
      (fun w : ℂ => H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)) z = 0 := by
    refine q8_freq_vertical _ Complex.I (fun ρ hρ _ => hA _ ?_ ?_ ζ)
    · simp
    · simp <;> linarith
  have hconv : Convex ℝ {w : ℂ | 0 < w.im} := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.im := hx
    have hy' : 0 < y.im := hy
    show 0 < (a • x + b • y).im
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]
      linarith
    · have h1 := mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hx'
      nlinarith [mul_nonneg hb hy'.le]
  have hEq := (hd.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconv.isPreconnected (by simp) hfreq
  exact hEq hw

end Q8S5

/-! ### Q8 (Session 34), step S5′: at Euclidean ordered times the continuation is continuous in the
spatial points (via `root` + `smooth`), so an a.e.-in-space identity holds for every spatial point. -/
section Q8S5p
open Filter Topology MeasureTheory

theorem q8_euclid_continuous {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (t : Fin n → ℝ) (ht : StrictMono t) :
    Continuous (fun s : Fin n → Space =>
      T.continuation v (fun i => (t i : ℂ) * Complex.I) s) := by
  obtain ⟨ψL, hψ⟩ := q7_psiL
  let L : (Fin n → Space) → Points n :=
    fun s => WithLp.toLp 2 (fun i => ψL.symm (t i, s i))
  have hin : Continuous (fun s : Fin n → Space => fun i => ψL.symm (t i, s i)) :=
    continuous_pi (fun i => ψL.symm.continuous.comp
      (continuous_const.prodMk (continuous_apply i)))
  have hL : Continuous L := by
    first
      | exact (PiLp.continuous_toLp 2 (fun _ : Fin n => Spacetime)).comp hin
      | exact PiLp.continuous_toLp.comp hin
      | exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Spacetime)).symm.continuous.comp hin
  have hts : ∀ s i, time ((L s).ofLp i) = t i ∧ spatial ((L s).ofLp i) = s i := by
    intro s i
    have hp := hψ (ψL.symm (t i, s i))
    rw [ψL.apply_symm_apply] at hp
    exact ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
  have hsep : ∀ s, L s ∈ (WilsonFamily.separated n : Set (Points n)) := by
    intro s
    show Function.Injective (L s).ofLp
    intro i j hij
    apply ht.injective
    rw [← (hts s i).1, ← (hts s j).1]
    exact congrArg time hij
  have heq : (fun s : Fin n → Space =>
      T.continuation v (fun i => (t i : ℂ) * Complex.I) s) =
      fun s => T.correlation (some T.selected) v (L s) := by
    funext s
    have e1 : Hierarchy.imaginaryTimes (L s) = fun i => (t i : ℂ) * Complex.I := by
      funext i
      show ((time ((L s).ofLp i) : ℝ) : ℂ) * Complex.I = _
      rw [(hts s i).1]
    have e2 : Hierarchy.spatialPoints (L s) = s := by
      funext i
      show spatial ((L s).ofLp i) = _
      rw [(hts s i).2]
    rw [← hR.root v (L s) (by
      intro i j hij
      show time ((L s).ofLp i) < time ((L s).ofLp j)
      rw [(hts s i).1, (hts s j).1]
      exact ht hij), e1, e2]
  rw [heq]
  exact (hR.smooth (some T.selected) v).continuousOn.comp_continuous hL hsep

/-- S5′: if two reconstructed hierarchies' continuations agree at Euclidean ordered times for
almost every spatial configuration, they agree for every spatial configuration. -/
theorem q8_euclid_ae_to_all {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (t : Fin n → ℝ) (ht : StrictMono t)
    (h : ∀ᵐ s : Fin n → Space, T.continuation v (fun i => (t i : ℂ) * Complex.I) s =
      T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s) :
    ∀ s : Fin n → Space, T.continuation v (fun i => (t i : ℂ) * Complex.I) s =
      T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s := by
  have hE := ((q8_euclid_continuous T hR v t ht).ae_eq_iff_eq volume
    (q8_euclid_continuous T' hR' v' t ht)).1 h
  exact fun s => congrFun hE s

end Q8S5p

/-! ### Q8 (Session 34), step S2: two reconstructed hierarchies with equal Wightman data have
smeared boundary values of their continuations whose difference tends to 0 (any n, any admissible
height, any tests); with integrability of both integrands this is the integral of the difference. -/
section Q8S2
open Filter Topology MeasureTheory

theorem q8_boundary_diff {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (height : Fin n → ℝ) (hh : StrictMono height) (tests : Fin n → TestFunction)
    (hW : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
      T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    Tendsto (fun r =>
      (∫ x : Points n, T.continuation v (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) -
      ∫ x : Points n, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 0) := by
  have h := (hR.boundary v height hh tests).sub (hR'.boundary v' height hh tests)
  rw [hW, sub_self] at h
  exact h

theorem q8_boundary_diff_integrand {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (height : Fin n → ℝ) (hh : StrictMono height) (tests : Fin n → TestFunction)
    (hW : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
      T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    (hI : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Integrable (fun x : Points n => T.continuation v (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) ∧
      Integrable (fun x : Points n => T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x)) :
    Tendsto (fun r => ∫ x : Points n,
      (T.continuation v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest tests x -
        T'.continuation v' (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest tests x)) (𝓝[>] 0) (𝓝 0) := by
  refine (q8_boundary_diff T hR T' hR' v v' height hh tests hW).congr' ?_
  filter_upwards [hI] with r hr
  exact (integral_sub hr.1 hr.2).symm

end Q8S2

/-! Session 35: S4′ core. An entire function vanishing at almost every real point vanishes
everywhere; and the Fubini glue: a.e. (s, a) ⇒ a.e. s, all z. -/
section Q8S4p
open Filter Topology MeasureTheory

theorem q8_entire_zero_of_ae_real (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (h : ∀ᵐ a : ℝ, f a = 0) : ∀ z, f z = 0 := by
  have hc : Continuous (fun a : ℝ => f a) := hf.continuous.comp Complex.continuous_ofReal
  have hE := (hc.ae_eq_iff_eq volume continuous_const).1 h
  have hreal : ∀ a : ℝ, f a = 0 := fun a => congrFun hE a
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hne : ∀ k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) ≠ 0 := by
      intro k
      have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      exact one_div_ne_zero this
    have ht : Tendsto (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall fun k => hne k⟩
    refine ht.frequently (Frequently.of_forall fun k => ?_)
    have hk : (1 : ℂ) / ((k : ℂ) + 1) = (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) := by first | (push_cast; done) | (push_cast; ring) | simp
    rw [hk]
    exact hreal _
  have hEq := (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ 0) hfreq
  exact fun z => hEq (Set.mem_univ z)

theorem q8_entire_zero_ae_param {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (G : ℂ → S → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (h : ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)), G (p.2 : ℂ) p.1 = 0) :
    ∀ᵐ s ∂μ, ∀ z, G z s = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with s hs
  exact q8_entire_zero_of_ae_real (fun z => G z s) (hG s) hs

end Q8S4p


/-! ## Q9 (Session 36): R2.H2.R1 as lint-compliant theorems (the standalone file
~/oma/work/ym/bc3/R2.H2.R1.lean is rejected by the lint only because "R2.H2" is not a known target).
`hx` = H2extra (measurability in space + locally uniform temperate growth of `continuation`),
`hs` = the analytic step. Conclusion: this file's `H2`. -/
section Q9
theorem q9_R1_main
    (hx : ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
      T.Properties order →
    ∀ (n : ℕ) (v : Fin n → T.Tag),
          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            ∀ s : (Fin n → YangMills.Space), (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hs : ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
      T.Properties order →
      (∀ (n : ℕ) (v : Fin n → T.Tag),
          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            ∀ s : (Fin n → YangMills.Space), (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) →
      ∀ m : ℝ, 0 < m →
    (∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag) (f : Points n → ℂ) (h : Points k → ℂ),
        Continuous f → HasCompactSupport f →
        tsupport f ⊆ {x | StrictMono (fun i => time (x i)) ∧ ∀ i, time (x i) < 0} →
        Continuous h → HasCompactSupport h →
        tsupport h ⊆ {y | StrictMono (fun i => time (y i)) ∧ ∀ i, 0 < time (y i)} →
        ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
          ‖(∫ x : Points n, ∫ y : Points k,
              T.correlation (some T.selected) (Fin.append a b)
                (WithLp.toLp 2 (Fin.append x.ofLp
                  (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) * f x * h y) -
            (∫ x : Points n, T.correlation (some T.selected) a x * f x) *
            (∫ y : Points k, T.correlation (some T.selected) b y * h y)‖ ≤
            K * Real.exp (-m * r)) →
      ∀ ψ : T.H.carrier, (T.theory.energyMomentum.diagonal ψ).map time (Ioo 0 m) = 0) :
    H2 := by
  intro g C order T hP m hm hcl
  exact hs g C order T hP (hx g C order T hP) m hm hcl

/-- Non-vacuity at n = 0: H2extra's clause holds for every hierarchy. -/
theorem q9_growth_n0 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 0 → T.Tag) :
    (∀ z : Fin 0 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin 0 → YangMills.Space) => T.continuation v z s)) ∧
    ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 0 → ℂ, (∀ i, ‖z i‖ ≤ R) →
      (∀ i j : Fin 0, i < j → δ ≤ (z j).im - (z i).im) →
      ∀ s : (Fin 0 → YangMills.Space), (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N) := by
  refine ⟨fun z _ => ?_, ?_⟩
  · first
    | exact Subsingleton.measurable
    | exact measurable_of_countable _
  · intro R
    refine ⟨‖T.continuation v Fin.elim0 Fin.elim0‖, 0, ?_⟩
    intro δ _ _ z _ _ s _
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    have hs : s = Fin.elim0 := Subsingleton.elim _ _
    subst hz; subst hs
    first
    | simp
    | (rw [neg_zero, Real.rpow_zero, mul_one])
end Q9


/-! ## Session 41: Euclidean (`root`) uniqueness of `continuation` at n = 1.
Scratch theorem only (not a hypothesis): the selected Euclidean 1-point correlation determines
`continuation` on all of `orderedTube 1 = ℂ`, via the identity theorem on the imaginary axis. -/
section Q41

theorem q41_imag_zero (h : ℂ → ℂ) (hh : Differentiable ℂ h)
    (hz : ∀ t : ℝ, h ((t : ℂ) * Complex.I) = 0) : ∀ z, h z = 0 := by
  have hk : Differentiable ℂ (fun w : ℂ => h (w * Complex.I)) :=
    hh.comp (differentiable_id.mul_const _)
  have h0 := q8_entire_zero_of_ae_real (fun w => h (w * Complex.I)) hk (Filter.Eventually.of_forall hz)
  intro z
  have e : z = -z * Complex.I * Complex.I := by linear_combination z * Complex.I_sq
  have h1 : h (-z * Complex.I * Complex.I) = 0 := h0 (-z * Complex.I)
  rwa [← e] at h1

theorem q41_n1_euclid_unique {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) (v : Fin 1 → T.Tag) (v' : Fin 1 → T'.Tag)
    (hE : ∀ x : Points 1, T.correlation (some T.selected) v x = T'.correlation (some T'.selected) v' x) :
    (fun (z : ℂ) (s : Space) => T.continuation v (fun _ => z) (fun _ => s)) =
      (fun (z : ℂ) (s : Space) => T'.continuation v' (fun _ => z) (fun _ => s)) := by
  obtain ⟨Φ, -, hΦ⟩ := q7_points1_equiv
  funext z s
  show T.continuation v (fun _ => z) (fun _ => s) = T'.continuation v' (fun _ => z) (fun _ => s)
  have key : ∀ t : ℝ, T.continuation v (fun _ => (t : ℂ) * Complex.I) (fun _ => s) =
      T'.continuation v' (fun _ => (t : ℂ) * Complex.I) (fun _ => s) := by
    intro t
    obtain ⟨x, hx2⟩ : ∃ x : Points 1, Φ x = (t, s) := ⟨Φ.symm (t, s), Φ.apply_symm_apply _⟩
    rw [hΦ] at hx2
    have ht : time (x.ofLp 0) = t := (Prod.ext_iff.mp hx2).1
    have hs : spatial (x.ofLp 0) = s := (Prod.ext_iff.mp hx2).2
    have hI : Hierarchy.imaginaryTimes x = fun _ => (t : ℂ) * Complex.I := by
      funext i
      rw [Subsingleton.elim i 0]
      first
        | (simp only [Hierarchy.imaginaryTimes, ht])
        | (show ((time (x.ofLp 0) : ℝ) : ℂ) * Complex.I = _; rw [ht])
    have hS : Hierarchy.spatialPoints x = fun _ => s := by
      funext i
      rw [Subsingleton.elim i 0]
      first
        | (simp only [Hierarchy.spatialPoints, hs])
        | (show spatial (x.ofLp 0) = _; rw [hs])
    have r1 := hR.root v x (fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _))
    have r2 := hR'.root v' x (fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _))
    rw [hI, hS] at r1 r2
    rw [r1, r2]
    exact hE x
  have hdiff : Differentiable ℂ (fun w : ℂ => T.continuation v (fun _ => w) (fun _ => s) -
      T'.continuation v' (fun _ => w) (fun _ => s)) :=
    (q7_entire_slice T hR v s).sub (q7_entire_slice T' hR' v' s)
  have h0 := q41_imag_zero _ hdiff (fun t => sub_eq_zero.mpr (key t)) z
  exact sub_eq_zero.mp h0

/-- Any n: equal selected Euclidean correlations (at time-ordered points) give equal
continuations at every Euclidean point (purely imaginary ordered times, any spatial config). -/
theorem q41_euclid_eq {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (hE : ∀ x : Points n, StrictMono (fun i => time (x.ofLp i)) →
      T.correlation (some T.selected) v x = T'.correlation (some T'.selected) v' x)
    (t : Fin n → ℝ) (ht : StrictMono t) (s : Fin n → Space) :
    T.continuation v (fun i => (t i : ℂ) * Complex.I) s =
      T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s := by
  obtain ⟨ψL, hψ⟩ := q7_psiL
  let x : Points n := WithLp.toLp 2 (fun i => ψL.symm (t i, s i))
  have hts : ∀ i, time (x.ofLp i) = t i ∧ spatial (x.ofLp i) = s i := by
    intro i
    have hp := hψ (ψL.symm (t i, s i))
    rw [ψL.apply_symm_apply] at hp
    exact ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
  have hmono : StrictMono (fun i => time (x.ofLp i)) := by
    intro i j hij
    show time (x.ofLp i) < time (x.ofLp j)
    rw [(hts i).1, (hts j).1]
    exact ht hij
  have e1 : Hierarchy.imaginaryTimes x = fun i => (t i : ℂ) * Complex.I := by
    funext i
    show ((time (x.ofLp i) : ℝ) : ℂ) * Complex.I = _
    rw [(hts i).1]
  have e2 : Hierarchy.spatialPoints x = s := by
    funext i
    show spatial (x.ofLp i) = _
    rw [(hts i).2]
  rw [← e1, ← e2, hR.root v x (by
      intro i j hij
      show time (x.ofLp i) < time (x.ofLp j)
      exact hmono hij),
    hR'.root v' x (by
      intro i j hij
      show time (x.ofLp i) < time (x.ofLp j)
      exact hmono hij)]
  exact hE x hmono

/-- n = 2: equal selected Euclidean 2-point correlations force equal continuations on the whole
ordered tube (identity theorem in shear coordinates, via `q8_tube_zero`). -/
theorem q41_n2_euclid_unique {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hE : ∀ x : Points 2, StrictMono (fun i => time (x.ofLp i)) →
      T.correlation (some T.selected) v x = T'.correlation (some T'.selected) v' x)
    (s : Fin 2 → Space) :
    ∀ z ∈ Hierarchy.orderedTube 2, T.continuation v z s = T'.continuation v' z s := by
  have hH : DifferentiableOn ℂ (fun z => T.continuation v z s - T'.continuation v' z s)
      (Hierarchy.orderedTube 2) := (hR.analytic v s).sub (hR'.analytic v' s)
  have h0 := q8_tube_zero _ hH (by
    intro ζ w hζ hw hwim
    have hpt : (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) =
        fun i => (((![ζ.im - w.im, ζ.im + w.im] : Fin 2 → ℝ) i : ℝ) : ℂ) * Complex.I := by
      funext i
      fin_cases i <;> apply Complex.ext <;> simp [hζ, hw] <;> ring
    have hm : StrictMono (![ζ.im - w.im, ζ.im + w.im] : Fin 2 → ℝ) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      first
        | (simp; linarith)
        | (show ζ.im - w.im < ζ.im + w.im; linarith)
    show T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s -
      T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s = 0
    rw [hpt, sub_eq_zero]
    exact q41_euclid_eq T T' hR hR' v v' hE _ hm s)
  intro z hz
  have h01 : (z 0).im < (z 1).im := hz (show (0 : Fin 2) < 1 by decide)
  have hz' : z = fun i => (z 0 + z 1) / 2 + (![-1, 1] : Fin 2 → ℂ) i * ((z 1 - z 0) / 2) := by
    funext i
    fin_cases i
    · first
        | (simp; ring)
        | ring
        | (show z 0 = (z 0 + z 1) / 2 + (-1) * ((z 1 - z 0) / 2); ring)
    · first
        | (simp; ring)
        | ring
        | (show z 1 = (z 0 + z 1) / 2 + 1 * ((z 1 - z 0) / 2); ring)
  have hw : 0 < ((z 1 - z 0) / 2).im := by
    first
      | (simp; linarith)
      | (rw [Complex.div_ofNat_im, Complex.sub_im]; linarith)
      | (norm_num; linarith)
  have h1 := h0 ((z 0 + z 1) / 2) ((z 1 - z 0) / 2) hw
  rw [← hz'] at h1
  exact sub_eq_zero.mp h1

end Q41

/-! ### Session 42: Euclidean uniqueness of `continuation` for EVERY n.
Induction over coordinates: free coordinate k while the later ones stay purely imaginary; in the
freed variable use the 1-D identity theorem on the connected component (inside the open slice of
the tube) of the horizontal line through the point. No several-variable identity theorem needed. -/
section Q42
open Filter Topology

theorem q42_tube_open (n : ℕ) : IsOpen (Hierarchy.orderedTube n) := by
  have he : Hierarchy.orderedTube n =
      ⋂ i : Fin n, ⋂ j : Fin n, {z : Fin n → ℂ | i < j → (z i).im < (z j).im} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
  rw [he]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · simp only [hij, true_implies, forall_const]
    exact isOpen_lt (Complex.continuous_im.comp (continuous_apply i))
      (Complex.continuous_im.comp (continuous_apply j))
  · first
      | (simp only [hij, false_implies, Set.setOf_true]; exact isOpen_univ)
      | (simp [hij])

theorem q42_update_differentiable {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    Differentiable ℂ (fun w : ℂ => Function.update z k w) := by
  refine differentiable_pi.2 fun i => ?_
  by_cases h : i = k
  · subst h
    first
      | (simp only [Function.update_self]; exact differentiable_id)
      | (simp only [Function.update_same]; exact differentiable_id)
      | (simp; exact differentiable_id')
      | fun_prop
  · simp only [Function.update_of_ne h]
    exact differentiable_const (z i)

theorem q42_update_im {n : ℕ} (z : Fin n → ℂ) (k : Fin n) (w : ℂ) (hw : w.im = (z k).im) (i : Fin n) :
    (Function.update z k w i).im = (z i).im := by
  by_cases h : i = k
  · subst h
    first
      | (simp only [Function.update_self]; exact hw)
      | (simp only [Function.update_same]; exact hw)
      | simpa using hw
  · simp only [Function.update_of_ne h]

/-- A function holomorphic on `orderedTube n` vanishing at all Euclidean (purely imaginary,
time-ordered) points vanishes on the whole tube. -/
theorem q42_tube_zero {n : ℕ} (H : (Fin n → ℂ) → ℂ)
    (hH : DifferentiableOn ℂ H (Hierarchy.orderedTube n))
    (h0 : ∀ t : Fin n → ℝ, StrictMono t → H (fun i => (t i : ℂ) * Complex.I) = 0) :
    ∀ z ∈ Hierarchy.orderedTube n, H z = 0 := by
  have key : ∀ k : ℕ, ∀ z ∈ Hierarchy.orderedTube n,
      (∀ i : Fin n, k ≤ i.val → (z i).re = 0) → H z = 0 := by
    intro k
    induction k with
    | zero =>
      intro z hz hre
      have hzE : z = fun i => (((z i).im : ℝ) : ℂ) * Complex.I := by
        funext i
        apply Complex.ext <;> simp [hre i (Nat.zero_le _)]
      rw [hzE]
      exact h0 (fun i => (z i).im) hz
    | succ k ih =>
      intro z hz hre
      by_cases hk : k < n
      · let kk : Fin n := ⟨k, hk⟩
        let S : Set ℂ := (fun w : ℂ => Function.update z kk w) ⁻¹' Hierarchy.orderedTube n
        have hSopen : IsOpen S :=
          (q42_tube_open n).preimage (q42_update_differentiable z kk).continuous
        have hline : ∀ w : ℂ, w.im = (z kk).im → w ∈ S := by
          intro w hw
          show StrictMono (fun i => (Function.update z kk w i).im)
          intro i j hij
          show (Function.update z kk w i).im < (Function.update z kk w j).im
          rw [q42_update_im z kk w hw i, q42_update_im z kk w hw j]
          exact hz hij
        let c : ℂ := (((z kk).im : ℝ) : ℂ) * Complex.I
        have hcim : c.im = (z kk).im := by simp [c]
        have hcre : c.re = 0 := by simp [c]
        let L : Set ℂ := (fun t : ℝ => (t : ℂ) + c) '' Set.univ
        have hLpre : IsPreconnected L :=
          isPreconnected_univ.image _ (Complex.continuous_ofReal.add continuous_const).continuousOn
        have hLS : L ⊆ S := by
          rintro _ ⟨t, -, rfl⟩
          exact hline _ (by simp [hcim])
        have hcL : c ∈ L := ⟨0, Set.mem_univ _, by simp⟩
        have hzL : z kk ∈ L := ⟨(z kk).re, Set.mem_univ _, by
          apply Complex.ext <;> simp [c]⟩
        let U : Set ℂ := connectedComponentIn S c
        have hUopen : IsOpen U := hSopen.connectedComponentIn
        have hUpre : IsPreconnected U := isPreconnected_connectedComponentIn
        have hcU : c ∈ U := mem_connectedComponentIn (hLS hcL)
        have hzU : z kk ∈ U := hLpre.subset_connectedComponentIn hcL hLS hzL
        have hUS : U ⊆ S := connectedComponentIn_subset S c
        have hdS : DifferentiableOn ℂ (fun w : ℂ => H (Function.update z kk w)) S :=
          hH.comp (q42_update_differentiable z kk).differentiableOn (fun w hw => hw)
        have hd : DifferentiableOn ℂ (fun w : ℂ => H (Function.update z kk w)) U := hdS.mono hUS
        have hfreqRe : ∃ᶠ w in 𝓝[≠] c, ((w.re : ℝ) : ℂ) = 0 :=
          q8_freq_vertical (fun w => ((w.re : ℝ) : ℂ)) c (fun ρ _ _ => by simp [hcre])
        have hevS : ∀ᶠ w in 𝓝[≠] c, w ∈ S :=
          eventually_nhdsWithin_of_eventually_nhds (hSopen.mem_nhds (hLS hcL))
        have hfreq : ∃ᶠ w in 𝓝[≠] c, (fun w : ℂ => H (Function.update z kk w)) w = 0 := by
          refine (hfreqRe.and_eventually hevS).mono ?_
          rintro w ⟨hw0, hwS⟩
          have hwre : w.re = 0 := by exact_mod_cast hw0
          refine ih _ hwS ?_
          intro i hi
          by_cases h : i = kk
          · rw [h]
            first
              | (simp only [Function.update_self]; exact hwre)
              | (simp only [Function.update_same]; exact hwre)
              | simpa using hwre
          · rw [Function.update_of_ne h]
            refine hre i ?_
            have hne : i.val ≠ k := fun he => h (Fin.ext he)
            omega
        have hEq := (hd.analyticOnNhd hUopen).eqOn_zero_of_preconnected_of_frequently_eq_zero
          hUpre hcU hfreq
        have h1 := hEq hzU
        first
          | (simp only [Function.update_eq_self, Pi.zero_apply] at h1; exact h1)
          | simpa using h1
      · refine ih z hz fun i hi => hre i ?_
        exact absurd (lt_of_le_of_lt hi i.isLt) hk
  intro z hz
  exact key n z hz fun i hi => absurd i.isLt (not_lt.2 hi)

/-- Every n: equal selected Euclidean n-point correlations (at time-ordered points) force equal
continuations on the whole ordered tube, for every spatial configuration. -/
theorem q42_euclid_unique {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (hE : ∀ x : Points n, StrictMono (fun i => time (x.ofLp i)) →
      T.correlation (some T.selected) v x = T'.correlation (some T'.selected) v' x)
    (s : Fin n → Space) :
    ∀ z ∈ Hierarchy.orderedTube n, T.continuation v z s = T'.continuation v' z s := by
  have hH : DifferentiableOn ℂ (fun z => T.continuation v z s - T'.continuation v' z s)
      (Hierarchy.orderedTube n) := (hR.analytic v s).sub (hR'.analytic v' s)
  intro z hz
  have h := q42_tube_zero _ hH (fun t ht => by
    show T.continuation v (fun i => (t i : ℂ) * Complex.I) s -
      T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s = 0
    rw [sub_eq_zero]
    exact q41_euclid_eq T T' hR hR' v v' hE t ht s) z hz
  exact sub_eq_zero.mp h

end Q42


/-! ## Q9b (Session 44): revised candidate R2.H2.R1-v2 as lint-compliant theorems.
(A) = WEAKER growth hypothesis than Q9's: measurability in space on the tube (as Q9 after the Q10 fix) plus a
locally uniform LOCAL-L1-in-space bound, polynomial in the inverse imaginary separation δ (Q9 asked a pointwise bound).
`q9b_pointwise_imp_L1` proves Q9's clause ⇒ (A), so (A) is implied by Q9's H2extra.
(B) = the analytic step "(A) ⇒ this file's H2". Conclusion of `q9b_R1v2_main`: this file's `H2`. -/
section Q9b
open MeasureTheory

theorem q9b_R1v2_main
    (hA : ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
      T.Properties order →
    ∀ (n : ℕ) (v : Fin n → T.Tag),
          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            IntegrableOn (fun s : (Fin n → YangMills.Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
            ∫ s in {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hB : ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
      T.Properties order →
      (∀ (n : ℕ) (v : Fin n → T.Tag),
          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            IntegrableOn (fun s : (Fin n → YangMills.Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
            ∫ s in {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) →
      ∀ m : ℝ, 0 < m →
    (∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag) (f : Points n → ℂ) (h : Points k → ℂ),
        Continuous f → HasCompactSupport f →
        tsupport f ⊆ {x | StrictMono (fun i => time (x i)) ∧ ∀ i, time (x i) < 0} →
        Continuous h → HasCompactSupport h →
        tsupport h ⊆ {y | StrictMono (fun i => time (y i)) ∧ ∀ i, 0 < time (y i)} →
        ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
          ‖(∫ x : Points n, ∫ y : Points k,
              T.correlation (some T.selected) (Fin.append a b)
                (WithLp.toLp 2 (Fin.append x.ofLp
                  (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) * f x * h y) -
            (∫ x : Points n, T.correlation (some T.selected) a x * f x) *
            (∫ y : Points k, T.correlation (some T.selected) b y * h y)‖ ≤
            K * Real.exp (-m * r)) →
      ∀ ψ : T.H.carrier, (T.theory.energyMomentum.diagonal ψ).map time (Ioo 0 m) = 0) :
    H2 := by
  intro g C order T hP m hm hcl
  exact hB g C order T hP (hA g C order T hP) m hm hcl

/-- (A) is WEAKER than Q9's pointwise clause (same T, n, v). -/
theorem q9b_pointwise_imp_L1 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (n : ℕ) (v : Fin n → T.Tag) :
    (          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            ∀ s : (Fin n → YangMills.Space), (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) →
    (          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            IntegrableOn (fun s : (Fin n → YangMills.Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
            ∫ s in {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) := by
  rintro ⟨hmeas, hb⟩
  refine ⟨hmeas, fun R => ?_⟩
  obtain ⟨K, N, hK⟩ := hb R
  have hBm : MeasurableSet {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R} := by
    have hc : IsClosed {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    exact hc.measurableSet
  have hBf : volume {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R} < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (s := {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R})
      (t := Metric.closedBall (0 : Fin n → YangMills.Space) |R|) ?_) measure_closedBall_lt_top
    intro s hs
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun i => (hs i).trans (le_abs_self R)
  refine ⟨max K 0 * volume.real {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, N, ?_⟩
  intro δ hδ hδ1 z hz hsep
  have hmono : StrictMono (fun i => (z i).im) := fun i j hij => by
    have := hsep i j hij
    show (z i).im < (z j).im
    linarith
  have hbd : ∀ s ∈ {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R},
      ‖T.continuation v z s‖ ≤ max K 0 * δ ^ (-N) := fun s hs =>
    (hK δ hδ hδ1 z hz hsep s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _))
  have hint : IntegrableOn (fun s : (Fin n → YangMills.Space) => T.continuation v z s)
      {s | ∀ i, ‖s i‖ ≤ R} :=
    Measure.integrableOn_of_bounded hBf.ne (hmeas z hmono).aestronglyMeasurable
      (ae_restrict_of_forall_mem hBm hbd)
  refine ⟨hint, ?_⟩
  have hconst : IntegrableOn (fun _ : (Fin n → YangMills.Space) => max K 0 * δ ^ (-N))
      {s | ∀ i, ‖s i‖ ≤ R} := integrableOn_const hBf.ne
  refine (setIntegral_mono_on hint.norm hconst hBm hbd).trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul]
  ring

/-- Non-vacuity at n = 0: (A) holds for every hierarchy (from Q9's `q9_growth_n0`). -/
theorem q9b_A_n0 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 0 → T.Tag) :
    (          (∀ z : Fin 0 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin 0 → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 0 → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin 0, i < j → δ ≤ (z j).im - (z i).im) →
            IntegrableOn (fun s : (Fin 0 → YangMills.Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
            ∫ s in {s : Fin 0 → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) :=
  q9b_pointwise_imp_L1 T 0 v (q9_growth_n0 T v)
end Q9b


/-! ## B2 (Session 47, 6 Dec 2026): bounded spectral projections.
Axioms of `EnergyMomentumMeasure` used: `intersection` (with left = right, gives idempotence),
`selfAdjoint`, and for the diagonal form `diagonalIdentity`. All three are stated only for
MEASURABLE sets, so the norm bound is proved for measurable sets; `b2_nonmeasurable_free` shows
that the axioms put NO constraint on `projection s` for non-measurable `s`. -/
section B2

theorem b2_projection_idem {H : HilbertSpace} (E : EnergyMomentumMeasure H) {s : Set Spacetime}
    (hs : MeasurableSet s) : (E.projection s).comp (E.projection s) = E.projection s := by
  rw [E.intersection hs hs, Set.inter_self]

theorem b2_norm_projection_apply_sq {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {s : Set Spacetime} (hs : MeasurableSet s) (x : H.carrier) :
    ‖E.projection s x‖ ^ 2 = RCLike.re (inner ℂ x (E.projection s x)) := by
  have h1 : inner ℂ (E.projection s x) (E.projection s x) = inner ℂ x (E.projection s x) := by
    calc inner ℂ (E.projection s x) (E.projection s x)
        = inner ℂ ((E.projection s).adjoint x) (E.projection s x) := by rw [E.selfAdjoint hs]
      _ = inner ℂ x (E.projection s (E.projection s x)) :=
          ContinuousLinearMap.adjoint_inner_left (E.projection s) (E.projection s x) x
      _ = inner ℂ x (E.projection s x) := by
          rw [← ContinuousLinearMap.comp_apply, b2_projection_idem E hs]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), h1]

/-- B2: every spectral projection of a measurable set is a contraction. -/
theorem b2_norm_projection_le_one {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {s : Set Spacetime} (hs : MeasurableSet s) : ‖E.projection s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  have h := b2_norm_projection_apply_sq E hs x
  have h2 := re_inner_le_norm (𝕜 := ℂ) x (E.projection s x)
  have h3 := norm_nonneg (E.projection s x)
  have h4 := norm_nonneg x
  rw [one_mul]
  nlinarith

/-- B2, diagonal form: ‖P(s) x‖² = μ_x(s). -/
theorem b2_norm_sq_eq_diagonal {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {s : Set Spacetime} (hs : MeasurableSet s) (x : H.carrier) :
    ‖E.projection s x‖ ^ 2 = (E.diagonal x).real s := by
  rw [b2_norm_projection_apply_sq E hs x, ← E.diagonalIdentity hs x]
  exact Complex.ofReal_re _

open Classical in
/-- B2 finding: the axioms do not constrain `projection` on non-measurable sets. Any
`EnergyMomentumMeasure` can be changed to an arbitrary operator `c` there (e.g. `2 • id`),
keeping all axioms and the same `diagonal`. So `‖projection s‖ ≤ 1` for ALL `s` is not derivable. -/
theorem b2_nonmeasurable_free {H : HilbertSpace} (E : EnergyMomentumMeasure H) (c : H.Operator) :
    ∃ E' : EnergyMomentumMeasure H,
      (∀ s, MeasurableSet s → E'.projection s = E.projection s) ∧
      (∀ s, ¬ MeasurableSet s → E'.projection s = c) ∧ E'.diagonal = E.diagonal := by
  refine ⟨{ projection := fun s => if MeasurableSet s then E.projection s else c
            empty := by simpa only [MeasurableSet.empty, ↓reduceIte] using E.empty
            univ := by simpa only [MeasurableSet.univ, ↓reduceIte] using E.univ
            intersection := fun hl hr => by
              simpa only [hl, hr, hl.inter hr, ↓reduceIte] using E.intersection hl hr
            selfAdjoint := fun hr => by simpa only [hr, ↓reduceIte] using E.selfAdjoint hr
            countablyAdditive := fun regions hm hd x => by
              simpa only [hm, MeasurableSet.iUnion hm, ↓reduceIte] using
                E.countablyAdditive regions hm hd x
            diagonal := E.diagonal
            finite := E.finite
            diagonalIdentity := fun hr x => by
              simpa only [hr, ↓reduceIte] using E.diagonalIdentity hr x }, ?_, ?_, rfl⟩
  · intro s hs
    exact if_pos hs
  · intro s hs
    exact if_neg hs

end B2

section FiniteCutoff
open Filter Topology

/-- The running clause forces the bare coupling past every bound: eventually in the cutoff,
uniformly in the volume, `β0 < beta N p`. So a strong-coupling regime `beta < β0` can hold at
only finitely many cutoffs of a regular Wilson family. -/
theorem cutoff_beta_eventually_gt {g : GaugeGroup} (C : WilsonFamily g) (h : WilsonRegularity C)
    (β0 : ℝ) : ∀ᶠ N in atTop, ∀ p, β0 < C.beta N p := by
  obtain ⟨s, hs, hr⟩ := h.running
  have hrun := hr (s / 2) (by linarith)
  have h1 : Tendsto (fun N => ((C.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have hL : Tendsto (fun N => Real.log ((C.mesh N)⁻¹)) atTop atTop :=
    Filter.Tendsto.congr (fun N => by simp [WilsonFamily.mesh]) (Real.tendsto_log_atTop.comp h1)
  filter_upwards [hrun, hL.eventually_gt_atTop (max 0 (2 * β0 / s))] with N hN hLN p
  have hpos : 0 < Real.log ((C.mesh N)⁻¹) := lt_of_le_of_lt (le_max_left _ _) hLN
  have h4 : 2 * β0 / s < Real.log ((C.mesh N)⁻¹) := lt_of_le_of_lt (le_max_right _ _) hLN
  rw [div_lt_iff₀ hs] at h4
  have h2 := hN p
  rw [abs_lt] at h2
  have h3 : s / 2 < C.beta N p / Real.log ((C.mesh N)⁻¹) := by linarith [h2.1]
  rw [lt_div_iff₀ hpos] at h3
  linarith

/-- Changing the bare couplings at finitely many cutoffs does not change `Converges`:
the lattice enters the continuum statement only through limits in the cutoff. -/
theorem cutoff_converges_iff {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p) (order : ℕ → ℕ)
    (u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) :
    C.Converges order u ↔ ({ C with beta := β' } : WilsonFamily g).Converges order u := by
  have hsm : ∀ N, N0 ≤ N → ∀ p n (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n),
      ({ C with beta := β' } : WilsonFamily g).smear N p v t = C.smear N p v t := by
    intro N hN p n v t
    simp only [WilsonFamily.smear, WilsonFamily.finiteMoment, hβ N p hN]
    rfl
  constructor
  · intro h n v t
    obtain ⟨hs, row, hrow, hlim⟩ := h n v t
    refine ⟨hs, row, fun p hp => ?_, hlim⟩
    exact (hrow p hp).congr' (eventually_atTop.2 ⟨N0, fun N hN => (hsm N hN p n v t).symm⟩)
  · intro h n v t
    obtain ⟨hs, row, hrow, hlim⟩ := h n v t
    refine ⟨hs, row, fun p hp => ?_, hlim⟩
    exact (hrow p hp).congr' (eventually_atTop.2 ⟨N0, fun N hN => hsm N hN p n v t⟩)

end FiniteCutoff

section FiniteCutoffTarget
open Filter Topology

/-- Changing the bare couplings at finitely many cutoffs does not change `WilsonRegularity`:
`running` is an eventual statement in the cutoff, and the other clauses do not mention `beta`. -/
theorem cutoff_regularity_iff {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p) :
    WilsonRegularity C ↔ WilsonRegularity ({ C with beta := β' } : WilsonFamily g) := by
  have hrun : ∀ s ε : ℝ,
      (∀ᶠ N : ℕ in atTop, ∀ p, |C.beta N p / Real.log (C.mesh N)⁻¹ - s| < ε) ↔
      (∀ᶠ N : ℕ in atTop, ∀ p, |β' N p / Real.log (C.mesh N)⁻¹ - s| < ε) := by
    intro s ε
    apply eventually_congr
    filter_upwards [eventually_ge_atTop N0] with N hN
    exact forall_congr' fun p => by rw [hβ N p hN]
  constructor
  · intro h
    obtain ⟨s, hs, hr⟩ := h.running
    exact ⟨⟨s, hs, fun ε hε => (hrun s ε).1 (hr ε hε)⟩, h.continuous, h.invariant, h.localSupport⟩
  · intro h
    obtain ⟨s, hs, hr⟩ := h.running
    exact ⟨⟨s, hs, fun ε hε => (hrun s ε).2 (hr ε hε)⟩, h.continuous, h.invariant, h.localSupport⟩

/-- One direction of finite-cutoff invariance of the target body: a regular family with an
ordered hierarchy having `Properties`, curvature content, a stress tensor and a positive mass gap
stays such after the bare couplings are changed at finitely many cutoffs. -/
theorem cutoff_target_of {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p) :
    (WilsonRegularity C ∧ ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory) →
    (WilsonRegularity ({ C with beta := β' } : WilsonFamily g) ∧ ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy ({ C with beta := β' } : WilsonFamily g), T.Properties order ∧
        HasCurvatureFieldContent T ∧ HasTranslationStressTensor T ∧
        PositiveFiniteMassGap T.theory) := by
  rintro ⟨hreg, order, hord, T, hP, hcurv, hstress, hgap⟩
  refine ⟨(cutoff_regularity_iff C β' N0 hβ).1 hreg, order, hord, { T with }, ?_, hcurv, hstress, hgap⟩
  refine ⟨(cutoff_converges_iff C β' N0 hβ order _).1 hP.wilson, ?_, ?_, ?_⟩
  · exact { hP.reconstruction with }
  · exact { hP.ope with }
  · exact { hP.nonfree with }

/-- Finite-cutoff invariance of the target body: for a fixed family `C`, the conclusion of the
mass-gap target holds for `C` iff it holds for `C` with the bare couplings changed at finitely many
cutoffs. So no statement about finitely many lattice cutoffs can decide the target. -/
theorem cutoff_target_iff {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p) :
    (WilsonRegularity C ∧ ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory) ↔
    (WilsonRegularity ({ C with beta := β' } : WilsonFamily g) ∧ ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy ({ C with beta := β' } : WilsonFamily g), T.Properties order ∧
        HasCurvatureFieldContent T ∧ HasTranslationStressTensor T ∧
        PositiveFiniteMassGap T.theory) :=
  ⟨cutoff_target_of C β' N0 hβ,
    cutoff_target_of ({ C with beta := β' } : WilsonFamily g) C.beta N0
      (fun N p h => (hβ N p h).symm)⟩

end FiniteCutoffTarget

section FiniteCutoffInsertion
open Filter Topology

/-- Changing the bare couplings AND the lattice insertions at finitely many cutoffs does not change
`Converges`. -/
theorem cutoff2_converges_iff {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ)
    (ins' : (N p : ℕ) → C.Token → Site (C.period p * C.denominator N) →
      Configuration g (C.period p * C.denominator N) → ℂ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p)
    (hins : ∀ N p, N0 ≤ N → ∀ v x U, ins' N p v x U = C.insertion N p v x U)
    (order : ℕ → ℕ) (u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) :
    C.Converges order u ↔
      ({ C with beta := β', insertion := ins' } : WilsonFamily g).Converges order u := by
  have hsm : ∀ N, N0 ≤ N → ∀ p n (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n),
      ({ C with beta := β', insertion := ins' } : WilsonFamily g).smear N p v t =
        C.smear N p v t := by
    intro N hN p n v t
    simp only [WilsonFamily.smear, WilsonFamily.finiteMoment, hβ N p hN, hins N p hN]
    try rfl
  constructor
  · intro h n v t
    obtain ⟨hs, row, hrow, hlim⟩ := h n v t
    refine ⟨hs, row, fun p hp => ?_, hlim⟩
    exact (hrow p hp).congr' (eventually_atTop.2 ⟨N0, fun N hN => (hsm N hN p n v t).symm⟩)
  · intro h n v t
    obtain ⟨hs, row, hrow, hlim⟩ := h n v t
    refine ⟨hs, row, fun p hp => ?_, hlim⟩
    exact (hrow p hp).congr' (eventually_atTop.2 ⟨N0, fun N hN => hsm N hN p n v t⟩)

/-- Regularity survives a change of couplings and insertions at finitely many cutoffs, provided
the new insertions at the changed cutoffs `N < N0` are continuous, gauge invariant and local
(with their own stencil; the new stencil is the union of the two). -/
theorem cutoff2_regularity {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ)
    (ins' : (N p : ℕ) → C.Token → Site (C.period p * C.denominator N) →
      Configuration g (C.period p * C.denominator N) → ℂ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p)
    (hins : ∀ N p, N0 ≤ N → ∀ v x U, ins' N p v x U = C.insertion N p v x U)
    (hcont : ∀ N p v x, N < N0 → Continuous (ins' N p v x))
    (hinv : ∀ N p v x (t : Site (C.period p * C.denominator N) → g.image) U, N < N0 →
      ins' N p v x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) = ins' N p v x U)
    (hloc : ∀ v : C.Token, ∃ stencil : Finset (Axis → ℤ), ∀ N p
      (x : Site (C.period p * C.denominator N)), N < N0 →
      ∀ U V, (∀ e, e.1 ∈ stencil.image (fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) →
        e.1 + Pi.single e.2 1 ∈ stencil.image (fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) →
          U e = V e) → ins' N p v x U = ins' N p v x V)
    (h : WilsonRegularity C) :
    WilsonRegularity ({ C with beta := β', insertion := ins' } : WilsonFamily g) := by
  obtain ⟨s, hs, hr⟩ := h.running
  refine ⟨⟨s, hs, fun ε hε => ?_⟩, fun N p v x => ?_, fun N p v x t U => ?_, fun v => ?_⟩
  · filter_upwards [hr ε hε, eventually_ge_atTop N0] with N h1 hN p
    have h2 := h1 p
    rw [← hβ N p hN] at h2
    exact h2
  · by_cases hN : N0 ≤ N
    · have he : ins' N p v x = C.insertion N p v x := funext fun U => hins N p hN v x U
      show Continuous (ins' N p v x)
      rw [he]
      exact h.continuous N p v x
    · exact hcont N p v x (not_le.1 hN)
  · show ins' N p v x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) = ins' N p v x U
    by_cases hN : N0 ≤ N
    · rw [hins N p hN v x, hins N p hN v x]
      exact h.invariant N p v x t U
    · exact hinv N p v x t U (not_le.1 hN)
  · obtain ⟨S, hS⟩ := h.localSupport v
    obtain ⟨S', hS'⟩ := hloc v
    refine ⟨S ∪ S', fun N p x U V hUV => ?_⟩
    show ins' N p v x U = ins' N p v x V
    by_cases hN : N0 ≤ N
    · rw [hins N p hN v x, hins N p hN v x]
      exact hS N p x U V (fun e h1 h2 =>
        hUV e (Finset.image_subset_image Finset.subset_union_left h1)
          (Finset.image_subset_image Finset.subset_union_left h2))
    · exact hS' N p x (not_le.1 hN) U V (fun e h1 h2 =>
        hUV e (Finset.image_subset_image Finset.subset_union_right h1)
          (Finset.image_subset_image Finset.subset_union_right h2))

/-- Finite-cutoff invariance of the target body under changes of couplings and insertions: the
conclusion of the mass-gap target for `C` passes to the family whose couplings and insertions are
changed at the cutoffs `N < N0`, as long as the new insertions there are continuous, gauge invariant
and local. (The converse is the same theorem with the roles of the two families swapped.) -/
theorem cutoff2_target_of {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ)
    (ins' : (N p : ℕ) → C.Token → Site (C.period p * C.denominator N) →
      Configuration g (C.period p * C.denominator N) → ℂ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p)
    (hins : ∀ N p, N0 ≤ N → ∀ v x U, ins' N p v x U = C.insertion N p v x U)
    (hcont : ∀ N p v x, N < N0 → Continuous (ins' N p v x))
    (hinv : ∀ N p v x (t : Site (C.period p * C.denominator N) → g.image) U, N < N0 →
      ins' N p v x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) = ins' N p v x U)
    (hloc : ∀ v : C.Token, ∃ stencil : Finset (Axis → ℤ), ∀ N p
      (x : Site (C.period p * C.denominator N)), N < N0 →
      ∀ U V, (∀ e, e.1 ∈ stencil.image (fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) →
        e.1 + Pi.single e.2 1 ∈ stencil.image (fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) →
          U e = V e) → ins' N p v x U = ins' N p v x V) :
    (WilsonRegularity C ∧ ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory) →
    (WilsonRegularity ({ C with beta := β', insertion := ins' } : WilsonFamily g) ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy ({ C with beta := β', insertion := ins' } : WilsonFamily g),
        T.Properties order ∧ HasCurvatureFieldContent T ∧ HasTranslationStressTensor T ∧
        PositiveFiniteMassGap T.theory) := by
  rintro ⟨hreg, order, hord, T, hP, hcurv, hstress, hgap⟩
  refine ⟨cutoff2_regularity C β' ins' N0 hβ hins hcont hinv hloc hreg, order, hord, { T with }, ?_,
    hcurv, hstress, hgap⟩
  refine ⟨(cutoff2_converges_iff C β' ins' N0 hβ hins order _).1 hP.wilson, ?_, ?_, ?_⟩
  · exact { hP.reconstruction with }
  · exact { hP.ope with }
  · exact { hP.nonfree with }

end FiniteCutoffInsertion


/-! ## Camp 3 C4sh: statement-side `hm`/`hΦ` for the n = 2 local-bound transfer (C4zb, C4zm, C4sh). -/

open MeasureTheory

namespace C4zb

variable {S : Type*} [MeasurableSpace S]

/-- **Transfer of a local L¹ bound from `Fin 2 → S` to `S × S`.** -/
theorem bound_prod (μ : Measure S) [SigmaFinite μ] (Ψ : (Fin 2 → S) → ℂ) (P : Set (Fin 2 → S)) {C : ℝ}
    (h : IntegrableOn Ψ P (Measure.pi fun _ => μ) ∧ ∫ s in P, ‖Ψ s‖ ∂(Measure.pi fun _ => μ) ≤ C) :
    IntegrableOn (fun p : S × S => Ψ (MeasurableEquiv.finTwoArrow.symm p))
        (MeasurableEquiv.finTwoArrow.symm ⁻¹' P) (μ.prod μ) ∧
      ∫ p in MeasurableEquiv.finTwoArrow.symm ⁻¹' P, ‖Ψ (MeasurableEquiv.finTwoArrow.symm p)‖ ∂(μ.prod μ) ≤ C := by
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → S) ≃ᵐ S × S).symm
      (μ.prod μ) (Measure.pi fun _ => μ) :=
    (measurePreserving_finTwoArrow μ).symm _
  have he := MeasurableEquiv.measurableEmbedding (MeasurableEquiv.finTwoArrow : (Fin 2 → S) ≃ᵐ S × S).symm
  refine ⟨(hmp.integrableOn_comp_preimage he).2 h.1, ?_⟩
  calc ∫ p in MeasurableEquiv.finTwoArrow.symm ⁻¹' P, ‖Ψ (MeasurableEquiv.finTwoArrow.symm p)‖ ∂(μ.prod μ)
      = ∫ s in P, ‖Ψ s‖ ∂(Measure.pi fun _ => μ) := hmp.setIntegral_preimage_emb he (fun s => ‖Ψ s‖) P
    _ ≤ C := h.2

/-- The preimage of the box `{s | ∀ i, ‖s i‖ ≤ R}` under `finTwoArrow.symm`. -/
lemma preimage_box [Norm S] (R : ℝ) :
    (MeasurableEquiv.finTwoArrow : (Fin 2 → S) ≃ᵐ S × S).symm ⁻¹' {s | ∀ i, ‖s i‖ ≤ R}
      = {p : S × S | ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R} := by
  ext p
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Fin.forall_fin_two]
  first
    | rfl
    | simp [MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo, piFinTwoEquiv]

end C4zb

namespace C4zm

/-- **Carathéodory measurability of the product integrand.** -/
theorem aestronglyMeasurable_integrand {Y : Type*} [MeasurableSpace Y] (Φ : ℝ × ℝ → Y → ℂ)
    (hc : ∀ s, Continuous fun τ => Φ τ s) (hmeas : ∀ τ, Measurable (Φ τ))
    {t : ℝ × ℝ → ℂ} {g : Y → ℂ} (ht : Measurable t) (hg : Measurable g)
    (μ : Measure (ℝ × ℝ)) (ν : Measure Y) :
    AEStronglyMeasurable (fun p : (ℝ × ℝ) × Y => Φ p.1 p.2 * (t p.1 * g p.2)) (μ.prod ν) := by
  have hu : Measurable (Function.uncurry Φ) :=
    measurable_uncurry_of_continuous_of_measurable hc hmeas
  have h : Measurable (fun p : (ℝ × ℝ) × Y => Function.uncurry Φ p * (t p.1 * g p.2)) :=
    hu.mul ((ht.comp measurable_fst).mul (hg.comp measurable_snd))
  exact h.aestronglyMeasurable

end C4zm

/-! ## C4sh: statement-side hypotheses `hm` and `hΦ` of `C4zh.hG_of_local_bound` (n = 2)

`F z0 z1 s0 s1 := T.continuation v ![z0, z1] (finTwoArrow.symm (s0, s1))`. Continuity in the real times comes from
`analytic` on `orderedTube 2` (the shift `∓ r I`, `r > 0`, stays in the tube); measurability in space from (A)(a);
the local L¹ bound from (A)(b) at radius `R0 + r` and gap `δ = min (2 r) 1`, moved to `Space × Space` by `C4zb`. -/

namespace C4sh

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex

/-- The shifted pair `(τ0 − r I, τ1 + r I)` lies in `orderedTube 2` for `r > 0`. -/
theorem shift_mem_tube {r : ℝ} (hr : 0 < r) (τ : ℝ × ℝ) :
    (![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] : Fin 2 → ℂ) ∈ Hierarchy.orderedTube 2 := by
  show StrictMono fun i : Fin 2 => ((![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] : Fin 2 → ℂ) i).im
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  show ((τ.1 : ℂ) - (r : ℂ) * I).im < ((τ.2 : ℂ) + (r : ℂ) * I).im
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
  linarith

theorem shift_continuous (r : ℝ) :
    Continuous fun τ : ℝ × ℝ => (![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] : Fin 2 → ℂ) := by
  refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simpa using (by fun_prop : Continuous fun τ : ℝ × ℝ => (τ.1 : ℂ) - (r : ℂ) * I)
  · simpa using (by fun_prop : Continuous fun τ : ℝ × ℝ => (τ.2 : ℂ) + (r : ℂ) * I)

/-- `hm` of `C4zh.hG_of_local_bound` for the continuation, from `analytic` and (A)(a). -/
theorem hm_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    {r : ℝ} (hr : 0 < r) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) (ht0 : Measurable t0) (ht1 : Measurable t1)
    (hg0 : Measurable g0) (hg1 : Measurable g1) :
    AEStronglyMeasurable (fun p : (ℝ × ℝ) × (Space × Space) =>
        T.continuation v ![(p.1.1 : ℂ) - (r : ℂ) * I, (p.1.2 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (p.2.1, p.2.2)) *
          ((t0 p.1.1 * t1 p.1.2) * (g0 p.2.1 * g1 p.2.2)))
      ((volume : Measure (ℝ × ℝ)).prod ((volume : Measure Space).prod (volume : Measure Space))) := by
  have hc : ∀ s : Space × Space, Continuous fun τ : ℝ × ℝ =>
      T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] (MeasurableEquiv.finTwoArrow.symm s) :=
    fun s => (hana _).continuousOn.comp_continuous (shift_continuous r) (shift_mem_tube hr)
  have hmeas : ∀ τ : ℝ × ℝ, Measurable fun s : Space × Space =>
      T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] (MeasurableEquiv.finTwoArrow.symm s) :=
    fun τ => (hAa _ (shift_mem_tube hr τ)).comp MeasurableEquiv.finTwoArrow.symm.measurable
  exact C4zm.aestronglyMeasurable_integrand
    (fun τ s => T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
      (MeasurableEquiv.finTwoArrow.symm s)) hc hmeas
    (t := fun τ : ℝ × ℝ => t0 τ.1 * t1 τ.2) (g := fun s : Space × Space => g0 s.1 * g1 s.2)
    ((ht0.comp measurable_fst).mul (ht1.comp measurable_snd))
    ((hg0.comp measurable_fst).mul (hg1.comp measurable_snd)) _ _

theorem norm_shift_le (a r : ℝ) (s : ℝ) (hs : s = r ∨ s = -r) : ‖(a : ℂ) + (s : ℂ) * I‖ ≤ |a| + |r| := by
  calc ‖(a : ℂ) + (s : ℂ) * I‖ ≤ ‖(a : ℂ)‖ + ‖(s : ℂ) * I‖ := norm_add_le _ _
    _ = |a| + |r| := by
      rcases hs with rfl | rfl <;> simp [Complex.norm_real, Real.norm_eq_abs, abs_neg, norm_mul, Complex.norm_I]

/-- `hΦ` of `C4zh.hG_of_local_bound` from (A)(b): for `τ ∈ [-R0,R0]²`, radius `R0 + r`, gap `min (2 r) 1`. -/
theorem hPhi_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hAb : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    {r : ℝ} (hr : 0 < r) (R0 : ℝ) :
    ∃ Cb : ℝ, ∀ τ ∈ Icc (-R0) R0 ×ˢ Icc (-R0) R0,
      IntegrableOn (fun s : Space × Space =>
          T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)))
        (MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r})
        ((volume : Measure Space).prod volume) ∧
      ∫ s in MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r},
          ‖T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (s.1, s.2))‖ ∂((volume : Measure Space).prod volume) ≤ Cb := by
  obtain ⟨K, N, hKN⟩ := hAb (R0 + r)
  refine ⟨K * (min (2 * r) 1) ^ (-N), fun τ hτ => ?_⟩
  have hδ : 0 < min (2 * r) 1 := lt_min (by linarith) one_pos
  have hz : ∀ i, ‖(![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] : Fin 2 → ℂ) i‖ ≤ R0 + r := by
    have h1 : |τ.1| ≤ R0 := abs_le.2 ⟨hτ.1.1, hτ.1.2⟩
    have h2 : |τ.2| ≤ R0 := abs_le.2 ⟨hτ.2.1, hτ.2.2⟩
    have hra : |r| = r := abs_of_pos hr
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have := norm_shift_le τ.1 r (-r) (Or.inr rfl)
      show ‖(τ.1 : ℂ) - (r : ℂ) * I‖ ≤ R0 + r
      have e : (τ.1 : ℂ) - (r : ℂ) * I = (τ.1 : ℂ) + ((-r : ℝ) : ℂ) * I := by push_cast; ring
      rw [e]; linarith
    · have := norm_shift_le τ.2 r r (Or.inl rfl)
      show ‖(τ.2 : ℂ) + (r : ℂ) * I‖ ≤ R0 + r
      linarith
  have hgap : ∀ i j : Fin 2, i < j →
      min (2 * r) 1 ≤ ((![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] : Fin 2 → ℂ) j).im -
        ((![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] : Fin 2 → ℂ) i).im := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | (show min (2 * r) 1 ≤ ((τ.2 : ℂ) + (r : ℂ) * I).im - ((τ.1 : ℂ) - (r : ℂ) * I).im
           simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
             Complex.I_re, Complex.I_im]
           linarith [min_le_left (2 * r) 1])
  have hA := hKN _ hδ (min_le_right _ _) _ hz hgap
  -- `volume` on `Fin 2 → Space` is `Measure.pi fun _ => volume` by `rfl` (`volume_pi`, Constructions/Pi.lean l. 660)
  exact C4zb.bound_prod (volume : Measure Space) (fun s => T.continuation v _ s) _ hA

end C4sh


/-! # C4zr: the shuffle `((a, b), (c, d)) ↦ ((a, c), (b, d))` is measure preserving (camp 3, pure Mathlib) -/

namespace C4zr

variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]

/-- **The shuffle is measure preserving.** -/
theorem measurePreserving_shuffle (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun q : (A × B) × (C × D) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 : MeasurePreserving
      (Prod.map (id : A → A) (MeasurableEquiv.prodAssoc (α := B) (β := C) (γ := D)).symm)
      (μa.prod (μb.prod (μc.prod μd))) (μa.prod ((μb.prod μc).prod μd)) :=
    (MeasurePreserving.id μa).prod ((measurePreserving_prodAssoc μb μc μd).symm _)
  have h3 : MeasurePreserving
      (Prod.map (id : A → A) (Prod.map (Prod.swap : B × C → C × B) (id : D → D)))
      (μa.prod ((μb.prod μc).prod μd)) (μa.prod ((μc.prod μb).prod μd)) :=
    (MeasurePreserving.id μa).prod (Measure.measurePreserving_swap.prod (MeasurePreserving.id μd))
  have h4 : MeasurePreserving
      (Prod.map (id : A → A) (MeasurableEquiv.prodAssoc (α := C) (β := B) (γ := D)))
      (μa.prod ((μc.prod μb).prod μd)) (μa.prod (μc.prod (μb.prod μd))) :=
    (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h5 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := A) (β := C) (γ := B × D)).symm
      (μa.prod (μc.prod (μb.prod μd))) ((μa.prod μc).prod (μb.prod μd)) :=
    (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm _
  have h := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  first
    | exact h
    | (convert h using 1; funext q; rfl)

end C4zr



section C4zgpart
open MeasureTheory Set

namespace C4zg

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- Pointwise domination of the inner integrand by the cut-off kernel norm. -/
lemma norm_le_indicator {Φ : X → Y → ℂ} {t : X → ℂ} {g : Y → ℂ} {B : Set Y} {Ct Cg : ℝ}
    (hCt : 0 ≤ Ct) (ht : ∀ x, ‖t x‖ ≤ Ct) (hg : ∀ y, ‖g y‖ ≤ Cg)
    (hgB : ∀ y, y ∉ B → g y = 0) (x : X) (y : Y) :
    ‖Φ x y * (t x * g y)‖ ≤ B.indicator (fun y => Ct * Cg * ‖Φ x y‖) y := by
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy, norm_mul, norm_mul]
    have h1 : ‖t x‖ * ‖g y‖ ≤ Ct * Cg := mul_le_mul (ht x) (hg y) (norm_nonneg _) hCt
    calc ‖Φ x y‖ * (‖t x‖ * ‖g y‖) ≤ ‖Φ x y‖ * (Ct * Cg) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = Ct * Cg * ‖Φ x y‖ := by ring
  · rw [Set.indicator_of_notMem hy, hgB y hy]
    simp

/-- **Integrability of `Φ x y · (t x · g y)` from a uniform local L¹ bound on `Φ`.** -/
theorem integrable_prod_of_local_bound [SFinite ν] {Φ : X → Y → ℂ} {t : X → ℂ} {g : Y → ℂ}
    {K : Set X} {B : Set Y} {Ct Cg C : ℝ} (hK : μ K ≠ ⊤) (hKm : MeasurableSet K) (hB : MeasurableSet B)
    (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ x, ‖t x‖ ≤ Ct) (htK : ∀ x, x ∉ K → t x = 0)
    (hg : ∀ y, ‖g y‖ ≤ Cg) (hgB : ∀ y, y ∉ B → g y = 0)
    (hΦ : ∀ x ∈ K, IntegrableOn (Φ x) B ν ∧ ∫ y in B, ‖Φ x y‖ ∂ν ≤ C)
    (hm : AEStronglyMeasurable (fun p : X × Y => Φ p.1 p.2 * (t p.1 * g p.2)) (μ.prod ν)) :
    Integrable (fun p : X × Y => Φ p.1 p.2 * (t p.1 * g p.2)) (μ.prod ν) := by
  have hdom : ∀ x ∈ K, Integrable (B.indicator (fun y => Ct * Cg * ‖Φ x y‖)) ν := fun x hx =>
    (integrable_indicator_iff hB).2 (Integrable.const_mul (Integrable.norm (hΦ x hx).1) (Ct * Cg))
  have hzero : ∀ x, x ∉ K → (fun y => Φ x y * (t x * g y)) = fun _ => (0 : ℂ) := fun x hx => by
    funext y
    simp [htK x hx]
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [hm.prodMk_left] with x hx
    by_cases hxK : x ∈ K
    · exact (hdom x hxK).mono' hx (ae_of_all _ fun y => norm_le_indicator hCt ht hg hgB x y)
    · have h0 : Integrable (fun y => Φ x y * (t x * g y)) ν := by
        rw [hzero x hxK]
        exact integrable_zero _ _ _
      exact h0
  · refine Integrable.mono' (g := K.indicator (fun _ => Ct * Cg * C)) ?_ hm.norm.integral_prod_right' ?_
    · exact (integrable_indicator_iff hKm).2 (integrableOn_const hK)
    · refine ae_of_all _ fun x => ?_
      show ‖∫ y, ‖Φ x y * (t x * g y)‖ ∂ν‖ ≤ K.indicator (fun _ => Ct * Cg * C) x
      rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
        calc ∫ y, ‖Φ x y * (t x * g y)‖ ∂ν
            ≤ ∫ y, B.indicator (fun y => Ct * Cg * ‖Φ x y‖) y ∂ν :=
              integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) (hdom x hxK)
                (ae_of_all _ fun y => norm_le_indicator hCt ht hg hgB x y)
          _ = Ct * Cg * ∫ y in B, ‖Φ x y‖ ∂ν := by
              rw [integral_indicator hB, integral_const_mul]
          _ ≤ Ct * Cg * C := mul_le_mul_of_nonneg_left (hΦ x hxK).2 (mul_nonneg hCt hCg)
      · rw [Set.indicator_of_notMem hxK]
        simp [htK x hxK]

end C4zg
end C4zgpart

section C4zhpart
/-! ## C4zh: the hypothesis `hG` of C4zf from a uniform local L¹ bound

Apply C4zg on `(ℝ × ℝ) × (S × S)` (times, then spatial points) and move the result to `(ℝ × S) × (ℝ × S)` with the
measure-preserving shuffle of C4zr. -/
namespace C4zh

open MeasureTheory Set Complex

variable {S : Type*} [MeasurableSpace S]

/-- **`hG` of C4zf** (integrability of the two-point integrand at a fixed shift `r`) from: a uniform bound
`∫_B ‖F(τ0 − r i, τ1 + r i)(s0, s1)‖ ≤ C` for all times `τ ∈ K`, bounded tests vanishing off `K` (times) and off
`B` (spatial pairs), and joint a.e.-strong measurability of the regrouped integrand. -/
theorem hG_of_local_bound (μs : Measure S) [SFinite μs] (F : ℂ → ℂ → S → S → ℂ)
    (t0 t1 : ℝ → ℂ) (g0 g1 : S → ℂ) (r : ℝ) {K : Set (ℝ × ℝ)} {B : Set (S × S)} {Ct Cg C : ℝ}
    (hK : (volume : Measure (ℝ × ℝ)) K ≠ ⊤) (hKm : MeasurableSet K) (hB : MeasurableSet B)
    (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct) (htK : ∀ τ, τ ∉ K → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : S × S, ‖g0 s.1 * g1 s.2‖ ≤ Cg) (hgB : ∀ s, s ∉ B → g0 s.1 * g1 s.2 = 0)
    (hΦ : ∀ τ ∈ K, IntegrableOn (fun s : S × S => F ((τ.1 : ℂ) - (r : ℂ) * I) ((τ.2 : ℂ) + (r : ℂ) * I) s.1 s.2)
        B (μs.prod μs) ∧
      ∫ s in B, ‖F ((τ.1 : ℂ) - (r : ℂ) * I) ((τ.2 : ℂ) + (r : ℂ) * I) s.1 s.2‖ ∂(μs.prod μs) ≤ C)
    (hm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (S × S) =>
        F ((p.1.1 : ℂ) - (r : ℂ) * I) ((p.1.2 : ℂ) + (r : ℂ) * I) p.2.1 p.2.2 *
          ((t0 p.1.1 * t1 p.1.2) * (g0 p.2.1 * g1 p.2.2)))
      ((volume : Measure (ℝ × ℝ)).prod (μs.prod μs))) :
    Integrable (fun q : (ℝ × S) × (ℝ × S) =>
        F ((q.1.1 : ℂ) - (r : ℂ) * I) ((q.2.1 : ℂ) + (r : ℂ) * I) q.1.2 q.2.2 *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2)))
      (((volume : Measure ℝ).prod μs).prod ((volume : Measure ℝ).prod μs)) := by
  have hreg := C4zg.integrable_prod_of_local_bound
    (Φ := fun (τ : ℝ × ℝ) (s : S × S) => F ((τ.1 : ℂ) - (r : ℂ) * I) ((τ.2 : ℂ) + (r : ℂ) * I) s.1 s.2)
    (t := fun τ : ℝ × ℝ => t0 τ.1 * t1 τ.2) (g := fun s : S × S => g0 s.1 * g1 s.2)
    hK hKm hB hCt hCg ht htK hg hgB hΦ hm
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
  rw [hvol] at hreg
  have hmp := C4zr.measurePreserving_shuffle (volume : Measure ℝ) μs (volume : Measure ℝ) μs
  have h2 := (hmp.integrable_comp hreg.aestronglyMeasurable).2 hreg
  refine h2.congr (ae_of_all _ fun q => ?_)
  simp only [Function.comp_apply]
  ring

end C4zh
end C4zhpart


/-! ## C4si: integrability of the shifted smeared two-point continuation:
the full `hG`-type integrability for the continuation, from `analytic`, (A)(a), (A)(b). -/

namespace C4si

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex

theorem box_closed (R : ℝ) : IsClosed {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R} := by
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_le (continuous_apply i).norm continuous_const

theorem integrable_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    (hAb : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    {r : ℝ} (hr : 0 < r) (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Icc (-R0) R0 ×ˢ Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    Integrable (fun q : (ℝ × Space) × (ℝ × Space) =>
        T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2)))
      (((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume)) := by
  obtain ⟨Cb, hCb⟩ := C4sh.hPhi_of_A T v hAb hr R0
  have hK : (volume : Measure (ℝ × ℝ)) (Icc (-R0) R0 ×ˢ Icc (-R0) R0) ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hKm : MeasurableSet (Icc (-R0) R0 ×ˢ Icc (-R0) R0) := measurableSet_Icc.prod measurableSet_Icc
  have hB : MeasurableSet (MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r}) :=
    (box_closed _).measurableSet.preimage MeasurableEquiv.finTwoArrow.symm.measurable
  exact C4zh.hG_of_local_bound (volume : Measure Space)
    (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
    t0 t1 g0 g1 r hK hKm hB hCt hCg ht htK hg hgB hCb
    (C4sh.hm_of_A T v hana hAa hr t0 t1 g0 g1 ht0 ht1 hg0 hg1)

end C4si

/-! ## C4pl: the hypotheses of `C4si.integrable_of_A`
come from `Properties` (field `reconstruction.analytic`) and from (A) for the same `T`, specialised to `n = 2`.
(A) = measurability in space on the tube + locally uniform local L¹ growth, in per-`T` form. -/

namespace C4pl

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex

/-- **Integrability of the shifted, smeared two-point continuation from `Properties` and (A).** -/
theorem integrable_of_properties {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ} (T : Hierarchy C)
    (hP : T.Properties order)
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag)
    {r : ℝ} (hr : 0 < r) (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Icc (-R0) R0 ×ˢ Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    Integrable (fun q : (ℝ × Space) × (ℝ × Space) =>
        T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2)))
      (((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume)) :=
  C4si.integrable_of_A T v (fun s => hP.reconstruction.analytic v s) (hA 2 v).1 (hA 2 v).2 hr R0
    t0 t1 g0 g1 hCt hCg ht htK hg hgB ht0 ht1 hg0 hg1

end C4pl


/-! ## C4pm: the shifted, smeared two-point continuation integral is the time integral of the spatially smeared
continuation (C4zr regrouping applied to `F z0 z1 s0 s1 := T.continuation v ![z0, z1] (finTwoArrow.symm (s0, s1))`,
integrability from `Properties` and (A) through C4pl). -/

namespace C4pm

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex

/-- **Regrouping:** a two-point integral over `(A × B) × (C × D)` is the `A × C` integral of the `B × D`
integral (through the measure-preserving shuffle of C4zr, no new definitions). -/
theorem integral_regroup {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd]
    (G : (A × B) × (C × D) → E) (hG : Integrable G ((μa.prod μb).prod (μc.prod μd))) :
    ∫ q, G q ∂((μa.prod μb).prod (μc.prod μd))
      = ∫ τ, ∫ s, G ((τ.1, s.1), (τ.2, s.2)) ∂(μb.prod μd) ∂(μa.prod μc) := by
  have hmp := C4zr.measurePreserving_shuffle μa μc μb μd
  have hint := (hmp.integrable_comp hG.aestronglyMeasurable).2 hG
  have e := integral_map (f := G) hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hG.aestronglyMeasurable)
  rw [hmp.map_eq] at e
  rw [e]
  exact integral_prod _ hint

/-- **Regrouping of the shifted two-point continuation integral into the smeared pairing.** -/
theorem integral_eq_smeared_pairing_of_properties {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag)
    {r : ℝ} (hr : 0 < r) (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Icc (-R0) R0 ×ˢ Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    ∫ q : (ℝ × Space) × (ℝ × Space),
        T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))
        ∂(((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume))
      = ∫ τ : ℝ × ℝ, (∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) *
          (t0 τ.1 * t1 τ.2) ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [integral_regroup (volume : Measure ℝ) (volume : Measure Space) (volume : Measure ℝ) (volume : Measure Space) _
    (C4pl.integrable_of_properties T hP hA v hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB ht0 ht1 hg0 hg1)]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  ring

end C4pm


/-! ### C4pt: two-point configurations as pairs of (time, space) points

`Points 2` (two spacetime points with the `L²` norm) is measure-preservingly equivalent to
`(ℝ × Space) × (ℝ × Space)` via (time, spatial part) of each point. Together with the explicit form of
the shifted complex times for the height `![-1, 1]`, of `spatialPoints` and of a two-slot tensor test,
this rewrites the statement's `boundary` integral in the coordinates used by the smeared-pairing
regrouping above. No new definitions. -/
section C4pt
open MeasureTheory Complex

/-- `Points 2` is measure-preservingly equivalent to two copies of `ℝ × Space`, point by point
(time coordinate, spatial part). -/
theorem c4pt_points2_equiv : ∃ Φ : Points 2 ≃ᵐ (ℝ × Space) × (ℝ × Space), MeasurePreserving Φ ∧
    ∀ x : Points 2, Φ x = ((time (x.ofLp 0), spatial (x.ofLp 0)), (time (x.ofLp 1), spatial (x.ofLp 1))) := by
  let ι : Points 2 ≃ₗᵢ[ℝ] WithLp 2 (Spacetime × Spacetime) :=
    { toLinearEquiv := ((WithLp.linearEquiv 2 ℝ (Fin 2 → Spacetime)).trans
          (LinearEquiv.finTwoArrow ℝ Spacetime)).trans (WithLp.linearEquiv 2 ℝ (Spacetime × Spacetime)).symm
      norm_map' := by
        intro x
        rw [WithLp.prod_norm_eq_of_L2, PiLp.norm_eq_of_L2 x, Fin.sum_univ_two]
        all_goals first | rfl | simp [LinearEquiv.finTwoArrow] }
  have h0 : MeasurePreserving (ι.toHomeomorph.toMeasurableEquiv) := ι.measurePreserving
  have hP := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Spacetime Spacetime
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))
  let ψ : Spacetime ≃ᵐ ℝ × Space :=
    ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3))).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
  have hψ : MeasurePreserving ψ volume volume := h3.comp (h2.comp h1)
  have hsa3 : ∀ i : Fin 3, (3 : Fin 4).succAbove i = i.castSucc := fun i => Fin.succAbove_last_apply i
  have hψx : ∀ y : Spacetime, ψ y = (time y, spatial y) := by
    intro y
    refine Prod.ext rfl ?_
    first
      | (simp [ψ, spatial, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr]
         first
           | (funext i; simp only [Fin.removeNth]; exact congrArg y.ofLp (Fin.succAbove_last_apply i))
           | (funext i; exact congrArg y.ofLp (hsa3 i))
           | (ext i; simp [Fin.removeNth, hsa3])
           | (ext i; rfl))
      | (ext i; simp [ψ, spatial, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr,
          Fin.removeNth, hsa3])
      | (ext i; exact congrArg y.ofLp (hsa3 i))
  refine ⟨(ι.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Spacetime × Spacetime)).symm).trans
      (MeasurableEquiv.prodCongr ψ ψ), (hψ.prod hψ).comp (hP.comp h0), ?_⟩
  intro x
  show (ψ (x.ofLp 0), ψ (x.ofLp 1)) = _
  rw [hψx, hψx]

/-- The shifted complex times of the `boundary` clause for the height `![-1, 1]`. -/
theorem c4pt_complexShift (r : ℝ) (x : Points 2) :
    Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x
      = ![(time (x.ofLp 0) : ℂ) - (r : ℂ) * I, (time (x.ofLp 1) : ℂ) + (r : ℂ) * I] := by
  funext i
  fin_cases i <;> simp [Hierarchy.complexShift] <;> ring

/-- `spatialPoints` of a two-point configuration, in the `finTwoArrow` form of the regrouping. -/
theorem c4pt_spatialPoints (x : Points 2) :
    Hierarchy.spatialPoints x
      = MeasurableEquiv.finTwoArrow.symm (spatial (x.ofLp 0), spatial (x.ofLp 1)) := by
  funext i
  fin_cases i <;> rfl

/-- A two-slot tensor test is the product of its slots. -/
theorem c4pt_tensorTest (φ0 φ1 : TestFunction) (x : Points 2) :
    Hierarchy.tensorTest ![φ0, φ1] x = φ0 (x.ofLp 0) * φ1 (x.ofLp 1) := by
  simp [Hierarchy.tensorTest, Fin.prod_univ_two]

end C4pt


/-! ### C4pu: the `boundary` integral for product tests in (time, space) coordinates

For two Schwartz tests that factor as (time factor) × (spatial factor), the two-point integral of the
`boundary` clause at height `![-1, 1]` equals the integral over `(ℝ × Space) × (ℝ × Space)` used by the
smeared-pairing regrouping (C4pm). No new definitions. -/
section C4pu
open MeasureTheory Complex

/-- The `boundary` integral at height `![-1, 1]` against product tests, rewritten over
`(ℝ × Space) × (ℝ × Space)`. -/
theorem c4pu_boundary_integral_eq {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (v : Fin 2 → T.Tag) (r : ℝ) (φ0 φ1 : TestFunction) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ)
    (hφ0 : ∀ y : Spacetime, φ0 y = t0 (time y) * g0 (spatial y))
    (hφ1 : ∀ y : Spacetime, φ1 y = t1 (time y) * g1 (spatial y)) :
    ∫ x : Points 2, T.continuation v (Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest ![φ0, φ1] x
      = ∫ q : (ℝ × Space) × (ℝ × Space),
        T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))
        ∂(((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume)) := by
  obtain ⟨Φ, hΦ, hΦx⟩ := c4pt_points2_equiv
  refine Eq.trans ?_ (hΦ.integral_comp' (fun q : (ℝ × Space) × (ℝ × Space) =>
    T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
        (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
      ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))))
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [hΦx x]
  dsimp only
  rw [c4pt_complexShift r x, c4pt_spatialPoints x, c4pt_tensorTest, hφ0, hφ1]
  all_goals first | rfl | ring

end C4pu


/-! ### C4pv: boundary values of the shifted two-point integrals for product tests

Two reconstructed hierarchies with the same two-point Wightman data: the difference of their shifted
two-point continuation integrals over `(ℝ × Space) × (ℝ × Space)` against a product test
`(t0 ⊗ g0) ⊗ (t1 ⊗ g1)` (each factor pair smooth with compact support on `ℝ × Space`) tends to `0` as the
shift `r → 0+`. Uses the `boundary` clause through `q8_boundary_diff` and the coordinate change C4pu.
No new definitions. -/
section C4pv
open MeasureTheory Complex Filter Topology

open scoped ContDiff in
/-- The shifted two-point integrals of two hierarchies with equal two-point Wightman data have the same
limit as `r → 0+`, against product tests in (time, space) coordinates. -/
theorem c4pv_product_boundary_diff {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hR' : T'.Reconstructed) (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ)
    (h0 : ContDiff ℝ ∞ (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (hc0 : HasCompactSupport (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (h1 : ContDiff ℝ ∞ (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hc1 : HasCompactSupport (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    Tendsto (fun r : ℝ =>
      (∫ q : (ℝ × Space) × (ℝ × Space),
        T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))
        ∂(((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume))) -
      ∫ q : (ℝ × Space) × (ℝ × Space),
        T'.continuation v' ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))
        ∂(((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume)))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨φ0, hφ0⟩ := q7_pull_test (fun p : ℝ × Space => t0 p.1 * g0 p.2) h0 hc0
  obtain ⟨φ1, hφ1⟩ := q7_pull_test (fun p : ℝ × Space => t1 p.1 * g1 p.2) h1 hc1
  have key := q8_boundary_diff T hR T' hR' v v' (![-1, 1] : Fin 2 → ℝ) q8_height_strictMono ![φ0, φ1]
    (hW ![φ0, φ1])
  refine key.congr (fun r => ?_)
  beta_reduce
  rw [c4pu_boundary_integral_eq T v r φ0 φ1 t0 t1 g0 g1 (fun y => hφ0 y) (fun y => hφ1 y),
    c4pu_boundary_integral_eq T' v' r φ0 φ1 t0 t1 g0 g1 (fun y => hφ0 y) (fun y => hφ1 y)]

end C4pv


/-! ### C4pw: the smeared-difference pairing tends to zero

For two hierarchies with the properties, the (A) bound and equal two-point Wightman data, the time
pairing of the difference of the spatially smeared shifted continuations tends to `0` as the shift
`r → 0+`. C4pv rewritten with the regrouping C4pm for each hierarchy. No new definitions. -/
section C4pw
open MeasureTheory Complex Filter Topology

open scoped ContDiff in
/-- Time pairing of the difference of the spatially smeared shifted two-point continuations → 0. -/
theorem c4pw_smeared_diff_tendsto {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} {order' : ℕ → ℕ} (T' : Hierarchy C') (hP' : T'.Properties order')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Set.Icc (-R0) R0 ×ˢ Set.Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1)
    (h0 : ContDiff ℝ ∞ (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (hc0 : HasCompactSupport (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (h1 : ContDiff ℝ ∞ (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hc1 : HasCompactSupport (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    (hI : ∀ r : ℝ, 0 < r → Integrable (fun τ : ℝ × ℝ => (∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2))
          ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    (hI' : ∀ r : ℝ, 0 < r → Integrable (fun τ : ℝ × ℝ => (∫ s : Space × Space,
            T'.continuation v' ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2))
          ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    Tendsto (fun r : ℝ => ∫ τ : ℝ × ℝ,
        ((∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) -
          ∫ s : Space × Space,
            T'.continuation v' ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) (𝓝[>] 0) (𝓝 0) := by
  refine (c4pv_product_boundary_diff T hP.reconstruction T' hP'.reconstruction v v' t0 t1 g0 g1
    h0 hc0 h1 hc1 hW).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr0
  have hr : (0 : ℝ) < r := hr0
  have hgB' : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0 := by
    intro s hs
    refine hgB s (fun hm => hs ?_)
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hm ⊢
    intro i
    linarith [hm i]
  try beta_reduce
  rw [C4pm.integral_eq_smeared_pairing_of_properties T hP hA v hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB'
      ht0 ht1 hg0 hg1,
    C4pm.integral_eq_smeared_pairing_of_properties T' hP' hA' v' hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB'
      ht0 ht1 hg0 hg1,
    ← integral_sub (hI r hr) (hI' r hr)]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  try beta_reduce
  ring

end C4pw


/-! ### C4px: integrability of the time pairing, and C4pw without integrability hypotheses

The time-pairing integrand of the spatially smeared shifted continuation is integrable (C4pl through
the shuffle of C4zr and `Integrable.integral_prod_left`), so the integrability hypotheses of C4pw
can be dropped. No new definitions. -/
section C4px
open MeasureTheory Complex Filter Topology

/-- The time-pairing integrand of the smeared shifted two-point continuation is integrable. -/
theorem c4px_integrable_tau {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) {r : ℝ} (hr : 0 < r)
    (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Set.Icc (-R0) R0 ×ˢ Set.Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    Integrable (fun τ : ℝ × ℝ => (∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2))
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hgB' : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0 := by
    intro s hs
    refine hgB s (fun hm => hs ?_)
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hm ⊢
    intro i
    linarith [hm i]
  have hG := C4pl.integrable_of_properties T hP hA v hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB'
    ht0 ht1 hg0 hg1
  have hmp := C4zr.measurePreserving_shuffle (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure Space) (volume : Measure Space)
  have hint := (hmp.integrable_comp hG.aestronglyMeasurable).2 hG
  refine hint.integral_prod_left.congr (ae_of_all _ fun τ => ?_)
  try beta_reduce
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  try beta_reduce
  try simp only [Function.comp_apply]
  ring

open scoped ContDiff in
/-- C4pw without the integrability hypotheses. -/
theorem c4px_smeared_diff_tendsto {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} {order' : ℕ → ℕ} (T' : Hierarchy C') (hP' : T'.Properties order')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Set.Icc (-R0) R0 ×ˢ Set.Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1)
    (h0 : ContDiff ℝ ∞ (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (hc0 : HasCompactSupport (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (h1 : ContDiff ℝ ∞ (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hc1 : HasCompactSupport (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    Tendsto (fun r : ℝ => ∫ τ : ℝ × ℝ,
        ((∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) -
          ∫ s : Space × Space,
            T'.continuation v' ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) (𝓝[>] 0) (𝓝 0) := by
  exact c4pw_smeared_diff_tendsto T hP T' hP' hA hA' v v' R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB
    ht0 ht1 hg0 hg1 h0 hc0 h1 hc1 hW
    (fun r hr => c4px_integrable_tau T hP hA v hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB ht0 ht1 hg0 hg1)
    (fun r hr => c4px_integrable_tau T' hP' hA' v' hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB ht0 ht1 hg0 hg1)

end C4px


/-! ### C4py: sheared coordinates of the C4sg integrand

With centre `a = (τ0 + τ1)/2` and relative time `w = (τ1 - τ0)/2 + y i`, the two complex times
`a - w`, `a + w` used by the smeared continuation are `τ0 - y i` and `τ1 + y i`, the shifted times of C4pm. -/
section C4py
open Complex

/-- The sheared coordinates of C4sg give the shifted times of C4pm. -/
theorem c4py_shear (τ0 τ1 y : ℝ) :
    ((((τ0 + τ1) / 2 : ℝ) : ℂ) - ((((τ1 - τ0) / 2 : ℝ) : ℂ) + y * I) = (τ0 : ℂ) - (y : ℂ) * I) ∧
    ((((τ0 + τ1) / 2 : ℝ) : ℂ) + ((((τ1 - τ0) / 2 : ℝ) : ℂ) + y * I) = (τ1 : ℂ) + (y : ℂ) * I) := by
  constructor <;> push_cast <;> ring

end C4py

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12

/-! ## Camp 3 C4hz: pure pieces for C4sf's hloc (C4cg, C4cw, C4cb/C4cl). -/

section C4cgpart

/-!
# C4cg: circle geometry for `hcirc` of `C4cl.hloc_of_circle` (pure Mathlib)

For `u = circleMap w₀ (3/4 · Im w₀) θ` (Im w₀ > 0) and real `a`, the pair `z = ![a - u, a + u]`
satisfies the side conditions of (A)(b): `‖z i‖ ≤ |a| + ‖w₀‖ + (3/4) Im w₀` for both `i`, and the
time-ordered gap `Im z 1 - Im z 0 = 2 Im u ≥ Im w₀ / 2 ≥ min (Im w₀/2) 1`, uniformly in `θ`.
-/

open Complex Metric Real

namespace C4cg

theorem norm_circle_sub {w₀ : ℂ} {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    ‖circleMap w₀ R θ - w₀‖ = R := by
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hR]

theorem im_circle_ge {w₀ : ℂ} (hw₀ : 0 < w₀.im) (θ : ℝ) :
    w₀.im / 4 ≤ (circleMap w₀ (3 / 4 * w₀.im) θ).im := by
  have hR : 0 ≤ 3 / 4 * w₀.im := by linarith
  have h1 : |(circleMap w₀ (3 / 4 * w₀.im) θ - w₀).im|
      ≤ ‖circleMap w₀ (3 / 4 * w₀.im) θ - w₀‖ := Complex.abs_im_le_norm _
  rw [norm_circle_sub hR, Complex.sub_im] at h1
  have h2 := (abs_le.1 h1).1
  linarith

theorem norm_circle_le {w₀ : ℂ} {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    ‖circleMap w₀ R θ‖ ≤ ‖w₀‖ + R := by
  have h := norm_add_le w₀ (circleMap w₀ R θ - w₀)
  have e : w₀ + (circleMap w₀ R θ - w₀) = circleMap w₀ R θ := by ring
  rw [e, norm_circle_sub hR] at h
  exact h

/-- Generic packaging: any `u` with `‖u‖ ≤ B` and `δ ≤ 2 Im u` gives (A)(b)'s side conditions
for `z = ![a - u, a + u]` with radius `|a| + B` and gap `δ`. -/
theorem fin2_bounds (a : ℝ) (u : ℂ) {B δ : ℝ} (hn : ‖u‖ ≤ B) (hδ : δ ≤ 2 * u.im) :
    (∀ i : Fin 2, ‖(![(a : ℂ) - u, (a : ℂ) + u] : Fin 2 → ℂ) i‖ ≤ |a| + B) ∧
    (∀ i j : Fin 2, i < j →
      δ ≤ ((![(a : ℂ) - u, (a : ℂ) + u] : Fin 2 → ℂ) j).im
        - ((![(a : ℂ) - u, (a : ℂ) + u] : Fin 2 → ℂ) i).im) := by
  have ha : ‖(a : ℂ)‖ = |a| := by rw [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · show ‖(a : ℂ) - u‖ ≤ |a| + B
      calc ‖(a : ℂ) - u‖ ≤ ‖(a : ℂ)‖ + ‖u‖ := norm_sub_le _ _
        _ ≤ |a| + B := by rw [ha]; linarith
    · show ‖(a : ℂ) + u‖ ≤ |a| + B
      calc ‖(a : ℂ) + u‖ ≤ ‖(a : ℂ)‖ + ‖u‖ := norm_add_le _ _
        _ ≤ |a| + B := by rw [ha]; linarith
  · have hv : (i : ℕ) < (j : ℕ) := Fin.lt_iff_val_lt_val.1 hij
    have hj2 : (j : ℕ) < 2 := j.isLt
    have hi0 : i = 0 := Fin.ext (by show (i : ℕ) = 0; omega)
    have hj1 : j = 1 := Fin.ext (by show (j : ℕ) = 1; omega)
    subst hi0 hj1
    show δ ≤ ((a : ℂ) + u).im - ((a : ℂ) - u).im
    rw [Complex.add_im, Complex.sub_im, Complex.ofReal_im]
    linarith

/-- The circle `|u - w₀| = (3/4) Im w₀` instance, uniform in `θ`. -/
theorem circle_side_conditions (a : ℝ) {w₀ : ℂ} (hw₀ : 0 < w₀.im) (θ : ℝ) :
    (∀ i : Fin 2, ‖(![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ,
        (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ] : Fin 2 → ℂ) i‖
        ≤ |a| + (‖w₀‖ + 3 / 4 * w₀.im)) ∧
    (∀ i j : Fin 2, i < j →
      min (w₀.im / 2) 1 ≤ ((![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ,
          (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ] : Fin 2 → ℂ) j).im
        - ((![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ,
          (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ] : Fin 2 → ℂ) i).im) := by
  have hR : 0 ≤ 3 / 4 * w₀.im := by linarith
  have him := im_circle_ge hw₀ θ
  have hm := min_le_left (w₀.im / 2) 1
  exact fin2_bounds a _ (norm_circle_le hR θ) (by linarith)

theorem gap_pos {w₀ : ℂ} (hw₀ : 0 < w₀.im) : 0 < min (w₀.im / 2) 1 :=
  lt_min (by linarith) one_pos

end C4cg

end C4cgpart

section C4cwpart

/-!
# C4cw: a box L¹ bound gives a full-space L¹ bound against a bounded weight supported in the box
(pure Mathlib). Used per circle point `θ` for `hcirc` of `C4cl.hloc_of_circle`, with
`Φ = continuation at ![a - u θ, a + u θ]`, `g = g0 ⊗ g1`, `B` = the (A)(b) box (C4hc).
-/

open MeasureTheory Set

namespace C4cw

variable {α : Type*} [MeasurableSpace α]

theorem weighted_bound (μ : Measure α) (Φ g : α → ℂ) {B : Set α} {C Cg : ℝ}
    (hB : MeasurableSet B) (hCg : 0 ≤ Cg) (hg : ∀ s, ‖g s‖ ≤ Cg) (hgB : ∀ s, s ∉ B → g s = 0)
    (hgm : AEStronglyMeasurable g μ)
    (hΦ : IntegrableOn Φ B μ ∧ ∫ s in B, ‖Φ s‖ ∂μ ≤ C) :
    Integrable (fun s => Φ s * g s) μ ∧ ∫ s, ‖Φ s * g s‖ ∂μ ≤ Cg * C := by
  have hpt : ∀ s, ‖Φ s * g s‖ ≤ Cg * ‖Φ s‖ := by
    intro s
    rw [norm_mul, mul_comm Cg]
    exact mul_le_mul_of_nonneg_left (hg s) (norm_nonneg _)
  have heq : (fun s => Φ s * g s) = B.indicator (fun s => Φ s * g s) := by
    funext s
    by_cases hs : s ∈ B
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, hgB s hs, mul_zero]
  have hIB : IntegrableOn (fun s => Φ s * g s) B μ :=
    Integrable.mono' (hΦ.1.norm.const_mul Cg) (hΦ.1.aestronglyMeasurable.mul hgm.restrict)
      (Filter.Eventually.of_forall hpt)
  have hI : Integrable (fun s => Φ s * g s) μ := by
    rw [heq]; exact (integrable_indicator_iff hB).2 hIB
  refine ⟨hI, ?_⟩
  have h1 : ∫ s, ‖Φ s * g s‖ ∂μ = ∫ s in B, ‖Φ s * g s‖ ∂μ := by
    rw [← integral_indicator hB]
    congr 1
    funext s
    by_cases hs : s ∈ B
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, hgB s hs, mul_zero, norm_zero]
  rw [h1]
  calc ∫ s in B, ‖Φ s * g s‖ ∂μ ≤ ∫ s in B, Cg * ‖Φ s‖ ∂μ :=
        setIntegral_mono hIB.norm (hΦ.1.norm.const_mul Cg) hpt
    _ = Cg * ∫ s in B, ‖Φ s‖ ∂μ := integral_const_mul _ _
    _ ≤ Cg * C := mul_le_mul_of_nonneg_left hΦ.2 hCg

end C4cw

end C4cwpart

section C4cbpart

/-!
# A pointwise Cauchy bound on a fixed circle, and its parametric (integrable) form

For `f` holomorphic on `closedBall c R`, `ρ < R` and `w ∈ ball c ρ`:
`‖f w‖ ≤ (2π)⁻¹ * (R/(R-ρ)) * ∫ θ in 0..2π, ‖f (circleMap c R θ)‖`.
The right side does not depend on `w`, so for a family `F z s` it gives a dominating
function `bound s` on `ball c ρ` that is integrable as soon as the circle slices
`s ↦ F (circleMap c R θ) s` have a uniform L¹ bound (Tonelli). Pure Mathlib.
-/

open Complex Metric Real MeasureTheory Set

namespace C4cb

theorem norm_le_circle_bound {f : ℂ → ℂ} {c w : ℂ} {R ρ : ℝ} (hR : 0 < R) (hρR : ρ < R)
    (hd : DifferentiableOn ℂ f (closedBall c R)) (hw : w ∈ ball c ρ) :
    ‖f w‖ ≤ (2 * π)⁻¹ * (R / (R - ρ)) * ∫ θ in (0:ℝ)..2 * π, ‖f (circleMap c R θ)‖ := by
  have hw' : w ∈ ball c R := ball_subset_ball hρR.le hw
  have hRρ : 0 < R - ρ := by linarith
  have hC := hd.circleIntegral_sub_inv_smul hw'
  have hpt : ∀ θ : ℝ, ‖deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ • f (circleMap c R θ))‖
      ≤ (R / (R - ρ)) * ‖f (circleMap c R θ)‖ := by
    intro θ
    have h1 : ‖deriv (circleMap c R) θ‖ = R := by
      rw [deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one, abs_of_pos hR]
    have h2 : R - ρ ≤ ‖circleMap c R θ - w‖ := by
      have e1 : ‖circleMap c R θ - c‖ = R := by
        rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]
      have e2 : ‖w - c‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hw
      have e4 := norm_sub_norm_le (circleMap c R θ - c) (w - c)
      have e3 : circleMap c R θ - c - (w - c) = circleMap c R θ - w := by ring
      rw [e3] at e4
      linarith
    have hpos : 0 < ‖circleMap c R θ - w‖ := by linarith
    rw [norm_smul, norm_smul, h1, norm_inv]
    calc R * (‖circleMap c R θ - w‖⁻¹ * ‖f (circleMap c R θ)‖)
        = (R / ‖circleMap c R θ - w‖) * ‖f (circleMap c R θ)‖ := by ring
      _ ≤ (R / (R - ρ)) * ‖f (circleMap c R θ)‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hR.le hRρ h2) (norm_nonneg _)
  have hint : IntervalIntegrable (fun θ => ‖f (circleMap c R θ)‖) volume 0 (2 * π) := by
    have hcont : Continuous fun θ => ‖f (circleMap c R θ)‖ := by
      have hs : ContinuousOn f (sphere c R) := hd.continuousOn.mono sphere_subset_closedBall
      exact (hs.comp_continuous (continuous_circleMap c R)
        (fun θ => circleMap_mem_sphere c hR.le θ)).norm
    exact hcont.intervalIntegrable _ _
  have hmain : ‖(2 * π * I : ℂ) • f w‖ ≤
      ∫ θ in (0:ℝ)..2 * π, (R / (R - ρ)) * ‖f (circleMap c R θ)‖ := by
    rw [← hC, circleIntegral]
    exact intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Filter.Eventually.of_forall fun θ _ => hpt θ) (hint.const_mul _)
  rw [intervalIntegral.integral_const_mul, norm_smul] at hmain
  have hn : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    first
    | (rw [norm_mul, norm_I, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos])
    | simp [abs_of_pos Real.pi_pos]
  rw [hn] at hmain
  have h2pi : 0 < 2 * π := Real.two_pi_pos
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ h2pi]
  first
  | (rw [mul_comm]; exact hmain)
  | linarith
  | nlinarith [hmain]

/-- Parametric form: the circle bound is a dominating function uniform on `ball c ρ`,
integrable in `s` given joint a.e.-measurability on the circle and a uniform L¹ bound. -/
theorem circle_bound_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {F : ℂ → α → ℂ} {c : ℂ} {R C : ℝ} (K : ℝ)
    (hmeas : AEStronglyMeasurable (fun p : ℝ × α => F (circleMap c R p.1) p.2)
      ((volume.restrict (Ioc (0:ℝ) (2 * π))).prod μ))
    (hbd : ∀ θ : ℝ, Integrable (F (circleMap c R θ)) μ ∧ ∫ s, ‖F (circleMap c R θ) s‖ ∂μ ≤ C) :
    Integrable (fun s => K * ∫ θ in (0:ℝ)..2 * π, ‖F (circleMap c R θ) s‖) μ := by
  have hprod : Integrable (fun p : ℝ × α => F (circleMap c R p.1) p.2)
      ((volume.restrict (Ioc (0:ℝ) (2 * π))).prod μ) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨Filter.Eventually.of_forall fun θ => (hbd θ).1, ?_⟩
    refine Integrable.mono' (integrable_const C) hmeas.norm.integral_prod_right' ?_
    refine Filter.Eventually.of_forall fun θ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
    exact (hbd θ).2
  have h2 := ((integrable_prod_iff' hmeas).1 hprod).2
  refine (h2.const_mul K).congr (Filter.Eventually.of_forall fun s => ?_)
  simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le] <;> rfl

end C4cb

namespace C4cl

open C4cb

theorem closedBall_subset_uhp {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    closedBall w₀ (3 / 4 * w₀.im) ⊆ {w : ℂ | 0 < w.im} := by
  intro w hw
  rw [mem_closedBall, Complex.dist_eq] at hw
  have h1 : |(w - w₀).im| ≤ ‖w - w₀‖ := Complex.abs_im_le_norm _
  rw [Complex.sub_im] at h1
  have h2 := (abs_le.1 (h1.trans hw)).1
  show 0 < w.im
  linarith

/-- **`hloc` of `C4sf.differentiableOn_smeared` (verbatim conclusion shape)** from joint
holomorphy on (lower, upper) half-planes and a uniform L¹ bound on the circle slices
`|w - w₀| = (3/4) Im w₀` (plus joint a.e.-measurability there). -/
theorem hloc_of_circle {S : Type*} [MeasurableSpace S] {μs : Measure S} [SFinite μs]
    {F : ℂ → ℂ → S → S → ℂ} {g0 g1 : S → ℂ}
    (hFd : ∀ s0 s1, DifferentiableOn ℂ (fun z : ℂ × ℂ => F z.1 z.2 s0 s1)
      {z : ℂ × ℂ | z.1.im < 0 ∧ 0 < z.2.im})
    (hcirc : ∀ (a : ℝ) (w₀ : ℂ), 0 < w₀.im →
      AEStronglyMeasurable (fun p : ℝ × (S × S) =>
          F ((a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) p.1) ((a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) p.1)
            p.2.1 p.2.2 * (g0 p.2.1 * g1 p.2.2))
        ((volume.restrict (Ioc (0:ℝ) (2 * π))).prod (μs.prod μs)) ∧
      ∃ C : ℝ, ∀ θ : ℝ,
        Integrable (fun s : S × S => F ((a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ)
          ((a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ) s.1 s.2 * (g0 s.1 * g1 s.2)) (μs.prod μs) ∧
        ∫ s : S × S, ‖F ((a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ)
          ((a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ) s.1 s.2 * (g0 s.1 * g1 s.2)‖ ∂(μs.prod μs) ≤ C) :
    ∀ (a : ℝ) (w₀ : ℂ), 0 < w₀.im → ∃ bound : S × S → ℝ, Integrable bound (μs.prod μs) ∧
      ∀ s : S × S, ∀ w ∈ ball w₀ (w₀.im / 2),
        ‖F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2)‖ ≤ bound s := by
  intro a w₀ hw₀
  obtain ⟨hm, C, hC⟩ := hcirc a w₀ hw₀
  have hR : 0 < 3 / 4 * w₀.im := by linarith
  have hρR : w₀.im / 2 < 3 / 4 * w₀.im := by linarith
  let G : ℂ → S × S → ℂ := fun w s => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2)
  refine ⟨fun s => (2 * π)⁻¹ * (3 / 4 * w₀.im / (3 / 4 * w₀.im - w₀.im / 2)) *
      ∫ θ in (0:ℝ)..2 * π, ‖G (circleMap w₀ (3 / 4 * w₀.im) θ) s‖, ?_, ?_⟩
  · exact circle_bound_integrable (F := G) _ hm hC
  · intro s w hw
    have hsh : DifferentiableOn ℂ (fun w : ℂ => ((a : ℂ) - w, (a : ℂ) + w)) {w : ℂ | 0 < w.im} :=
      (differentiableOn_id.const_sub (a : ℂ)).prodMk
        ((differentiableOn_const (a : ℂ)).add differentiableOn_id)
    have hmaps : MapsTo (fun w : ℂ => ((a : ℂ) - w, (a : ℂ) + w)) {w : ℂ | 0 < w.im}
        {z : ℂ × ℂ | z.1.im < 0 ∧ 0 < z.2.im} := by
      intro w hw
      have hw' : 0 < w.im := hw
      show ((a : ℂ) - w).im < 0 ∧ 0 < ((a : ℂ) + w).im
      refine ⟨?_, ?_⟩
      · rw [Complex.sub_im, Complex.ofReal_im]; linarith
      · rw [Complex.add_im, Complex.ofReal_im]; linarith
    have hd : DifferentiableOn ℂ (fun w => G w s) (closedBall w₀ (3 / 4 * w₀.im)) :=
      (((hFd s.1 s.2).comp hsh hmaps).mul_const _).mono (closedBall_subset_uhp hw₀)
    exact norm_le_circle_bound (f := fun w => G w s) hR hρR hd hw

end C4cl

end C4cbpart

section C4sf2

namespace C4sf2

open MeasureTheory Metric Filter Set

variable {S : Type*} [MeasurableSpace S]

/-- The integrand cut off to `0` outside the upper half-plane. -/
noncomputable def cutF (F : ℂ → ℂ → S → S → ℂ) : ℂ → ℂ → S → S → ℂ :=
  fun z1 z2 s0 s1 => if 0 < z2.im - z1.im then F z1 z2 s0 s1 else 0

lemma cutF_shift (F : ℂ → ℂ → S → S → ℂ) (a : ℝ) (w : ℂ) (s0 s1 : S) :
    cutF F ((a : ℂ) - w) ((a : ℂ) + w) s0 s1 = if 0 < w.im then F ((a : ℂ) - w) ((a : ℂ) + w) s0 s1 else 0 := by
  unfold cutF
  have h : ((a : ℂ) + w).im - ((a : ℂ) - w).im = 2 * w.im := by
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im]; ring
  rw [h]
  by_cases hw : 0 < w.im
  · rw [if_pos (show (0:ℝ) < 2 * w.im by linarith), if_pos hw]
  · rw [if_neg (show ¬ ((0:ℝ) < 2 * w.im) by linarith), if_neg hw]

lemma cutF_eq_on_LU (F : ℂ → ℂ → S → S → ℂ) {z : ℂ × ℂ} (hz : z ∈ C4sf.LU) (s0 s1 : S) :
    cutF F z.1 z.2 s0 s1 = F z.1 z.2 s0 s1 := by
  unfold cutF
  have h1 : z.1.im < 0 := hz.1
  have h2 : 0 < z.2.im := hz.2
  rw [if_pos (show (0:ℝ) < z.2.im - z.1.im by linarith)]

lemma smeared_cutF (μs : Measure S) (F : ℂ → ℂ → S → S → ℂ) (g0 g1 : S → ℂ) (a : ℝ) {w : ℂ} (hw : 0 < w.im) :
    C4sf.smeared μs (cutF F) g0 g1 a w = C4sf.smeared μs F g0 g1 a w := by
  unfold C4sf.smeared
  congr 1
  funext s
  rw [cutF_shift, if_pos hw]

/-- **`hfm` and `hF` for the cut-off smeared continuation, measurability only on the upper half-plane.** -/
theorem hfm_hF_smeared_uhp (μs : Measure S) [SFinite μs] {F : ℂ → ℂ → S → S → ℂ} {g0 g1 : S → ℂ}
    (hFd : ∀ s0 s1, DifferentiableOn ℂ (fun z : ℂ × ℂ => F z.1 z.2 s0 s1) C4sf.LU)
    (hFm : ∀ (a : ℝ) (w : ℂ), 0 < w.im → AEStronglyMeasurable
      (fun s : S × S => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2)) (μs.prod μs))
    (hloc : ∀ (a : ℝ) (w₀ : ℂ), 0 < w₀.im → ∃ bound : S × S → ℝ, Integrable bound (μs.prod μs) ∧
      ∀ s : S × S, ∀ w ∈ ball w₀ (w₀.im / 2),
        ‖F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2)‖ ≤ bound s)
    (hjoint : ∀ w : ℂ, 0 < w.im → StronglyMeasurable
      (fun p : ℝ × (S × S) => F ((p.1 : ℂ) - w) ((p.1 : ℂ) + w) p.2.1 p.2.2 * (g0 p.2.1 * g1 p.2.2))) :
    StronglyMeasurable (Function.uncurry fun (a : ℝ) (w : ℂ) =>
        {w : ℂ | 0 < w.im}.indicator (C4sf.smeared μs F g0 g1 a) w) ∧
      ∀ a : ℝ, DifferentiableOn ℂ (fun w : ℂ => {w : ℂ | 0 < w.im}.indicator (C4sf.smeared μs F g0 g1 a) w)
        {w : ℂ | 0 < w.im} := by
  -- the old lemma for `cutF F`
  have hFd' : ∀ s0 s1, DifferentiableOn ℂ (fun z : ℂ × ℂ => cutF F z.1 z.2 s0 s1) C4sf.LU :=
    fun s0 s1 => (hFd s0 s1).congr fun z hz => cutF_eq_on_LU F hz s0 s1
  have hFm' : ∀ (a : ℝ) (w : ℂ), AEStronglyMeasurable
      (fun s : S × S => cutF F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2)) (μs.prod μs) := by
    intro a w
    by_cases hw : 0 < w.im
    · simp only [cutF_shift, if_pos hw]
      exact hFm a w hw
    · simp only [cutF_shift, if_neg hw, zero_mul]
      exact aestronglyMeasurable_const
  have hloc' : ∀ (a : ℝ) (w₀ : ℂ), 0 < w₀.im → ∃ bound : S × S → ℝ, Integrable bound (μs.prod μs) ∧
      ∀ s : S × S, ∀ w ∈ ball w₀ (w₀.im / 2),
        ‖cutF F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2)‖ ≤ bound s := by
    intro a w₀ hw₀
    obtain ⟨bound, hbi, hb⟩ := hloc a w₀ hw₀
    refine ⟨bound, hbi, fun s w hw => ?_⟩
    have hwu : 0 < w.im := C4sf.ball_subset_uhp hw₀ (by
      rw [mem_ball] at hw ⊢; linarith)
    rw [cutF_shift, if_pos hwu]
    exact hb s w hw
  have hjoint' : ∀ w : ℂ, StronglyMeasurable
      (fun p : ℝ × (S × S) => cutF F ((p.1 : ℂ) - w) ((p.1 : ℂ) + w) p.2.1 p.2.2 * (g0 p.2.1 * g1 p.2.2)) := by
    intro w
    by_cases hw : 0 < w.im
    · simp only [cutF_shift, if_pos hw]
      exact hjoint w hw
    · simp only [cutF_shift, if_neg hw, zero_mul]
      exact stronglyMeasurable_const
  obtain ⟨h1, h2⟩ := C4sf.hfm_hF_smeared μs hFd' hFm' hloc' hjoint'
  -- the two cut-offs agree
  have hEq : ∀ (a : ℝ) (w : ℂ), {w : ℂ | 0 < w.im}.indicator (C4sf.smeared μs (cutF F) g0 g1 a) w =
      {w : ℂ | 0 < w.im}.indicator (C4sf.smeared μs F g0 g1 a) w := by
    intro a w
    by_cases hw : 0 < w.im
    · have hw' : w ∈ {w : ℂ | 0 < w.im} := hw
      rw [Set.indicator_of_mem hw', Set.indicator_of_mem hw', smeared_cutF μs F g0 g1 a hw]
    · have hw' : w ∉ {w : ℂ | 0 < w.im} := hw
      rw [Set.indicator_of_notMem hw', Set.indicator_of_notMem hw']
  have hfun : (Function.uncurry fun (a : ℝ) (w : ℂ) =>
      {w : ℂ | 0 < w.im}.indicator (C4sf.smeared μs (cutF F) g0 g1 a) w) =
      Function.uncurry fun (a : ℝ) (w : ℂ) => {w : ℂ | 0 < w.im}.indicator (C4sf.smeared μs F g0 g1 a) w := by
    funext p
    exact hEq p.1 p.2
  refine ⟨by rw [← hfun]; exact h1, fun a => ?_⟩
  exact (h2 a).congr fun w _ => (hEq a w).symm

end C4sf2

end C4sf2


namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set
open Real

section C4hcpart
/-! # C4hc (DRAFT, UNCHECKED, Session 118): the L¹ half of `hcirc` (C4cl.hloc_of_circle) from (A)(b)
Paste AFTER section C4sh (needs C4zb.bound_prod) and AFTER the C4cg section (C4cg_circle_geom.lean
minus `import`/`#print`). Mirrors C4sh.hPhi_of_A with the shift `∓ r I` replaced by the circle point
`u = circleMap w₀ (3/4 Im w₀) θ`: radius `R1 + |a| + ‖w₀‖ + 3/4 Im w₀` (R1 ≥ 0 = support radius of the
tests), gap `min (Im w₀ / 2) 1`, constant uniform in `θ`. -/

namespace C4hc

theorem hPhi_circle_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hAb : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (a : ℝ) {w₀ : ℂ} (hw₀ : 0 < w₀.im) {R1 : ℝ} (hR1 : 0 ≤ R1) :
    ∃ Cb : ℝ, ∀ θ : ℝ,
      IntegrableOn (fun s : Space × Space =>
          T.continuation v ![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ,
              (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ]
            (MeasurableEquiv.finTwoArrow.symm s))
        (MeasurableEquiv.finTwoArrow.symm ⁻¹'
          {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R1 + (|a| + (‖w₀‖ + 3 / 4 * w₀.im))})
        ((volume : Measure Space).prod volume) ∧
      ∫ s in MeasurableEquiv.finTwoArrow.symm ⁻¹'
          {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R1 + (|a| + (‖w₀‖ + 3 / 4 * w₀.im))},
          ‖T.continuation v ![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ,
              (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ]
            (MeasurableEquiv.finTwoArrow.symm s)‖ ∂((volume : Measure Space).prod volume) ≤ Cb := by
  obtain ⟨K, N, hKN⟩ := hAb (R1 + (|a| + (‖w₀‖ + 3 / 4 * w₀.im)))
  refine ⟨K * (min (w₀.im / 2) 1) ^ (-N), fun θ => ?_⟩
  obtain ⟨hz0, hgap⟩ := C4cg.circle_side_conditions a hw₀ θ
  have hz : ∀ i, ‖(![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ,
      (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ] : Fin 2 → ℂ) i‖
      ≤ R1 + (|a| + (‖w₀‖ + 3 / 4 * w₀.im)) := fun i => by linarith [hz0 i]
  have hA := hKN _ (C4cg.gap_pos hw₀) (min_le_right _ _) _ hz hgap
  exact C4zb.bound_prod (volume : Measure Space) (fun s => T.continuation v _ s) _ hA

end C4hc
end C4hcpart

section C4hqpart
/-! # C4hm2 + C4hq (DRAFT, UNCHECKED, Session 118): the full `hcirc` of C4cl.hloc_of_circle from
`analytic`, (A)(a), (A)(b), for `F z0 z1 s0 s1 := T.continuation v ![z0, z1] (finTwoArrow.symm (s0, s1))`.
Paste AFTER: C4sh, C4si (box_closed), C4cg section, C4hc section (C4hc_section.lean), C4cw section, C4cb/C4cl. -/

namespace C4hm2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex

theorem circle_mem_tube (a : ℝ) {w₀ : ℂ} (hw₀ : 0 < w₀.im) (θ : ℝ) :
    (![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ, (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ] : Fin 2 → ℂ)
      ∈ Hierarchy.orderedTube 2 := by
  show StrictMono fun i : Fin 2 => ((![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ,
    (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ] : Fin 2 → ℂ) i).im
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  show ((a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ).im < ((a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ).im
  have h := C4cg.im_circle_ge hw₀ θ
  rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im]
  linarith

theorem circle_continuous (a : ℝ) (w₀ : ℂ) (R : ℝ) :
    Continuous fun θ : ℝ => (![(a : ℂ) - circleMap w₀ R θ, (a : ℂ) + circleMap w₀ R θ] : Fin 2 → ℂ) := by
  refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · first
      | (show Continuous fun θ : ℝ => (a : ℂ) - circleMap w₀ R θ
         exact continuous_const.sub (continuous_circleMap w₀ R))
      | (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
         exact continuous_const.sub (continuous_circleMap w₀ R))
      | fun_prop
  · first
      | (show Continuous fun θ : ℝ => (a : ℂ) + circleMap w₀ R θ
         exact continuous_const.add (continuous_circleMap w₀ R))
      | (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
         exact continuous_const.add (continuous_circleMap w₀ R))
      | fun_prop

/-- Measurability half of `hcirc` (Carathéodory, as C4zm / C4sh.hm_of_A). -/
theorem hm_circle_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    (a : ℝ) {w₀ : ℂ} (hw₀ : 0 < w₀.im) (g0 g1 : Space → ℂ) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    AEStronglyMeasurable (fun p : ℝ × (Space × Space) =>
        T.continuation v ![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) p.1, (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) p.1]
            (MeasurableEquiv.finTwoArrow.symm (p.2.1, p.2.2)) * (g0 p.2.1 * g1 p.2.2))
      ((volume.restrict (Ioc (0:ℝ) (2 * π))).prod ((volume : Measure Space).prod volume)) := by
  have hc : ∀ s : Space × Space, Continuous fun θ : ℝ =>
      T.continuation v ![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ, (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ]
        (MeasurableEquiv.finTwoArrow.symm s) := fun s =>
    (hana (MeasurableEquiv.finTwoArrow.symm s)).continuousOn.comp_continuous (circle_continuous a w₀ _)
      (circle_mem_tube a hw₀)
  have hmeas : ∀ θ : ℝ, Measurable fun s : Space × Space =>
      T.continuation v ![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ, (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ]
        (MeasurableEquiv.finTwoArrow.symm s) := fun θ =>
    (hAa _ (circle_mem_tube a hw₀ θ)).comp MeasurableEquiv.finTwoArrow.symm.measurable
  have hu := measurable_uncurry_of_continuous_of_measurable hc hmeas
  exact (hu.mul ((hg0.comp (measurable_fst.comp measurable_snd)).mul
    (hg1.comp (measurable_snd.comp measurable_snd)))).aestronglyMeasurable

end C4hm2

namespace C4hq

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex

/-- **`hcirc` of C4cl.hloc_of_circle, verbatim shape**, for tests `g0 ⊗ g1` bounded by `Cg` and supported in
the `R1`-box. -/
theorem hcirc_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    (hAb : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (g0 g1 : Space → ℂ) (hg0 : Measurable g0) (hg1 : Measurable g1) {R1 Cg : ℝ} (hR1 : 0 ≤ R1) (hCg : 0 ≤ Cg)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s : Space × Space, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R1} →
      g0 s.1 * g1 s.2 = 0) :
    ∀ (a : ℝ) (w₀ : ℂ), 0 < w₀.im →
      AEStronglyMeasurable (fun p : ℝ × (Space × Space) =>
          T.continuation v ![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) p.1, (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) p.1]
              (MeasurableEquiv.finTwoArrow.symm (p.2.1, p.2.2)) * (g0 p.2.1 * g1 p.2.2))
        ((volume.restrict (Ioc (0:ℝ) (2 * π))).prod ((volume : Measure Space).prod volume)) ∧
      ∃ Cc : ℝ, ∀ θ : ℝ,
        Integrable (fun s : Space × Space =>
          T.continuation v ![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ, (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ]
              (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2))
          ((volume : Measure Space).prod volume) ∧
        ∫ s : Space × Space, ‖T.continuation v
            ![(a : ℂ) - circleMap w₀ (3 / 4 * w₀.im) θ, (a : ℂ) + circleMap w₀ (3 / 4 * w₀.im) θ]
              (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)‖
          ∂((volume : Measure Space).prod volume) ≤ Cc := by
  intro a w₀ hw₀
  refine ⟨C4hm2.hm_circle_of_A T v hana hAa a hw₀ g0 g1 hg0 hg1, ?_⟩
  obtain ⟨Cb, hCb⟩ := C4hc.hPhi_circle_of_A T v hAb a hw₀ hR1
  refine ⟨Cg * Cb, fun θ => ?_⟩
  have hB : MeasurableSet (MeasurableEquiv.finTwoArrow.symm ⁻¹'
      {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R1 + (|a| + (‖w₀‖ + 3 / 4 * w₀.im))}) :=
    (C4si.box_closed _).measurableSet.preimage MeasurableEquiv.finTwoArrow.symm.measurable
  have hpos : 0 ≤ |a| + (‖w₀‖ + 3 / 4 * w₀.im) := by
    have := abs_nonneg a; have := norm_nonneg w₀; linarith
  have hgB' : ∀ s : Space × Space, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹'
      {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R1 + (|a| + (‖w₀‖ + 3 / 4 * w₀.im))} → g0 s.1 * g1 s.2 = 0 := by
    intro s hs
    refine hgB s fun hs1 => hs ?_
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hs1 ⊢
    intro i
    linarith [hs1 i]
  exact C4cw.weighted_bound _ _ (fun s : Space × Space => g0 s.1 * g1 s.2) hB hCg hg hgB'
    ((hg0.comp measurable_fst).mul (hg1.comp measurable_snd)).aestronglyMeasurable (hCb θ)

end C4hq
end C4hqpart

section C4hrpart
/-! # C4hr: C4sf's `hloc` for the n = 2 continuation from (A)

`hFd_of_analytic`: joint holomorphy of `(z0, z1) ↦ F z0 z1 s0 s1` on `{Im z0 < 0 < Im z1}` from holomorphy of the
continuation on the ordered tube. `hloc_of_A`: C4cl.hloc_of_circle applied with `hcirc` from C4hq.hcirc_of_A. -/

namespace C4hr

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Metric

theorem pair_differentiable : Differentiable ℂ (fun z : ℂ × ℂ => (![z.1, z.2] : Fin 2 → ℂ)) := by
  refine differentiable_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · first
      | exact differentiable_fst
      | simpa using (differentiable_fst : Differentiable ℂ (Prod.fst : ℂ × ℂ → ℂ))
  · first
      | exact differentiable_snd
      | simpa using (differentiable_snd : Differentiable ℂ (Prod.snd : ℂ × ℂ → ℂ))

/-- Joint holomorphy on (lower, upper) half-planes, the `hFd` of `C4cl.hloc_of_circle`. -/
theorem hFd_of_analytic {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2)) :
    ∀ s0 s1 : Space, DifferentiableOn ℂ (fun z : ℂ × ℂ =>
        T.continuation v ![z.1, z.2] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
      {z : ℂ × ℂ | z.1.im < 0 ∧ 0 < z.2.im} := by
  intro s0 s1
  refine (hana (MeasurableEquiv.finTwoArrow.symm (s0, s1))).comp pair_differentiable.differentiableOn ?_
  intro z hz
  show StrictMono fun i : Fin 2 => ((![z.1, z.2] : Fin 2 → ℂ) i).im
  first
    | (rw [Fin.strictMono_iff_lt_succ]
       intro i
       fin_cases i
       show z.1.im < z.2.im
       linarith [hz.1, hz.2])
    | (intro i j hij
       fin_cases i <;> fin_cases j <;>
         first
           | exact absurd hij (by decide)
           | (show z.1.im < z.2.im
              linarith [hz.1, hz.2]))

/-- **`hloc` for the n = 2 continuation** (the conclusion shape of `C4cl.hloc_of_circle`) from `analytic`, (A)(a),
(A)(b), for tests `g0 ⊗ g1` bounded by `Cg` and supported in the `R1`-box. -/
theorem hloc_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    (hAb : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (g0 g1 : Space → ℂ) (hg0 : Measurable g0) (hg1 : Measurable g1) {R1 Cg : ℝ} (hR1 : 0 ≤ R1) (hCg : 0 ≤ Cg)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s : Space × Space, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R1} →
      g0 s.1 * g1 s.2 = 0) :
    ∀ (a : ℝ) (w₀ : ℂ), 0 < w₀.im → ∃ bound : Space × Space → ℝ,
      Integrable bound ((volume : Measure Space).prod volume) ∧
      ∀ s : Space × Space, ∀ w ∈ ball w₀ (w₀.im / 2),
        ‖T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (s.1, s.2))
          * (g0 s.1 * g1 s.2)‖ ≤ bound s :=
  C4cl.hloc_of_circle (μs := (volume : Measure Space))
    (F := fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
    (hFd_of_analytic T v hana) (C4hq.hcirc_of_A T v hana hAa hAb g0 g1 hg0 hg1 hR1 hCg hg hgB)

end C4hr
end C4hrpart

section C4hspart
/-! # C4hs: `hFm`, `hjoint` and the conclusion of `C4sf2.hfm_hF_smeared_uhp` for the n = 2 continuation

For `w` in the upper half-plane the points `a - w`, `a + w` lie in the ordered tube. There the continuation is
holomorphic (so continuous in the centre `a`) and measurable in the spatial arguments ((A)(a)), hence jointly
measurable (Carathéodory). Together with `C4hr` this gives every hypothesis of `C4sf2.hfm_hF_smeared_uhp`. -/

namespace C4hs

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Metric

theorem shift_mem_tube (a : ℝ) {w : ℂ} (hw : 0 < w.im) :
    (![(a : ℂ) - w, (a : ℂ) + w] : Fin 2 → ℂ) ∈ Hierarchy.orderedTube 2 := by
  show StrictMono fun i : Fin 2 => ((![(a : ℂ) - w, (a : ℂ) + w] : Fin 2 → ℂ) i).im
  have h : ((a : ℂ) - w).im < ((a : ℂ) + w).im := by
    rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im]
    linarith
  first
    | (rw [Fin.strictMono_iff_lt_succ]
       intro i
       fin_cases i
       exact h)
    | (intro i j hij
       fin_cases i <;> fin_cases j <;>
         first
           | exact absurd hij (by decide)
           | exact h)

theorem shift_continuous (w : ℂ) :
    Continuous fun a : ℝ => (![(a : ℂ) - w, (a : ℂ) + w] : Fin 2 → ℂ) := by
  refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · first
      | (show Continuous fun a : ℝ => (a : ℂ) - w
         exact Complex.continuous_ofReal.sub continuous_const)
      | fun_prop
  · first
      | (show Continuous fun a : ℝ => (a : ℂ) + w
         exact Complex.continuous_ofReal.add continuous_const)
      | fun_prop

/-- **`hjoint` (upper half-plane form) for the n = 2 continuation**, from `analytic` and (A)(a). -/
theorem hjoint_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    (g0 g1 : Space → ℂ) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    ∀ w : ℂ, 0 < w.im → StronglyMeasurable (fun p : ℝ × (Space × Space) =>
      T.continuation v ![(p.1 : ℂ) - w, (p.1 : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (p.2.1, p.2.2))
        * (g0 p.2.1 * g1 p.2.2)) := by
  intro w hw
  have hc : ∀ s : Space × Space, Continuous fun a : ℝ =>
      T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm s) := fun s =>
    (hana (MeasurableEquiv.finTwoArrow.symm s)).continuousOn.comp_continuous (shift_continuous w)
      (fun a => shift_mem_tube a hw)
  have hmeas : ∀ a : ℝ, Measurable fun s : Space × Space =>
      T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm s) := fun a =>
    (hAa _ (shift_mem_tube a hw)).comp MeasurableEquiv.finTwoArrow.symm.measurable
  have hu := measurable_uncurry_of_continuous_of_measurable hc hmeas
  exact (hu.mul ((hg0.comp (measurable_fst.comp measurable_snd)).mul
    (hg1.comp (measurable_snd.comp measurable_snd)))).stronglyMeasurable

/-- **`hFm` (upper half-plane form) for the n = 2 continuation**, from (A)(a). -/
theorem hFm_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    (g0 g1 : Space → ℂ) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    ∀ (a : ℝ) (w : ℂ), 0 < w.im → AEStronglyMeasurable (fun s : Space × Space =>
      T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (s.1, s.2))
        * (g0 s.1 * g1 s.2)) ((volume : Measure Space).prod volume) := by
  intro a w hw
  have hm : Measurable fun s : Space × Space =>
      T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm s) :=
    (hAa _ (shift_mem_tube a hw)).comp MeasurableEquiv.finTwoArrow.symm.measurable
  exact (hm.mul ((hg0.comp measurable_fst).mul (hg1.comp measurable_snd))).aestronglyMeasurable

/-- **`hfm` and `hF` of the strip lemma for the smeared n = 2 continuation**, from `analytic`, (A)(a), (A)(b), for
tests `g0 ⊗ g1` bounded by `Cg` and supported in the `R1`-box. -/
theorem hfm_hF_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    (hAb : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (g0 g1 : Space → ℂ) (hg0 : Measurable g0) (hg1 : Measurable g1) {R1 Cg : ℝ} (hR1 : 0 ≤ R1) (hCg : 0 ≤ Cg)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s : Space × Space, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R1} →
      g0 s.1 * g1 s.2 = 0) :
    StronglyMeasurable (Function.uncurry fun (a : ℝ) (w : ℂ) => {w : ℂ | 0 < w.im}.indicator
        (C4sf.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a) w) ∧
      ∀ a : ℝ, DifferentiableOn ℂ (fun w : ℂ => {w : ℂ | 0 < w.im}.indicator
        (C4sf.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a) w)
        {w : ℂ | 0 < w.im} :=
  C4sf2.hfm_hF_smeared_uhp (μs := (volume : Measure Space))
    (F := fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
    (C4hr.hFd_of_analytic T v hana) (hFm_of_A T v hAa g0 g1 hg0 hg1)
    (C4hr.hloc_of_A T v hana hAa hAb g0 g1 hg0 hg1 hR1 hCg hg hgB) (hjoint_of_A T v hana hAa g0 g1 hg0 hg1)

end C4hs
end C4hspart


end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12



#print axioms C4sg.ae_strip_zero_of_tensor_cut
#print axioms C4cg.circle_side_conditions
#print axioms C4cb.norm_le_circle_bound
#print axioms C4cl.hloc_of_circle
#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4hm2.hm_circle_of_A
#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4hr.hFd_of_analytic
#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4hs.shift_mem_tube
#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4hs.hFm_of_A
#print axioms C4sf2.hfm_hF_smeared_uhp

-- ===== C4sd + C4hl (verbatim from C4hl/scratch/C4hl_hlim.lean, accepted run 50659753421, minus import) =====

/-!
# C4hl (with C4sd copied verbatim): C4sg `hlim` from the c4px difference limit (camp 3, pure Mathlib)

Step 2 of the C4pv plan (C4sg's `hlim` for `f := smeared (F_T - F_T')`).
`smeared` is a verbatim copy of `C4zf.smeared` / `C4sf.smeared` (same body, `rfl`-equal when merged).
* `integrable_of_box`: if `F(a-w)(a+w)` is integrable on a measurable box `Bx` in `S × S`, and the product test
  `g0 ⊗ g1` is a.e.-strongly measurable, bounded and vanishes off `Bx`, then the smeared integrand is integrable.
  (This is the shape `C4sh.hPhi_of_A` delivers, with `Bx = finTwoArrow.symm ⁻¹' box`.)
* `smeared_sub`: under integrability of both integrands, `smeared (F - F') = smeared F - smeared F'`.
* `smeared_sub_of_box`: both combined.
-/

namespace C4sd

open MeasureTheory Set

variable {S : Type*} [MeasurableSpace S]

/-- Verbatim copy of `C4zf.smeared`. -/
noncomputable def smeared (μs : Measure S) (F : ℂ → ℂ → S → S → ℂ) (g0 g1 : S → ℂ) (a : ℝ) (w : ℂ) : ℂ :=
  ∫ s : S × S, F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2) ∂(μs.prod μs)

/-- The smeared integrand is integrable when `F` is integrable on a measurable box carrying the test. -/
theorem integrable_of_box (μs : Measure S) (F : ℂ → ℂ → S → S → ℂ) (g0 g1 : S → ℂ) (a : ℝ) (w : ℂ)
    {Bx : Set (S × S)} (hB : MeasurableSet Bx)
    (hF : IntegrableOn (fun s : S × S => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2) Bx (μs.prod μs))
    (hG : AEStronglyMeasurable (fun s : S × S => g0 s.1 * g1 s.2) (μs.prod μs))
    {C : ℝ} (hC : ∀ s : S × S, ‖g0 s.1 * g1 s.2‖ ≤ C)
    (hsupp : ∀ s : S × S, s ∉ Bx → g0 s.1 * g1 s.2 = 0) :
    Integrable (fun s : S × S => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2))
      (μs.prod μs) := by
  have h1 : Integrable (Bx.indicator fun s : S × S => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2)
      (μs.prod μs) := (integrable_indicator_iff hB).2 hF
  have h2 := h1.bdd_mul hG (Filter.Eventually.of_forall hC)
  refine h2.congr (Filter.Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ Bx
  · simp only [indicator_of_mem hs]
    ring
  · simp only [indicator_of_notMem hs, hsupp s hs, mul_zero, zero_mul]

/-- Smeared of a difference is the difference of the smeared integrals. -/
theorem smeared_sub (μs : Measure S) (F F' : ℂ → ℂ → S → S → ℂ) (g0 g1 : S → ℂ) (a : ℝ) (w : ℂ)
    (hF : Integrable (fun s : S × S => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2))
      (μs.prod μs))
    (hF' : Integrable (fun s : S × S => F' ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2 * (g0 s.1 * g1 s.2))
      (μs.prod μs)) :
    smeared μs (fun z0 z1 s0 s1 => F z0 z1 s0 s1 - F' z0 z1 s0 s1) g0 g1 a w
      = smeared μs F g0 g1 a w - smeared μs F' g0 g1 a w := by
  unfold smeared
  rw [← integral_sub hF hF']
  congr 1
  funext s
  ring

/-- Both combined: the box form `C4sh.hPhi_of_A` supplies for each of the two continuations. -/
theorem smeared_sub_of_box (μs : Measure S) (F F' : ℂ → ℂ → S → S → ℂ) (g0 g1 : S → ℂ) (a : ℝ) (w : ℂ)
    {Bx : Set (S × S)} (hB : MeasurableSet Bx)
    (hF : IntegrableOn (fun s : S × S => F ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2) Bx (μs.prod μs))
    (hF' : IntegrableOn (fun s : S × S => F' ((a : ℂ) - w) ((a : ℂ) + w) s.1 s.2) Bx (μs.prod μs))
    (hG : AEStronglyMeasurable (fun s : S × S => g0 s.1 * g1 s.2) (μs.prod μs))
    {C : ℝ} (hC : ∀ s : S × S, ‖g0 s.1 * g1 s.2‖ ≤ C)
    (hsupp : ∀ s : S × S, s ∉ Bx → g0 s.1 * g1 s.2 = 0) :
    smeared μs (fun z0 z1 s0 s1 => F z0 z1 s0 s1 - F' z0 z1 s0 s1) g0 g1 a w
      = smeared μs F g0 g1 a w - smeared μs F' g0 g1 a w :=
  smeared_sub μs F F' g0 g1 a w (integrable_of_box μs F g0 g1 a w hB hF hG hC hsupp)
    (integrable_of_box μs F' g0 g1 a w hB hF' hG hC hsupp)

/-- Real-valued time tests as complex factors: `((t0 τ0 * t1 τ1 : ℝ) : ℂ) = (t0 τ0 : ℂ) * (t1 τ1 : ℂ)`. -/
theorem ofReal_test_mul (t0 t1 : ℝ → ℝ) (q : ℝ × ℝ) :
    (((t0 q.1 * t1 q.2 : ℝ)) : ℂ) = (t0 q.1 : ℂ) * (t1 q.2 : ℂ) := by
  push_cast
  rfl

end C4sd

/-!
# C4hl: C4sg's `hlim` from the c4px-shaped difference limit (camp 3, pure Mathlib)

Turns the conclusion shape of `c4px_smeared_diff_tendsto` (time-ordered difference of the two spatially smeared
continuations, complex time tests `↑t0 τ0 * ↑t1 τ1`, heights `τ0 - r I`, `τ1 + r I`) into the `hlim` hypothesis
shape of `C4sg.ae_strip_zero_of_tensor_cut` for `f := C4sd.smeared μs (F - F') g0 g1` (centre/relative
coordinates, real tests cast to `ℂ`). Integrability is needed only where `t0 τ0 * t1 τ1 ≠ 0`.
-/

namespace C4hl

open MeasureTheory Set Filter Topology Complex

variable {S : Type*} [MeasurableSpace S]

lemma coord_sub (q : ℝ × ℝ) (y : ℝ) :
    ((((q.1 + q.2) / 2 : ℝ)) : ℂ) - ((((q.2 - q.1) / 2 : ℝ) : ℂ) + (y : ℂ) * I) = (q.1 : ℂ) - (y : ℂ) * I := by
  push_cast; ring

lemma coord_add (q : ℝ × ℝ) (y : ℝ) :
    ((((q.1 + q.2) / 2 : ℝ)) : ℂ) + ((((q.2 - q.1) / 2 : ℝ) : ℂ) + (y : ℂ) * I) = (q.2 : ℂ) + (y : ℂ) * I := by
  push_cast; ring

theorem hlim_of_diff (μs : Measure S) (F F' : ℂ → ℂ → S → S → ℂ) (g0 g1 : S → ℂ) (t0 t1 : ℝ → ℝ)
    (hI : ∀ y : ℝ, 0 < y → ∀ q : ℝ × ℝ, t0 q.1 * t1 q.2 ≠ 0 →
      Integrable (fun s : S × S => F ((q.1 : ℂ) - (y : ℂ) * I) ((q.2 : ℂ) + (y : ℂ) * I) s.1 s.2
        * (g0 s.1 * g1 s.2)) (μs.prod μs))
    (hI' : ∀ y : ℝ, 0 < y → ∀ q : ℝ × ℝ, t0 q.1 * t1 q.2 ≠ 0 →
      Integrable (fun s : S × S => F' ((q.1 : ℂ) - (y : ℂ) * I) ((q.2 : ℂ) + (y : ℂ) * I) s.1 s.2
        * (g0 s.1 * g1 s.2)) (μs.prod μs))
    (hdiff : Tendsto (fun r : ℝ => ∫ q : ℝ × ℝ,
        ((∫ s : S × S, F ((q.1 : ℂ) - (r : ℂ) * I) ((q.2 : ℂ) + (r : ℂ) * I) s.1 s.2 * (g0 s.1 * g1 s.2)
            ∂(μs.prod μs)) -
          ∫ s : S × S, F' ((q.1 : ℂ) - (r : ℂ) * I) ((q.2 : ℂ) + (r : ℂ) * I) s.1 s.2 * (g0 s.1 * g1 s.2)
            ∂(μs.prod μs)) * ((t0 q.1 : ℂ) * (t1 q.2 : ℂ))
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ,
        C4sd.smeared μs (fun z0 z1 s0 s1 => F z0 z1 s0 s1 - F' z0 z1 s0 s1) g0 g1
          ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I) * ((t0 q.1 * t1 q.2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  refine hdiff.congr' (eventually_nhdsWithin_of_forall fun y hy => ?_)
  have hy' : (0 : ℝ) < y := hy
  first
    | (show _ = ∫ q : ℝ × ℝ, _ ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
       exact integral_congr_ae (Eventually.of_forall fun q => by
        by_cases ht : t0 q.1 * t1 q.2 = 0
        · simp only
          rw [← Complex.ofReal_mul, ht, Complex.ofReal_zero, mul_zero, mul_zero]
        · simp only
          rw [C4sd.smeared_sub μs F F' g0 g1 _ _
              (by rw [coord_sub, coord_add]; exact hI y hy' q ht)
              (by rw [coord_sub, coord_add]; exact hI' y hy' q ht)]
          unfold C4sd.smeared
          rw [coord_sub, coord_add, Complex.ofReal_mul]))
    | (congr 1
       funext q
       by_cases ht : t0 q.1 * t1 q.2 = 0
       · rw [← Complex.ofReal_mul, ht, Complex.ofReal_zero, mul_zero, mul_zero]
       · rw [C4sd.smeared_sub μs F F' g0 g1 _ _
              (by rw [coord_sub, coord_add]; exact hI y hy' q ht)
              (by rw [coord_sub, coord_add]; exact hI' y hy' q ht)]
         unfold C4sd.smeared
         rw [coord_sub, coord_add, Complex.ofReal_mul])

end C4hl

-- ===== C4tp (verbatim from C4tp/check2, accepted run 50659750246, minus import) =====

/-!
# C4tp: product tests `p ↦ t(p.1) * g(p.2)` on `ℝ × E` are smooth with compact support (camp 3, pure Mathlib)

Step 4 of the C4pv plan: discharges the hypotheses `h0 hc0 h1 hc1` of `c4pv_product_boundary_diff` /
`c4px_smeared_diff_tendsto` (ContDiff + HasCompactSupport of `fun p : ℝ × Space => t p.1 * g p.2`)
from a real time test in the `factorClass` form (smooth, zero off some `Icc (-R) R`) and a spatial
`C_c^∞` test `g`. `E` is any finite-dimensional real normed space (`Space` in the statement).
-/

namespace C4tp

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_prod_test {t : ℝ → ℂ} {g : E → ℂ} (ht : ContDiff ℝ ∞ t) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ × E => t p.1 * g p.2) :=
  (ht.comp contDiff_fst).mul (hg.comp contDiff_snd)

theorem hasCompactSupport_prod_test {t : ℝ → ℂ} {g : E → ℂ} (ht : HasCompactSupport t)
    (hg : HasCompactSupport g) : HasCompactSupport (fun p : ℝ × E => t p.1 * g p.2) := by
  refine HasCompactSupport.intro (ht.isCompact.prod hg.isCompact) fun p hp => ?_
  rw [mem_prod, not_and_or] at hp
  rcases hp with h | h
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

/-- A real `factorClass`-type test, viewed as a complex function, is smooth. -/
theorem contDiff_ofReal_test {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun x => (t x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp ht

/-- A real test vanishing off `Icc (-R) R`, viewed as a complex function, has compact support. -/
theorem hasCompactSupport_ofReal_test {t : ℝ → ℝ} {R : ℝ} (hR : ∀ x, x ∉ Icc (-R) R → t x = 0) :
    HasCompactSupport (fun x => (t x : ℂ)) :=
  HasCompactSupport.intro isCompact_Icc fun x hx => by rw [hR x hx, Complex.ofReal_zero]

set_option maxHeartbeats 1000000 in
/-- Packaged: `factorClass`-form time test ⊗ spatial `C_c^∞` test. -/
theorem prod_test_of_factorClass {t : ℝ → ℝ}
    (ht : ContDiff ℝ ∞ t ∧ ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t x = 0)
    {g : E → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun p : ℝ × E => (t p.1 : ℂ) * g p.2) ∧
      HasCompactSupport (fun p : ℝ × E => (t p.1 : ℂ) * g p.2) := by
  obtain ⟨hs, R, hR⟩ := ht
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => (t x : ℂ)) := contDiff_ofReal_test hs
  have h2 : HasCompactSupport (fun x : ℝ => (t x : ℂ)) := hasCompactSupport_ofReal_test hR
  exact And.intro (contDiff_prod_test (E := E) (t := fun x : ℝ => (t x : ℂ)) h1 hg)
    (hasCompactSupport_prod_test (E := E) (t := fun x : ℝ => (t x : ℂ)) h2 hgc)

end C4tp

/-! ### C4hi: C4sg's `hint` and `hlim` for the smeared difference of two continuations (camp 3)

Instantiates `C4hl.hlim_of_diff` with `c4px_smeared_diff_tendsto`, and `c4px_integrable_tau` through
`C4sd.smeared_sub`, for real time tests `t0 t1 ∈ C4e13.factorClass` and spatial `C_c^∞` tests `g0 g1`
(bounded by `Cg`, product supported in the box of radius `Rg`). Common radius `R0 := max (max R0' R1') Rg`.
Integrability where `t0 q.1 * t1 q.2 ≠ 0` comes from (A)(b) via `C4sh.hPhi_of_A`. No new definitions.
Paste AFTER: C4sh, C4si, C4pl, C4pm, C4pt..C4py (R12 namespace) and the root sections C4sd, C4tp, C4hl, C4e13. -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
namespace C4hi
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open scoped ContDiff

/-- `hI` of `C4hl.hlim_of_diff` for one continuation, from (A)(b). -/
theorem hI_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hAb : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (R0 : ℝ) (t0 t1 : ℝ → ℝ) (g0 g1 : Space → ℂ) {Cg : ℝ}
    (htK : ∀ q : ℝ × ℝ, q ∉ Icc (-R0) R0 ×ˢ Icc (-R0) R0 → t0 q.1 * t1 q.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0} →
      g0 s.1 * g1 s.2 = 0)
    (hg0 : Measurable g0) (hg1 : Measurable g1) :
    ∀ y : ℝ, 0 < y → ∀ q : ℝ × ℝ, t0 q.1 * t1 q.2 ≠ 0 →
      Integrable (fun s : Space × Space =>
        T.continuation v ![(q.1 : ℂ) - (y : ℂ) * I, (q.2 : ℂ) + (y : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2))
        ((volume : Measure Space).prod volume) := by
  intro y hy q hq
  have hqm : q ∈ Icc (-R0) R0 ×ˢ Icc (-R0) R0 := by
    by_contra h
    exact hq (htK q h)
  obtain ⟨Cb, hCb⟩ := C4sh.hPhi_of_A T v hAb hy R0
  have hB : MeasurableSet
      (MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + y}) :=
    (C4si.box_closed _).measurableSet.preimage MeasurableEquiv.finTwoArrow.symm.measurable
  have h1 := (integrable_indicator_iff hB).2 (hCb q hqm).1
  have hG : AEStronglyMeasurable (fun s : Space × Space => g0 s.1 * g1 s.2)
      ((volume : Measure Space).prod volume) :=
    ((hg0.comp measurable_fst).mul (hg1.comp measurable_snd)).aestronglyMeasurable
  have h2 := h1.bdd_mul hG (Filter.Eventually.of_forall hg)
  refine h2.congr (Filter.Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + y}
  · simp only [indicator_of_mem hs]
    ring
  · have hs0 : g0 s.1 * g1 s.2 = 0 := by
      refine hgB s (fun hm => hs ?_)
      simp only [Set.mem_preimage, Set.mem_setOf_eq] at hm ⊢
      intro i
      linarith [hm i]
    simp only [indicator_of_notMem hs, hs0, mul_zero, zero_mul]

/-- A continuous real function vanishing off `Icc (-R) R` is bounded. -/
theorem bound_of_support (t : ℝ → ℝ) (R : ℝ) (hc : Continuous t) (hR : ∀ x, x ∉ Icc (-R) R → t x = 0) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ x, ‖t x‖ ≤ Cb := by
  obtain ⟨Cb, hCb⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max Cb 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · exact (hCb x hx).trans (le_max_left _ _)
  · rw [hR x hx, norm_zero]
    exact le_max_right _ _

/-- Common data for factorClass time tests: one radius `R0` for time and space, the bounds and supports
in the form `c4px_*` wants (complex tests `fun x => (t x : ℂ)`). -/
theorem data_of_factorClass {t0 t1 : ℝ → ℝ} (ht0 : t0 ∈ C4e13.factorClass) (ht1 : t1 ∈ C4e13.factorClass)
    (g0 g1 : Space → ℂ) (Rg : ℝ)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
      g0 s.1 * g1 s.2 = 0) :
    ∃ R0 Ct : ℝ, 0 ≤ Ct ∧
      (∀ τ : ℝ × ℝ, ‖(fun x => (t0 x : ℂ)) τ.1 * (fun x => (t1 x : ℂ)) τ.2‖ ≤ Ct) ∧
      (∀ τ, τ ∉ Icc (-R0) R0 ×ˢ Icc (-R0) R0 → (fun x => (t0 x : ℂ)) τ.1 * (fun x => (t1 x : ℂ)) τ.2 = 0) ∧
      (∀ q : ℝ × ℝ, q ∉ Icc (-R0) R0 ×ˢ Icc (-R0) R0 → t0 q.1 * t1 q.2 = 0) ∧
      (∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0} →
        g0 s.1 * g1 s.2 = 0) ∧
      Measurable (fun x => (t0 x : ℂ)) ∧ Measurable (fun x => (t1 x : ℂ)) := by
  obtain ⟨ht0s, R0', hR0'⟩ := ht0
  obtain ⟨ht1s, R1', hR1'⟩ := ht1
  have hR0a : R0' ≤ max (max R0' R1') Rg := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR0b : R1' ≤ max (max R0' R1') Rg := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR0g : Rg ≤ max (max R0' R1') Rg := le_max_right _ _
  obtain ⟨C0, hC0p, hC0⟩ := bound_of_support t0 R0' ht0s.continuous hR0'
  obtain ⟨C1, hC1p, hC1⟩ := bound_of_support t1 R1' ht1s.continuous hR1'
  have htK : ∀ q : ℝ × ℝ, q ∉ Icc (-(max (max R0' R1') Rg)) (max (max R0' R1') Rg) ×ˢ
      Icc (-(max (max R0' R1') Rg)) (max (max R0' R1') Rg) → t0 q.1 * t1 q.2 = 0 := by
    intro q hq
    rw [Set.mem_prod, not_and_or] at hq
    rcases hq with hq | hq
    · rw [hR0' q.1 (fun hm => hq (Icc_subset_Icc (neg_le_neg hR0a) hR0a hm)), zero_mul]
    · rw [hR1' q.2 (fun hm => hq (Icc_subset_Icc (neg_le_neg hR0b) hR0b hm)), mul_zero]
  refine ⟨max (max R0' R1') Rg, C0 * C1, mul_nonneg hC0p hC1p, ?_, ?_, htK, ?_, ?_, ?_⟩
  · intro τ
    show ‖(t0 τ.1 : ℂ) * (t1 τ.2 : ℂ)‖ ≤ C0 * C1
    rw [norm_mul, Complex.norm_real, Complex.norm_real]
    exact mul_le_mul (hC0 τ.1) (hC1 τ.2) (norm_nonneg _) hC0p
  · intro τ hτ
    show (t0 τ.1 : ℂ) * (t1 τ.2 : ℂ) = 0
    rw [← Complex.ofReal_mul, htK τ hτ, Complex.ofReal_zero]
  · intro s hs
    refine hgB s (fun hm => hs ?_)
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hm ⊢
    intro i
    linarith [hm i]
  · exact (Complex.continuous_ofReal.comp ht0s.continuous).measurable
  · exact (Complex.continuous_ofReal.comp ht1s.continuous).measurable

/-- C4sg's `hlim` for `f := smeared (F_T − F_T')`, all factorClass time tests. -/
theorem hlim_of_A {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} {order' : ℕ → ℕ} (T' : Hierarchy C') (hP' : T'.Properties order')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (g0 g1 : Space → ℂ) (hg0s : ContDiff ℝ ∞ g0) (hg0c : HasCompactSupport g0)
    (hg1s : ContDiff ℝ ∞ g1) (hg1c : HasCompactSupport g1)
    {Rg Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
      g0 s.1 * g1 s.2 = 0)
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    ∀ t0 ∈ C4e13.factorClass, ∀ t1 ∈ C4e13.factorClass,
      Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ,
        C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1
          ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I) * ((t0 q.1 * t1 q.2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  intro t0 ht0 t1 ht1
  obtain ⟨R0, Ct, hCt, ht, htKc, htK, hgB0, m0, m1⟩ := data_of_factorClass ht0 ht1 g0 g1 Rg hgB
  have p0 := C4tp.prod_test_of_factorClass ht0 hg0s hg0c
  have p1 := C4tp.prod_test_of_factorClass ht1 hg1s hg1c
  have hg0m : Measurable g0 := hg0s.continuous.measurable
  have hg1m : Measurable g1 := hg1s.continuous.measurable
  have hdiff := c4px_smeared_diff_tendsto T hP T' hP' hA hA' v v' R0 (fun x => (t0 x : ℂ))
    (fun x => (t1 x : ℂ)) g0 g1 hCt hCg ht htKc hg hgB0 m0 m1 hg0m hg1m p0.1 p0.2 p1.1 p1.2 hW
  have hI := hI_of_A T v (hA 2 v).2 R0 t0 t1 g0 g1 htK hg hgB0 hg0m hg1m
  have hI' := hI_of_A T' v' (hA' 2 v').2 R0 t0 t1 g0 g1 htK hg hgB0 hg0m hg1m
  exact C4hl.hlim_of_diff (volume : Measure Space)
    (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
    (fun z0 z1 s0 s1 => T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
    g0 g1 t0 t1 hI hI' hdiff

/-- C4sg's `hint` for `f := smeared (F_T − F_T')`, all heights `y > 0` and factorClass time tests. -/
theorem hint_of_A {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} {order' : ℕ → ℕ} (T' : Hierarchy C') (hP' : T'.Properties order')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (g0 g1 : Space → ℂ) (hg0m : Measurable g0) (hg1m : Measurable g1)
    {Rg Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
      g0 s.1 * g1 s.2 = 0) :
    ∀ y : ℝ, 0 < y → ∀ t0 ∈ C4e13.factorClass, ∀ t1 ∈ C4e13.factorClass,
      Integrable (fun q : ℝ × ℝ =>
        C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1
          ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I) * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) := by
  intro y hy t0 ht0 t1 ht1
  obtain ⟨R0, Ct, hCt, ht, htKc, htK, hgB0, m0, m1⟩ := data_of_factorClass ht0 ht1 g0 g1 Rg hgB
  have h1 := c4px_integrable_tau T hP hA v hy R0 (fun x => (t0 x : ℂ)) (fun x => (t1 x : ℂ)) g0 g1
    hCt hCg ht htKc hg hgB0 m0 m1 hg0m hg1m
  have h2 := c4px_integrable_tau T' hP' hA' v' hy R0 (fun x => (t0 x : ℂ)) (fun x => (t1 x : ℂ)) g0 g1
    hCt hCg ht htKc hg hgB0 m0 m1 hg0m hg1m
  have hI := hI_of_A T v (hA 2 v).2 R0 t0 t1 g0 g1 htK hg hgB0 hg0m hg1m
  have hI' := hI_of_A T' v' (hA' 2 v').2 R0 t0 t1 g0 g1 htK hg hgB0 hg0m hg1m
  refine (h1.sub h2).congr (ae_of_all _ fun q => ?_)
  try simp only [Pi.sub_apply]
  try beta_reduce
  by_cases hq : t0 q.1 * t1 q.2 = 0
  · simp only [Pi.sub_apply, ← Complex.ofReal_mul, hq, Complex.ofReal_zero, mul_zero, sub_zero]
  · rw [C4sd.smeared_sub (volume : Measure Space)
        (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
        (fun z0 z1 s0 s1 => T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
        g0 g1 _ _
        (by rw [C4hl.coord_sub, C4hl.coord_add]; exact hI y hy q hq)
        (by rw [C4hl.coord_sub, C4hl.coord_add]; exact hI' y hy q hq)]
    unfold C4sd.smeared
    first
      | (rw [C4hl.coord_sub, C4hl.coord_add, Complex.ofReal_mul, sub_mul]; done)
      | (rw [C4hl.coord_sub, C4hl.coord_add, Complex.ofReal_mul, sub_mul]; rfl)
      | (simp only [C4hl.coord_sub, C4hl.coord_add, Complex.ofReal_mul, sub_mul])

end C4hi
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12

#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4hi.data_of_factorClass
#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4hi.hint_of_A

#print axioms C4tp.prod_test_of_factorClass

-- ===== C4hA1 (verbatim from C4hA1/scratch, accepted run 50659284284, minus import / #print) =====

/-! # C4hA1: from a power bound in a gap `δ` to an inverse integer power of the height (camp 3, pure Mathlib)

The growth hypothesis bounds an integral by `K * δ ^ (-N)` with a real exponent `N`, for gaps `0 < δ ≤ 1`.
The strip lemma wants a bound `K0 * (y ^ M)⁻¹` with a natural exponent `M`, for heights `0 < y ≤ 2`.
If the gap is comparable to the height (`y / 2 ≤ δ ≤ 1`), one natural `M` and one constant work for all `y`. -/

namespace C4hA1

open Real

/-- **Gap power bound ⇒ inverse natural power of the height.** For every real `N` there are a natural `M` and a
constant `c > 0` with `δ ^ (-N) ≤ c * (y ^ M)⁻¹` whenever `0 < y ≤ 2` and `y / 2 ≤ δ ≤ 1`. -/
theorem rpow_neg_le_inv_pow (N : ℝ) : ∃ M : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ δ y : ℝ, 0 < y → y ≤ 2 → y / 2 ≤ δ → δ ≤ 1 → δ ^ (-N) ≤ c * (y ^ M)⁻¹ := by
  refine ⟨⌈max N 0⌉₊, 2 ^ ⌈max N 0⌉₊, by positivity, ?_⟩
  intro δ y hy hy2 hyδ hδ1
  set M : ℕ := ⌈max N 0⌉₊ with hM
  have hy2' : 0 < y / 2 := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le hy2' hyδ
  have hy21 : y / 2 ≤ 1 := by linarith
  have hPM : max N 0 ≤ (M : ℝ) := Nat.le_ceil _
  have h1 : δ ^ (-N) ≤ δ ^ (-(M : ℝ)) :=
    rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith [le_max_left N 0])
  have h2 : δ ^ (-(M : ℝ)) ≤ (y / 2) ^ (-(M : ℝ)) :=
    rpow_le_rpow_of_nonpos hy2' hyδ (by linarith [le_max_right N 0])
  have h3 : (y / 2) ^ (-(M : ℝ)) = 2 ^ M * (y ^ M)⁻¹ := by
    rw [rpow_neg hy2'.le, rpow_natCast, div_pow, inv_div, div_eq_mul_inv]
  calc δ ^ (-N) ≤ δ ^ (-(M : ℝ)) := h1
    _ ≤ (y / 2) ^ (-(M : ℝ)) := h2
    _ = 2 ^ M * (y ^ M)⁻¹ := h3

end C4hA1


-- ===== C4hA3 (R4 draft, sha256 078a5848…46a1, appended by notebook Session 125) =====
/-! ### C4hA3 (R4 DRAFT, UNCHECKED, counted C4 session 1 of 6, 20 Dec 2026): `hA` of C4sg for the smeared difference,
PER (n, T) EXPONENT. This is the part of R4 that holds whatever the owner picks for the uniform-M gap
(C4hA2/PLAN.md): under fix "U" (uniform exponent in (A)) M below no longer depends on (n, T); under fix "L"
(per-n α₀ in C4y2/C4x/C4e37) this lemma is used as is. Sorry-free draft, NOT compiled.
Paste AFTER C4hi (uses C4sh.hPhi_of_A's proof pattern, C4zb.bound_prod, C4hA1.rpow_neg_le_inv_pow, C4sd.smeared). -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
namespace C4hA3
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology

/-- Core: one continuation, one radius, given (A)(b) at that radius and a `δ^(-N) ≤ c (y^M)⁻¹` conversion. -/
theorem smeared_bound_core {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (g0 g1 : Space → ℂ) {Rg Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
      g0 s.1 * g1 s.2 = 0)
    (hg0 : Measurable g0) (hg1 : Measurable g1)
    (R1 K N : ℝ)
    (hKN : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ 2 * R1 + 2 + |Rg|) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ 2 * R1 + 2 + |Rg|} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ 2 * R1 + 2 + |Rg|}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (M : ℕ) (c : ℝ) (hMc : ∀ δ y : ℝ, 0 < y → y ≤ 2 → y / 2 ≤ δ → δ ≤ 1 → δ ^ (-N) ≤ c * (y ^ M)⁻¹) :
    ∀ a : ℝ, |a| ≤ R1 → ∀ w : ℂ, |w.re| ≤ R1 → 0 < w.im → w.im ≤ 2 →
      Integrable (fun s : Space × Space =>
        T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) *
          (g0 s.1 * g1 s.2)) ((volume : Measure Space).prod volume) ∧
      ‖C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
          g0 g1 a w‖ ≤ (Cg * max K 0 * c) * (w.im ^ M)⁻¹ := by
  intro a ha w hw1 hw2 hw3
  set δ := min (2 * w.im) 1 with hδdef
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hyδ : w.im / 2 ≤ δ := le_min (by linarith) (by linarith)
  set R := 2 * R1 + 2 + |Rg| with hR
  have hwn : ‖w‖ ≤ |w.re| + |w.im| := by
    calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * I‖ := norm_add_le _ _
      _ = |w.re| + |w.im| := by simp [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I]
  have hyabs : |w.im| ≤ 2 := by rw [abs_of_pos hw2]; exact hw3
  have hRg : 0 ≤ |Rg| := abs_nonneg _
  have han : ‖(a : ℂ)‖ = |a| := by simp [Complex.norm_real, Real.norm_eq_abs]
  have hz : ∀ i, ‖(![(a : ℂ) - w, (a : ℂ) + w] : Fin 2 → ℂ) i‖ ≤ R := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show ‖(a : ℂ) - w‖ ≤ R
      have := norm_sub_le (a : ℂ) w
      rw [han] at this
      linarith
    · show ‖(a : ℂ) + w‖ ≤ R
      have := norm_add_le (a : ℂ) w
      rw [han] at this
      linarith
  have hgap : ∀ i j : Fin 2, i < j →
      δ ≤ ((![(a : ℂ) - w, (a : ℂ) + w] : Fin 2 → ℂ) j).im -
        ((![(a : ℂ) - w, (a : ℂ) + w] : Fin 2 → ℂ) i).im := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | (show δ ≤ ((a : ℂ) + w).im - ((a : ℂ) - w).im
           simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im]
           linarith [min_le_left (2 * w.im) 1])
  have hA := hKN δ hδ hδ1 _ hz hgap
  have hP := C4zb.bound_prod (volume : Measure Space)
    (fun s => T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] s) _ hA
  set Bx := MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R} with hBx
  have hB : MeasurableSet Bx :=
    (C4si.box_closed _).measurableSet.preimage MeasurableEquiv.finTwoArrow.symm.measurable
  have hsupp : ∀ p : Space × Space, p ∉ Bx → g0 p.1 * g1 p.2 = 0 := by
    intro p hp
    refine hgB p (fun hm => hp ?_)
    simp only [hBx, Set.mem_preimage, Set.mem_setOf_eq] at hm ⊢
    intro i
    have := hm i
    have : Rg ≤ |Rg| := le_abs_self Rg
    have : 0 ≤ R1 := le_trans (abs_nonneg a) ha
    linarith
  have hint : Integrable (Bx.indicator fun p : Space × Space =>
      Cg * ‖T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm p)‖)
      ((volume : Measure Space).prod volume) :=
    (integrable_indicator_iff hB).2 (Integrable.const_mul (Integrable.norm hP.1) Cg)
  have hle : ‖C4sd.smeared (volume : Measure Space)
        (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
        g0 g1 a w‖ ≤ Cg * (K * δ ^ (-N)) := by
    unfold C4sd.smeared
    refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun p => ?_)).trans ?_
    · by_cases hp : p ∈ Bx
      · simp only [indicator_of_mem hp]
        rw [norm_mul, mul_comm Cg]
        exact mul_le_mul_of_nonneg_left (hg p) (norm_nonneg _)
      · simp only [indicator_of_notMem hp]
        rw [hsupp p hp, mul_zero, norm_zero]
    · rw [integral_indicator hB, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hP.2 hCg
  have hG : AEStronglyMeasurable (fun s : Space × Space => g0 s.1 * g1 s.2)
      ((volume : Measure Space).prod volume) :=
    ((hg0.comp measurable_fst).mul (hg1.comp measurable_snd)).aestronglyMeasurable
  refine ⟨C4sd.integrable_of_box (volume : Measure Space)
    (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
    g0 g1 a w hB hP.1 hG hg hsupp, ?_⟩
  have hpow := hMc δ w.im hw2 hw3 hyδ hδ1
  have hpos : 0 ≤ δ ^ (-N) := Real.rpow_nonneg hδ.le _
  calc _ ≤ Cg * (K * δ ^ (-N)) := hle
    _ ≤ Cg * (max K 0 * δ ^ (-N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos) hCg
    _ ≤ Cg * (max K 0 * (c * (w.im ^ M)⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (le_max_right _ _)) hCg
    _ = (Cg * max K 0 * c) * (w.im ^ M)⁻¹ := by ring

/-- One continuation: pointwise bound of the smeared function, exponent depending on the radius only. -/
theorem smeared_bound_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hAb : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (g0 g1 : Space → ℂ) {Rg Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
      g0 s.1 * g1 s.2 = 0)
    (hg0 : Measurable g0) (hg1 : Measurable g1) (R1 : ℝ) :
    ∃ M : ℕ, ∃ K1 : ℝ, 0 ≤ K1 ∧ ∀ a : ℝ, |a| ≤ R1 → ∀ w : ℂ, |w.re| ≤ R1 → 0 < w.im → w.im ≤ 2 →
      Integrable (fun s : Space × Space =>
        T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) *
          (g0 s.1 * g1 s.2)) ((volume : Measure Space).prod volume) ∧
      ‖C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
          g0 g1 a w‖ ≤ K1 * (w.im ^ M)⁻¹ := by
  obtain ⟨K, N, hKN⟩ := hAb (2 * R1 + 2 + |Rg|)
  obtain ⟨M, c, hc, hMc⟩ := C4hA1.rpow_neg_le_inv_pow N
  exact ⟨M, Cg * max K 0 * c, mul_nonneg (mul_nonneg hCg (le_max_right _ _)) hc.le,
    smeared_bound_core T v g0 g1 hCg hg hgB hg0 hg1 R1 K N hKN M c hMc⟩

/-- Fix U form: with a UNIFORM exponent `N` in (A)(b), one `M` serves every radius. -/
theorem smeared_bound_unif {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag) (N : ℝ)
    (hAbN : ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (g0 g1 : Space → ℂ) {Rg Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
      g0 s.1 * g1 s.2 = 0)
    (hg0 : Measurable g0) (hg1 : Measurable g1) :
    ∃ M : ℕ, ∀ R1 : ℝ, ∃ K1 : ℝ, 0 ≤ K1 ∧ ∀ a : ℝ, |a| ≤ R1 → ∀ w : ℂ, |w.re| ≤ R1 → 0 < w.im → w.im ≤ 2 →
      Integrable (fun s : Space × Space =>
        T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) *
          (g0 s.1 * g1 s.2)) ((volume : Measure Space).prod volume) ∧
      ‖C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
          g0 g1 a w‖ ≤ K1 * (w.im ^ M)⁻¹ := by
  obtain ⟨M, c, hc, hMc⟩ := C4hA1.rpow_neg_le_inv_pow N
  refine ⟨M, fun R1 => ?_⟩
  obtain ⟨K, hKN⟩ := hAbN (2 * R1 + 2 + |Rg|)
  exact ⟨Cg * max K 0 * c, mul_nonneg (mul_nonneg hCg (le_max_right _ _)) hc.le,
    smeared_bound_core T v g0 g1 hCg hg hgB hg0 hg1 R1 K N hKN M c hMc⟩

/-- `(y^M)⁻¹ ≤ 2^Mx (y^Mx)⁻¹` for `0 < y ≤ 2`, `M ≤ Mx`. -/
theorem inv_pow_le_two_pow {y : ℝ} (hy : 0 < y) (hy2 : y ≤ 2) {M Mx : ℕ} (h : M ≤ Mx) :
    (y ^ M)⁻¹ ≤ 2 ^ Mx * (y ^ Mx)⁻¹ := by
  have hpM : 0 < y ^ M := pow_pos hy M
  have hpX : 0 < y ^ Mx := pow_pos hy Mx
  have hle : y ^ Mx ≤ 2 ^ Mx * y ^ M := by
    calc y ^ Mx = y ^ M * y ^ (Mx - M) := by rw [← pow_add, Nat.add_sub_cancel' h]
      _ ≤ y ^ M * 2 ^ (Mx - M) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hy2 _) hpM.le
      _ ≤ y ^ M * 2 ^ Mx :=
          mul_le_mul_of_nonneg_left
            (by first | exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
                      | exact pow_le_pow_right (by norm_num) (Nat.sub_le _ _)) hpM.le
      _ = 2 ^ Mx * y ^ M := mul_comm _ _
  rw [inv_eq_one_div, ← div_eq_mul_inv]
  first
    | (rw [div_le_div_iff₀ hpM hpX]; linarith)
    | (rw [div_le_div_iff hpM hpX]; linarith)

/-- R4 core for one (n, T0): from the two pointwise bounds, C4sg's `hA` with exponent `max M M'`. -/
theorem hA_diff_core {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C') (v' : Fin 2 → T'.Tag)
    (g0 g1 : Space → ℂ)
    (hmeas : ∀ w : ℂ, 0 < w.im → Measurable (fun a : ℝ => C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a w))
    (n T0 : ℕ) (M M' : ℕ) {K1 K1' : ℝ} (hK1 : 0 ≤ K1) (hK1' : 0 ≤ K1')
    (hb : ∀ a : ℝ, |a| ≤ (n : ℝ) + 1 + T0 → ∀ w : ℂ, |w.re| ≤ (n : ℝ) + 1 + T0 → 0 < w.im → w.im ≤ 2 →
      Integrable (fun s : Space × Space =>
        T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) *
          (g0 s.1 * g1 s.2)) ((volume : Measure Space).prod volume) ∧
      ‖C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
          g0 g1 a w‖ ≤ K1 * (w.im ^ M)⁻¹)
    (hb' : ∀ a : ℝ, |a| ≤ (n : ℝ) + 1 + T0 → ∀ w : ℂ, |w.re| ≤ (n : ℝ) + 1 + T0 → 0 < w.im → w.im ≤ 2 →
      Integrable (fun s : Space × Space =>
        T'.continuation v' ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) *
          (g0 s.1 * g1 s.2)) ((volume : Measure Space).prod volume) ∧
      ‖C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
          g0 g1 a w‖ ≤ K1' * (w.im ^ M')⁻¹)
 :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ w : ℂ, -((n : ℝ) + 1) ≤ w.re → w.re ≤ (n : ℝ) + 1 →
      0 < w.im → w.im ≤ 2 →
      IntegrableOn (fun s => C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 s w)
        (Icc (-(T0 : ℝ)) T0) ∧
      ∫ s in Icc (-(T0 : ℝ)) T0, ‖C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 s w‖
        ≤ K0 * (w.im ^ (max M M'))⁻¹ := by
  set Bc : ℝ := (K1 + K1') * 2 ^ (max M M') with hBc
  have hBc0 : 0 ≤ Bc := mul_nonneg (add_nonneg hK1 hK1') (by positivity)
  refine ⟨(∫ _ in Icc (-(T0 : ℝ)) T0, (1 : ℝ)) * Bc,
    mul_nonneg (setIntegral_nonneg measurableSet_Icc (fun _ _ => zero_le_one)) hBc0,
    fun w hw1 hw2 hw3 hw4 => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hT0 : (0 : ℝ) ≤ T0 := Nat.cast_nonneg T0
  have hre : |w.re| ≤ (n : ℝ) + 1 + T0 := by rw [abs_le]; constructor <;> linarith
  have key : ∀ s ∈ Icc (-(T0 : ℝ)) T0, ‖C4sd.smeared (volume : Measure Space)
        (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
          T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 s w‖
        ≤ Bc * (w.im ^ (max M M'))⁻¹ := by
    intro s hs
    have has : |s| ≤ (n : ℝ) + 1 + T0 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    obtain ⟨hi, hbs⟩ := hb s has w hre hw3 hw4
    obtain ⟨hi', hbs'⟩ := hb' s has w hre hw3 hw4
    rw [C4sd.smeared_sub (volume : Measure Space)
      (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
      (fun z0 z1 s0 s1 => T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
      g0 g1 s w hi hi']
    have e1 := inv_pow_le_two_pow hw3 hw4 (le_max_left M M')
    have e2 := inv_pow_le_two_pow hw3 hw4 (le_max_right M M')
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ K1 * (w.im ^ M)⁻¹ + K1' * (w.im ^ M')⁻¹ := add_le_add hbs hbs'
      _ ≤ K1 * (2 ^ (max M M') * (w.im ^ (max M M'))⁻¹) + K1' * (2 ^ (max M M') * (w.im ^ (max M M'))⁻¹) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 hK1) (mul_le_mul_of_nonneg_left e2 hK1')
      _ = Bc * (w.im ^ (max M M'))⁻¹ := by rw [hBc]; ring
  have hfi : IntegrableOn (fun s => C4sd.smeared (volume : Measure Space)
        (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
          T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 s w)
      (Icc (-(T0 : ℝ)) T0) :=
    Measure.integrableOn_of_bounded (measure_Icc_lt_top).ne (hmeas w hw3).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc key)
  refine ⟨hfi, ?_⟩
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ) * (Bc * (w.im ^ (max M M'))⁻¹))
      (Icc (-(T0 : ℝ)) T0) := integrableOn_const (measure_Icc_lt_top).ne
  calc _ ≤ ∫ _ in Icc (-(T0 : ℝ)) T0, (1 : ℝ) * (Bc * (w.im ^ (max M M'))⁻¹) :=
        setIntegral_mono_on (Integrable.norm hfi) hconst measurableSet_Icc
          (fun s hs => (key s hs).trans_eq (one_mul _).symm)
    _ = (∫ _ in Icc (-(T0 : ℝ)) T0, (1 : ℝ)) * (Bc * (w.im ^ (max M M'))⁻¹) := integral_mul_const _ _
    _ = (∫ _ in Icc (-(T0 : ℝ)) T0, (1 : ℝ)) * Bc * (w.im ^ (max M M'))⁻¹ := by ring


/-- R4 per (n, T): C4sg's `hA` shape for f := smeared (F_T − F_T'), with M := M(n, T) (works with (A) as it is). -/
theorem hA_diff_local {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C') (v' : Fin 2 → T'.Tag)
    (g0 g1 : Space → ℂ)
    (hAb : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hAb' : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T'.continuation v' z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v' z s‖ ≤ K * δ ^ (-N))
    (hmeas : ∀ w : ℂ, 0 < w.im → Measurable (fun a : ℝ => C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a w))
    {Rg Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
      g0 s.1 * g1 s.2 = 0)
    (hg0 : Measurable g0) (hg1 : Measurable g1) :
    ∀ n T0 : ℕ, ∃ M : ℕ, ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ w : ℂ, -((n : ℝ) + 1) ≤ w.re → w.re ≤ (n : ℝ) + 1 →
      0 < w.im → w.im ≤ 2 →
      IntegrableOn (fun s => C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 s w)
        (Icc (-(T0 : ℝ)) T0) ∧
      ∫ s in Icc (-(T0 : ℝ)) T0, ‖C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 s w‖
        ≤ K0 * (w.im ^ M)⁻¹ := by
  intro n T0
  obtain ⟨M, K1, hK1, hb⟩ := smeared_bound_of_A T v hAb g0 g1 hCg hg hgB hg0 hg1 ((n : ℝ) + 1 + T0)
  obtain ⟨M', K1', hK1', hb'⟩ := smeared_bound_of_A T' v' hAb' g0 g1 hCg hg hgB hg0 hg1 ((n : ℝ) + 1 + T0)
  obtain ⟨K0, hK0, h⟩ := hA_diff_core T v T' v' g0 g1 hmeas n T0 M M' hK1 hK1' hb hb'
  exact ⟨max M M', K0, hK0, h⟩

/-- R4 under fix U (uniform exponents N, N' in (A)(b)): EXACTLY C4sg's `hA` (one M for all n, T0). -/
theorem hA_diff_unif {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C') (v' : Fin 2 → T'.Tag)
    (g0 g1 : Space → ℂ)
    (N N' : ℝ)
    (hAbN : ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hAbN' : ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T'.continuation v' z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v' z s‖ ≤ K * δ ^ (-N'))
    (hmeas : ∀ w : ℂ, 0 < w.im → Measurable (fun a : ℝ => C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a w))
    {Rg Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
      g0 s.1 * g1 s.2 = 0)
    (hg0 : Measurable g0) (hg1 : Measurable g1) :
    ∃ M : ℕ, ∀ n T0 : ℕ, ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ w : ℂ, -((n : ℝ) + 1) ≤ w.re → w.re ≤ (n : ℝ) + 1 →
      0 < w.im → w.im ≤ 2 →
      IntegrableOn (fun s => C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 s w)
        (Icc (-(T0 : ℝ)) T0) ∧
      ∫ s in Icc (-(T0 : ℝ)) T0, ‖C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 s w‖
        ≤ K0 * (w.im ^ M)⁻¹ := by
  obtain ⟨M, hM⟩ := smeared_bound_unif T v N hAbN g0 g1 hCg hg hgB hg0 hg1
  obtain ⟨M', hM'⟩ := smeared_bound_unif T' v' N' hAbN' g0 g1 hCg hg hgB hg0 hg1
  refine ⟨max M M', fun n T0 => ?_⟩
  obtain ⟨K1, hK1, hb⟩ := hM ((n : ℝ) + 1 + T0)
  obtain ⟨K1', hK1', hb'⟩ := hM' ((n : ℝ) + 1 + T0)
  exact hA_diff_core T v T' v' g0 g1 hmeas n T0 M M' hK1 hK1' hb hb'

end C4hA3
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12

#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4hA3.smeared_bound_of_A
#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4hA3.hA_diff_core


section C4primeR4Part
/-! # C4primeR4: R4 for C4' (UNIFORM EXPONENT, a STRONGER assumption than C4; owner re-freeze 21 Dec 2026).
With ONE exponent M fixed before all windows, C4sg.ae_strip_zero_of_tensor_cut closes with c₀ = 1, c' = h,
N = M + 1, α₀ = M + 3/2. `ae_strip_zero_unif_local` = the stuck statement C4R4.ae_strip_zero_local with hA's
`∀ n T, ∃ M` replaced by `∃ M, ∀ n T` (fix U). `ae_strip_zero_unif_smeared` feeds C4hA3.hA_diff_unif into it. -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
namespace C4primeR4
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open scoped ContDiff

theorem ae_strip_zero_unif_local {h : ℝ} {f : ℝ → ℂ → ℂ} (hh0 : 0 < h) (hh1 : h < 1)
    (hfm : StronglyMeasurable (Function.uncurry fun a w => {w : ℂ | 0 < w.im}.indicator (f a) w))
    (hF : ∀ p, DifferentiableOn ℂ (f p) {w : ℂ | 0 < w.im})
    (hA : ∃ M : ℕ, ∀ n T : ℕ, ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ w : ℂ, -((n : ℝ) + 1) ≤ w.re → w.re ≤ (n : ℝ) + 1 →
      0 < w.im → w.im ≤ 2 → IntegrableOn (fun s => f s w) (Icc (-(T : ℝ)) T) ∧
      ∫ s in Icc (-(T : ℝ)) T, ‖f s w‖ ≤ K0 * (w.im ^ M)⁻¹)
    (hint : ∀ y : ℝ, 0 < y → ∀ t0 t1 : ℝ → ℝ, ContDiff ℝ ∞ t0 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t0 x = 0) →
      ContDiff ℝ ∞ t1 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0) →
      Integrable (fun q : ℝ × ℝ => f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I) * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)))
    (hlim : ∀ t0 t1 : ℝ → ℝ, ContDiff ℝ ∞ t0 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t0 x = 0) →
      ContDiff ℝ ∞ t1 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0) →
      Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ, f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h → f p w = 0 := by
  obtain ⟨M, hM⟩ := hA
  refine C4sg.ae_strip_zero_of_tensor_cut (N := M + 1) (M := M) (c₀ := 1) (c' := h) (x₀ := 0)
    (α₀ := (M : ℝ) + 3 / 2) (h := h) le_rfl hh0 le_rfl hh1 ?_ ?_ ?_ ?_ hfm ?_ hM ?_ ?_
  · intro k hk
    have hk' : (k : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp hk
    linarith
  · push_cast; linarith
  · push_cast; linarith
  · linarith
  · intro p
    exact (hF p).congr (fun w hw => C4sg.cut_eq hw)
  · intro y hy t0 h0 t1 h1
    exact hint y hy t0 t1 h0.1 h0.2 h1.1 h1.2
  · intro t0 h0 t1 h1
    exact hlim t0 t1 h0.1 h0.2 h1.1 h1.2

/-- R4 for C4' (uniform exponent) on the smeared difference of two continuations. -/
theorem ae_strip_zero_unif_smeared {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C') (v' : Fin 2 → T'.Tag)
    (g0 g1 : Space → ℂ) (N N' : ℝ)
    (hAbN : ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hAbN' : ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T'.continuation v' z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v' z s‖ ≤ K * δ ^ (-N'))
    (hmeas : ∀ w : ℂ, 0 < w.im → Measurable (fun a : ℝ => C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a w))
    {Rg Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
      g0 s.1 * g1 s.2 = 0)
    (hg0 : Measurable g0) (hg1 : Measurable g1)
    {f : ℝ → ℂ → ℂ}
    (hfdef : f = fun s w => C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 s w)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hfm : StronglyMeasurable (Function.uncurry fun a w => {w : ℂ | 0 < w.im}.indicator (f a) w))
    (hF : ∀ p, DifferentiableOn ℂ (f p) {w : ℂ | 0 < w.im})
    (hint : ∀ y : ℝ, 0 < y → ∀ t0 t1 : ℝ → ℝ, ContDiff ℝ ∞ t0 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t0 x = 0) →
      ContDiff ℝ ∞ t1 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0) →
      Integrable (fun q : ℝ × ℝ => f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I) * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)))
    (hlim : ∀ t0 t1 : ℝ → ℝ, ContDiff ℝ ∞ t0 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t0 x = 0) →
      ContDiff ℝ ∞ t1 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0) →
      Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ, f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h → f p w = 0 := by
  refine ae_strip_zero_unif_local hh0 hh1 hfm hF ?_ hint hlim
  subst hfdef
  exact C4hA3.hA_diff_unif T v T' v' g0 g1 N N' hAbN hAbN' hmeas hCg hg hgB hg0 hg1

end C4primeR4
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
end C4primeR4Part

#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4primeR4.ae_strip_zero_unif_smeared

section C4hdpart
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
/-! # C4hd: `hfm` and `hF` of the strip lemma for the DIFFERENCE of two smeared n = 2 continuations

The strip lemma is applied to the difference of the continuations of two hierarchies. Holomorphy, measurability
and the local bounds of the difference follow from those of each term (`C4hr`, `C4hs`). -/

namespace C4hd

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Metric

/-- **`hfm` and `hF` for the smeared difference** of two n = 2 continuations. -/
theorem hfm_hF_diff_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C') (v' : Fin 2 → T'.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    (hAb : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hana' : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T'.continuation v' z s) (Hierarchy.orderedTube 2))
    (hAa' : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T'.continuation v' z s))
    (hAb' : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T'.continuation v' z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v' z s‖ ≤ K * δ ^ (-N))
    (g0 g1 : Space → ℂ) (hg0 : Measurable g0) (hg1 : Measurable g1) {R1 Cg : ℝ} (hR1 : 0 ≤ R1) (hCg : 0 ≤ Cg)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s : Space × Space, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R1} →
      g0 s.1 * g1 s.2 = 0) :
    StronglyMeasurable (Function.uncurry fun (a : ℝ) (w : ℂ) => {w : ℂ | 0 < w.im}.indicator
        (C4sf.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a) w) ∧
      ∀ a : ℝ, DifferentiableOn ℂ (fun w : ℂ => {w : ℂ | 0 < w.im}.indicator
        (C4sf.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a) w)
        {w : ℂ | 0 < w.im} := by
  refine C4sf2.hfm_hF_smeared_uhp (μs := (volume : Measure Space))
    (F := fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
      T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) ?_ ?_ ?_ ?_
  · intro s0 s1
    exact (C4hr.hFd_of_analytic T v hana s0 s1).sub (C4hr.hFd_of_analytic T' v' hana' s0 s1)
  · intro a w hw
    refine ((C4hs.hFm_of_A T v hAa g0 g1 hg0 hg1 a w hw).sub
      (C4hs.hFm_of_A T' v' hAa' g0 g1 hg0 hg1 a w hw)).congr (Filter.Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply]
    ring
  · intro a w₀ hw₀
    obtain ⟨b1, hb1, hb1'⟩ := C4hr.hloc_of_A T v hana hAa hAb g0 g1 hg0 hg1 hR1 hCg hg hgB a w₀ hw₀
    obtain ⟨b2, hb2, hb2'⟩ := C4hr.hloc_of_A T' v' hana' hAa' hAb' g0 g1 hg0 hg1 hR1 hCg hg hgB a w₀ hw₀
    refine ⟨fun s => b1 s + b2 s, hb1.add hb2, fun s w hw => ?_⟩
    have e : (T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) -
          T'.continuation v' ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (s.1, s.2))) *
          (g0 s.1 * g1 s.2) =
        T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) *
          (g0 s.1 * g1 s.2) -
        T'.continuation v' ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) *
          (g0 s.1 * g1 s.2) := sub_mul _ _ _
    show ‖(T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) -
          T'.continuation v' ![(a : ℂ) - w, (a : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (s.1, s.2))) *
          (g0 s.1 * g1 s.2)‖ ≤ b1 s + b2 s
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (hb1' s w hw) (hb2' s w hw))
  · intro w hw
    have h := (C4hs.hjoint_of_A T v hana hAa g0 g1 hg0 hg1 w hw).sub
      (C4hs.hjoint_of_A T' v' hana' hAa' g0 g1 hg0 hg1 w hw)
    convert h using 1
    funext p
    simp only [Pi.sub_apply]
    ring

end C4hd
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
end C4hdpart


section C4primeR5Part
/-! # C4primeR5: R5 for C4' (UNIFORM EXPONENT, a STRONGER assumption than C4). One application of the strip
lemma (C4primeR4 = C4sg with fix U) to f := smeared(F_T − F_T') g0 g1, every side condition discharged:
hfm/hF from C4hd (D2), hint from C4hi.hint_of_A (R3), hlim from C4hi.hlim_of_A (R1/R2), hA from C4hA3.hA_diff_unif (R4).
Conclusion: for C_c^∞ g0 g1, a.e. a, the smeared difference vanishes on the strip 0 < Im w < h. -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
namespace C4primeR5
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open scoped ContDiff

theorem smeared_diff_ae_strip_zero_unif {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} {order' : ℕ → ℕ} (T' : Hierarchy C') (hP' : T'.Properties order')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    (g0 g1 : Space → ℂ) (hg0s : ContDiff ℝ ∞ g0) (hg0c : HasCompactSupport g0)
    (hg1s : ContDiff ℝ ∞ g1) (hg1c : HasCompactSupport g1)
    {Rg Cg : ℝ} (hRg : 0 ≤ Rg) (hCg : 0 ≤ Cg) (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
      g0 s.1 * g1 s.2 = 0)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h →
      C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 p w = 0 := by
  -- the uniform (A) of C4' implies the per-radius (A) used by R1-R3 and D2
  have hAo : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N) := by
    intro n u
    refine ⟨(hA n u).1, fun R => ?_⟩
    obtain ⟨N, hN⟩ := (hA n u).2
    obtain ⟨K, hK⟩ := hN R
    exact ⟨K, N, hK⟩
  have hAo' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N) := by
    intro n u
    refine ⟨(hA' n u).1, fun R => ?_⟩
    obtain ⟨N, hN⟩ := (hA' n u).2
    obtain ⟨K, hK⟩ := hN R
    exact ⟨K, N, hK⟩
  have hg0m : Measurable g0 := hg0s.continuous.measurable
  have hg1m : Measurable g1 := hg1s.continuous.measurable
  obtain ⟨N, hN⟩ := (hA 2 v).2
  obtain ⟨N', hN'⟩ := (hA' 2 v').2
  have hD2 := C4hd.hfm_hF_diff_of_A T v T' v'
    (fun s => hP.reconstruction.analytic v s) (hAo 2 v).1 (hAo 2 v).2
    (fun s => hP'.reconstruction.analytic v' s) (hAo' 2 v').1 (hAo' 2 v').2
    g0 g1 hg0m hg1m hRg hCg hg hgB
  have hint := C4hi.hint_of_A T hP T' hP' hAo hAo' v v' g0 g1 hg0m hg1m hCg hg hgB
  have hlim := C4hi.hlim_of_A T hP T' hP' hAo hAo' v v' g0 g1 hg0s hg0c hg1s hg1c hCg hg hgB hW
  have hmeas : ∀ w : ℂ, 0 < w.im → Measurable (fun a : ℝ => C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a w) := by
    intro w hw
    have hm := hD2.1.measurable.comp (measurable_id.prodMk (measurable_const (a := w)))
    have e : (fun a : ℝ => C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a w) =
        (fun a : ℝ => {w : ℂ | 0 < w.im}.indicator (C4sf.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a) w) := by
      funext a
      exact (Set.indicator_of_mem (s := {w : ℂ | 0 < w.im}) hw _).symm
    rw [e]
    exact hm
  refine C4primeR4.ae_strip_zero_unif_smeared T v T' v' g0 g1 N N' hN hN' hmeas hCg hg hgB hg0m hg1m rfl
    hh0 hh1 hD2.1 ?_ ?_ ?_
  · intro p
    exact (hD2.2 p).congr (fun w hw => (Set.indicator_of_mem (s := {w : ℂ | 0 < w.im}) hw _).symm)
  · intro y hy t0 t1 a0 b0 a1 b1
    exact hint y hy t0 ⟨a0, b0⟩ t1 ⟨a1, b1⟩
  · intro t0 t1 a0 b0 a1 b1
    exact hlim t0 ⟨a0, b0⟩ t1 ⟨a1, b1⟩

end C4primeR5
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
end C4primeR5Part


section C4primeR6Part
/-! # C4primeR6 (R6 for C4' (uniform exponent), step c): B3c applied twice. A locally integrable H on
(E1 × E2) × E3 that annihilates all triple tensors φ ⊗ g0 ⊗ g1 of real C_c^∞ tests vanishes a.e.
(E1 = ℝ for a, E2 = E3 = Space for s0, s1.) -/
namespace C4primeR6
open MeasureTheory Set
open scoped ContDiff

theorem locallyIntegrable_partial {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [LocallyCompactSpace E]
    [MeasurableSpace F] {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]
    (G : E × F → ℂ) (hG : ∀ K : Set E, IsCompact K → IntegrableOn G (K ×ˢ univ) (μ.prod ν)) :
    LocallyIntegrable (fun x => ∫ y, G (x, y) ∂ν) μ := by
  rw [locallyIntegrable_iff]
  intro K hK
  have h1 : Integrable G ((μ.restrict K).prod ν) := by
    have e : (μ.restrict K).prod ν = (μ.prod ν).restrict (K ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [e]
    exact hG K hK
  exact h1.integral_prod_left

theorem tensor_hasCompactSupport {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B]
    (a : A → ℝ) (b : B → ℝ) (ha : HasCompactSupport a) (hb : HasCompactSupport b) :
    HasCompactSupport (fun q : A × B => a q.1 * b q.2) := by
  refine HasCompactSupport.intro (ha.prod hb) ?_
  rintro ⟨x, y⟩ hq
  by_cases hx : x ∈ tsupport a
  · have hy : y ∉ tsupport b := fun hy => hq ⟨hx, hy⟩
    simp [image_eq_zero_of_notMem_tsupport hy]
  · simp [image_eq_zero_of_notMem_tsupport hx]

variable {E1 E2 E3 : Type*}
  [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] [MeasurableSpace E1] [BorelSpace E1]
  [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2] [MeasurableSpace E2] [BorelSpace E2]
  [NormedAddCommGroup E3] [NormedSpace ℝ E3] [FiniteDimensional ℝ E3] [MeasurableSpace E3] [BorelSpace E3]
  {μ1 : Measure E1} {μ2 : Measure E2} {μ3 : Measure E3} [SFinite μ1] [SFinite μ2] [SFinite μ3]

theorem ae_zero_of_triple_tensor (H : (E1 × E2) × E3 → ℂ) (hH : LocallyIntegrable H ((μ1.prod μ2).prod μ3))
    (h : ∀ φ : E1 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ g0 : E2 → ℝ, ContDiff ℝ ∞ g0 → HasCompactSupport g0 →
      ∀ g1 : E3 → ℝ, ContDiff ℝ ∞ g1 → HasCompactSupport g1 →
        ∫ q, ((φ q.1.1 * g0 q.1.2) * g1 q.2) • H q ∂((μ1.prod μ2).prod μ3) = 0) :
    ∀ᵐ q ∂((μ1.prod μ2).prod μ3), H q = 0 := by
  refine B3c.ae_eq_zero_of_integral_tensor_smul_eq_zero H hH ?_
  intro f hf hfc g1 hg1 hg1c
  -- local integrability of the partial integral p ↦ ∫ g1 • H(p, ·)
  have hGint : ∀ L : Set (E1 × E2), IsCompact L →
      IntegrableOn (fun q : (E1 × E2) × E3 => g1 q.2 • H q) (L ×ˢ univ) ((μ1.prod μ2).prod μ3) := by
    intro L hL
    have h1 : IntegrableOn (fun q : (E1 × E2) × E3 => g1 q.2 • H q) (L ×ˢ tsupport g1)
        ((μ1.prod μ2).prod μ3) :=
      (hH.integrableOn_isCompact (hL.prod hg1c)).continuousOn_smul
        (hg1.continuous.comp continuous_snd).continuousOn (hL.prod hg1c)
    refine h1.of_forall_diff_eq_zero (hL.measurableSet.prod MeasurableSet.univ) ?_
    rintro ⟨p, y⟩ ⟨⟨hp, -⟩, hn⟩
    have hy : y ∉ tsupport g1 := fun hy => hn ⟨hp, hy⟩
    simp [image_eq_zero_of_notMem_tsupport hy]
  have hK : LocallyIntegrable (fun p : E1 × E2 => ∫ y, g1 y • H (p, y) ∂μ3) (μ1.prod μ2) :=
    locallyIntegrable_partial (fun q : (E1 × E2) × E3 => g1 q.2 • H q) hGint
  have hsplit : ∀ (c : E1 × E2 → ℝ), Continuous c → HasCompactSupport c →
      ∫ q, (c q.1 * g1 q.2) • H q ∂((μ1.prod μ2).prod μ3) =
        ∫ p, c p • ∫ y, g1 y • H (p, y) ∂μ3 ∂(μ1.prod μ2) := by
    intro c hc hcc
    have hint : Integrable (fun q : (E1 × E2) × E3 => (c q.1 * g1 q.2) • H q) ((μ1.prod μ2).prod μ3) :=
      hH.integrable_smul_left_of_hasCompactSupport
        ((hc.comp continuous_fst).mul (hg1.continuous.comp continuous_snd))
        (tensor_hasCompactSupport c g1 hcc hg1c)
    rw [integral_prod _ hint]
    congr 1
    funext p
    rw [← integral_smul]
    congr 1
    funext y
    rw [smul_smul]
  have hK0 : ∀ᵐ p ∂(μ1.prod μ2), ∫ y, g1 y • H (p, y) ∂μ3 = 0 := by
    refine B3c.ae_eq_zero_of_integral_tensor_smul_eq_zero _ hK ?_
    intro φ hφ hφc g0 hg0 hg0c
    rw [← hsplit (fun p : E1 × E2 => φ p.1 * g0 p.2)
      ((hφ.continuous.comp continuous_fst).mul (hg0.continuous.comp continuous_snd))
      (tensor_hasCompactSupport φ g0 hφc hg0c)]
    exact h φ hφ hφc g0 hg0 hg0c g1 hg1 hg1c
  rw [hsplit f hf.continuous hfc]
  have e : (fun p : E1 × E2 => f p • ∫ y, g1 y • H (p, y) ∂μ3) =ᵐ[μ1.prod μ2] fun _ => (0 : ℂ) := by
    filter_upwards [hK0] with p hp
    rw [hp, smul_zero]
  rw [integral_congr_ae e, integral_zero]

end C4primeR6
end C4primeR6Part


section C4primeR6bPart
/-! # C4primeR6b: R6 step (b) for C4' (UNIFORM EXPONENT, a STRONGER assumption than C4).
For 0 < Im w, H_w(a, s0, s1) := T.continuation v ![a − w, a + w] (s0, s1) is locally integrable on ℝ × (Space × Space):
joint measurability from C4hs.hjoint_of_A (g0 = g1 = 1); on [−R0, R0] × box(R0 + ‖w‖) Tonelli with the uniform (A)(b)
bound K·δ^(−N), δ = min (2 Im w) 1, transported to Space × Space by C4zb.bound_prod. -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
namespace C4primeR6b
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology

theorem norm_shift_le' (a : ℝ) (w : ℂ) : ‖(a : ℂ) - w‖ ≤ |a| + ‖w‖ ∧ ‖(a : ℂ) + w‖ ≤ |a| + ‖w‖ := by
  refine ⟨(norm_sub_le _ _).trans ?_, (norm_add_le _ _).trans ?_⟩ <;> simp [Complex.norm_real, Real.norm_eq_abs]

theorem Hw_stronglyMeasurable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    {w : ℂ} (hw : 0 < w.im) :
    StronglyMeasurable (fun q : ℝ × (Space × Space) =>
      T.continuation v ![(q.1 : ℂ) - w, (q.1 : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (q.2.1, q.2.2))) := by
  have h := C4hs.hjoint_of_A T v hana hAa (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) measurable_const measurable_const w hw
  simpa only [mul_one] using h

theorem Hw_integrableOn_box {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    (hAb : ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    {w : ℂ} (hw : 0 < w.im) (R0 : ℝ) :
    IntegrableOn (fun q : ℝ × (Space × Space) =>
        T.continuation v ![(q.1 : ℂ) - w, (q.1 : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (q.2.1, q.2.2)))
      (Icc (-R0) R0 ×ˢ (MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + ‖w‖}))
      ((volume : Measure ℝ).prod ((volume : Measure Space).prod volume)) := by
  obtain ⟨N, hN⟩ := hAb
  obtain ⟨K, hK⟩ := hN (R0 + ‖w‖)
  set B := MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + ‖w‖} with hBdef
  set Fq := fun q : ℝ × (Space × Space) =>
    T.continuation v ![(q.1 : ℂ) - w, (q.1 : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (q.2.1, q.2.2)) with hFq
  have hδ : 0 < min (2 * w.im) 1 := lt_min (by linarith) one_pos
  -- slice bound for every a ∈ [-R0, R0]
  have hslice : ∀ a ∈ Icc (-R0) R0,
      IntegrableOn (fun s : Space × Space => Fq (a, s)) B ((volume : Measure Space).prod volume) ∧
      ∫ s in B, ‖Fq (a, s)‖ ∂((volume : Measure Space).prod volume) ≤ K * (min (2 * w.im) 1) ^ (-N) := by
    intro a ha
    have hab : |a| ≤ R0 := abs_le.2 ⟨ha.1, ha.2⟩
    have hz : ∀ i, ‖(![(a : ℂ) - w, (a : ℂ) + w] : Fin 2 → ℂ) i‖ ≤ R0 + ‖w‖ := by
      have := norm_shift_le' a w
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · show ‖(a : ℂ) - w‖ ≤ R0 + ‖w‖
        linarith [this.1]
      · show ‖(a : ℂ) + w‖ ≤ R0 + ‖w‖
        linarith [this.2]
    have hgap : ∀ i j : Fin 2, i < j →
        min (2 * w.im) 1 ≤ ((![(a : ℂ) - w, (a : ℂ) + w] : Fin 2 → ℂ) j).im -
          ((![(a : ℂ) - w, (a : ℂ) + w] : Fin 2 → ℂ) i).im := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd hij (by decide)
          | (show min (2 * w.im) 1 ≤ ((a : ℂ) + w).im - ((a : ℂ) - w).im
             simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im]
             linarith [min_le_left (2 * w.im) 1])
    have hA := hK _ hδ (min_le_right _ _) _ hz hgap
    have hb := C4zb.bound_prod (volume : Measure Space) (fun s => T.continuation v ![(a : ℂ) - w, (a : ℂ) + w] s) _ hA
    exact hb
  have hmeas : StronglyMeasurable Fq := Hw_stronglyMeasurable T v hana hAa hw
  have hBm : MeasurableSet B :=
    (C4si.box_closed (R0 + ‖w‖)).measurableSet.preimage MeasurableEquiv.finTwoArrow.symm.measurable
  rw [IntegrableOn, ← Measure.prod_restrict]
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun a ha => (hslice a ha).1
  · have hnm : StronglyMeasurable (fun q : ℝ × (Space × Space) => ‖Fq q‖) := hmeas.norm
    have hint_m : StronglyMeasurable (fun a : ℝ => ∫ s, ‖Fq (a, s)‖
        ∂(((volume : Measure Space).prod volume).restrict B)) :=
      hnm.integral_prod_right'
    refine Measure.integrableOn_of_bounded (M := K * (min (2 * w.im) 1) ^ (-N)) ?_ hint_m.aestronglyMeasurable ?_
      |> fun h => (by simpa [IntegrableOn] using h)
    · simp [Real.volume_Icc]
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun a ha => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hslice a ha).2

theorem Hw_locallyIntegrable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    (hAb : ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    {w : ℂ} (hw : 0 < w.im) :
    LocallyIntegrable (fun q : ℝ × (Space × Space) =>
        T.continuation v ![(q.1 : ℂ) - w, (q.1 : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (q.2.1, q.2.2)))
      ((volume : Measure ℝ).prod ((volume : Measure Space).prod volume)) := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
  refine (Hw_integrableOn_box T v hana hAa hAb hw R).mono_set ?_
  intro q hq
  have hq' : ‖q‖ ≤ R := by simpa using hR hq
  have h1 : ‖q.1‖ ≤ R := (norm_fst_le q).trans hq'
  have h2 : ‖q.2‖ ≤ R := (norm_snd_le q).trans hq'
  have h21 : ‖q.2.1‖ ≤ R := (norm_fst_le q.2).trans h2
  have h22 : ‖q.2.2‖ ≤ R := (norm_snd_le q.2).trans h2
  have hw0 := norm_nonneg w
  refine ⟨abs_le.1 (by simpa [Real.norm_eq_abs] using h1), ?_⟩
  have hB : q.2 ∈ {p : Space × Space | ‖p.1‖ ≤ R + ‖w‖ ∧ ‖p.2‖ ≤ R + ‖w‖} := ⟨by linarith, by linarith⟩
  rw [← C4zb.preimage_box] at hB
  exact hB

end C4primeR6b
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
end C4primeR6bPart


section C4primeR6dPart
/-! # C4primeR6d: R6 steps (d)+(e) for C4' (UNIFORM EXPONENT, a STRONGER assumption than C4).
For 0 < Im w < 1 the difference H_w := F_T − F_T' at (a − w, a + w; s0, s1) vanishes for a.e. (a, s0, s1):
(d) every real C_c^∞ triple tensor pairing of H_w equals ∫ φ(a)·smeared(H)(a, w) da (Fubini) = 0 by R5;
(e) MeasurableEquiv.prodAssoc moves H_w to (ℝ × Space) × Space, C4primeR6.ae_zero_of_triple_tensor applies. -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
namespace C4primeR6d
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open scoped ContDiff

theorem box_data {g0 g1 : Space → ℝ} (hg0 : Continuous g0) (hg0c : HasCompactSupport g0)
    (hg1 : Continuous g1) (hg1c : HasCompactSupport g1) :
    ∃ Rg Cg : ℝ, 0 ≤ Rg ∧ 0 ≤ Cg ∧ (∀ s : Space × Space, ‖((g0 s.1 : ℂ)) * (g1 s.2 : ℂ)‖ ≤ Cg) ∧
      (∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
        (g0 s.1 : ℂ) * (g1 s.2 : ℂ) = 0) := by
  have hb0 : ∃ C, ∀ x, ‖g0 x‖ ≤ C := by
    first
      | exact hg0.bounded_above_of_compact_support hg0c
      | exact hg0c.exists_bound_of_continuous hg0
  have hb1 : ∃ C, ∀ x, ‖g1 x‖ ≤ C := by
    first
      | exact hg1.bounded_above_of_compact_support hg1c
      | exact hg1c.exists_bound_of_continuous hg1
  obtain ⟨C0, hC0⟩ := hb0
  obtain ⟨C1, hC1⟩ := hb1
  obtain ⟨R0, hR0⟩ := hg0c.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R1, hR1⟩ := hg1c.isCompact.isBounded.subset_closedBall 0
  refine ⟨max (max R0 R1) 0, max C0 0 * max C1 0, le_max_right _ _,
    mul_nonneg (le_max_right _ _) (le_max_right _ _), ?_, ?_⟩
  · intro s
    rw [norm_mul, Complex.norm_real, Complex.norm_real]
    exact mul_le_mul ((hC0 _).trans (le_max_left _ _)) ((hC1 _).trans (le_max_left _ _)) (norm_nonneg _)
      (le_max_right _ _)
  · intro s hs
    rw [C4zb.preimage_box] at hs
    simp only [Set.mem_setOf_eq, not_and_or, not_le] at hs
    rcases hs with hs | hs
    · have : s.1 ∉ tsupport g0 := fun h => by
        have := hR0 h
        rw [Metric.mem_closedBall, dist_zero_right] at this
        linarith [le_max_left (max R0 R1) 0, le_max_left R0 R1]
      simp [image_eq_zero_of_notMem_tsupport this]
    · have : s.2 ∉ tsupport g1 := fun h => by
        have := hR1 h
        rw [Metric.mem_closedBall, dist_zero_right] at this
        linarith [le_max_left (max R0 R1) 0, le_max_right R0 R1]
      simp [image_eq_zero_of_notMem_tsupport this]

theorem diff_ae_zero {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} {order' : ℕ → ℕ} (T' : Hierarchy C') (hP' : T'.Properties order')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    {w : ℂ} (hw0 : 0 < w.im) (hw1 : w.im < 1) :
    ∀ᵐ q ∂((volume : Measure ℝ).prod ((volume : Measure Space).prod volume)),
      T.continuation v ![(q.1 : ℂ) - w, (q.1 : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (q.2.1, q.2.2)) -
        T'.continuation v' ![(q.1 : ℂ) - w, (q.1 : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (q.2.1, q.2.2)) = 0 := by
  set Hd : ℝ × (Space × Space) → ℂ := fun q =>
    T.continuation v ![(q.1 : ℂ) - w, (q.1 : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (q.2.1, q.2.2)) -
      T'.continuation v' ![(q.1 : ℂ) - w, (q.1 : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (q.2.1, q.2.2)) with hHd
  have hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2) :=
    fun s => hP.reconstruction.analytic v s
  have hana' : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T'.continuation v' z s) (Hierarchy.orderedTube 2) :=
    fun s => hP'.reconstruction.analytic v' s
  have hloc : LocallyIntegrable Hd ((volume : Measure ℝ).prod ((volume : Measure Space).prod volume)) :=
    (C4primeR6b.Hw_locallyIntegrable T v hana (hA 2 v).1 (hA 2 v).2 hw0).sub
      (C4primeR6b.Hw_locallyIntegrable T' v' hana' (hA' 2 v').1 (hA' 2 v').2 hw0)
  let e : (ℝ × Space) × Space ≃ᵐ ℝ × (Space × Space) := MeasurableEquiv.prodAssoc
  have hmp : MeasurePreserving e (((volume : Measure ℝ).prod (volume : Measure Space)).prod volume)
      ((volume : Measure ℝ).prod ((volume : Measure Space).prod volume)) :=
    measurePreserving_prodAssoc _ _ _
  have he : Continuous (e : (ℝ × Space) × Space → ℝ × (Space × Space)) := by
    first
      | (show Continuous fun p : (ℝ × Space) × Space => (p.1.1, (p.1.2, p.2))
         fun_prop)
      | exact (Homeomorph.prodAssoc ℝ Space Space).continuous
  have hloc' : LocallyIntegrable (fun p => Hd (e p))
      (((volume : Measure ℝ).prod (volume : Measure Space)).prod volume) := by
    rw [locallyIntegrable_iff]
    intro k hk
    have h1 := hloc.integrableOn_isCompact (hk.image he)
    have h2 := (hmp.integrableOn_comp_preimage e.measurableEmbedding).2 h1
    rwa [e.preimage_image] at h2
  -- (d): every triple tensor pairing vanishes
  have hR5 : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ g0 : Space → ℝ, ContDiff ℝ ∞ g0 → HasCompactSupport g0 →
      ∀ g1 : Space → ℝ, ContDiff ℝ ∞ g1 → HasCompactSupport g1 →
        ∫ q, (φ q.1 * (g0 q.2.1 * g1 q.2.2)) • Hd q
          ∂((volume : Measure ℝ).prod ((volume : Measure Space).prod volume)) = 0 := by
    intro φ hφ hφc g0 hg0 hg0c g1 hg1 hg1c
    obtain ⟨Rg, Cg, hRg, hCg, hg, hgB⟩ := box_data hg0.continuous hg0c hg1.continuous hg1c
    have hc0 : ContDiff ℝ ∞ (fun s => (g0 s : ℂ)) := by
      first
        | exact Complex.ofRealCLM.contDiff.comp hg0
        | fun_prop
    have hc1 : ContDiff ℝ ∞ (fun s => (g1 s : ℂ)) := by
      first
        | exact Complex.ofRealCLM.contDiff.comp hg1
        | fun_prop
    have hae := C4primeR5.smeared_diff_ae_strip_zero_unif T hP T' hP' hA hA' v v' hW
      (fun s => (g0 s : ℂ)) (fun s => (g1 s : ℂ)) hc0 hg0c.ofReal hc1 hg1c.ofReal hRg hCg hg hgB
      (h := (w.im + 1) / 2) (by linarith) (by linarith)
    have htc : HasCompactSupport (fun q : ℝ × (Space × Space) => φ q.1 * (g0 q.2.1 * g1 q.2.2)) :=
      C4primeR6.tensor_hasCompactSupport φ (fun s : Space × Space => g0 s.1 * g1 s.2) hφc
        (C4primeR6.tensor_hasCompactSupport g0 g1 hg0c hg1c)
    have htcont : Continuous (fun q : ℝ × (Space × Space) => φ q.1 * (g0 q.2.1 * g1 q.2.2)) := by
      have := hφ.continuous; have := hg0.continuous; have := hg1.continuous
      fun_prop
    have hint : Integrable (fun q : ℝ × (Space × Space) => (φ q.1 * (g0 q.2.1 * g1 q.2.2)) • Hd q)
        ((volume : Measure ℝ).prod ((volume : Measure Space).prod volume)) :=
      hloc.integrable_smul_left_of_hasCompactSupport htcont htc
    rw [integral_prod _ hint]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with a ha
    have hz := ha w hw0 (by linarith)
    have hin : ∫ s : Space × Space, (φ (a, s).1 * (g0 (a, s).2.1 * g1 (a, s).2.2)) • Hd (a, s)
          ∂((volume : Measure Space).prod volume) =
        (φ a : ℂ) * C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
          (fun s => (g0 s : ℂ)) (fun s => (g1 s : ℂ)) a w := by
      simp only [C4sd.smeared, hHd]
      first
        | rw [← integral_const_mul]
        | rw [← integral_mul_left]
      congr 1
      funext s
      rw [Complex.real_smul]
      push_cast
      ring
    exact hin.trans (by rw [hz, mul_zero]; first | rfl | simp)
  have htt := C4primeR6.ae_zero_of_triple_tensor (fun p => Hd (e p)) hloc' (by
    intro φ hφ hφc g0 hg0 hg0c g1 hg1 hg1c
    have h := hmp.integral_comp e.measurableEmbedding
      (fun q : ℝ × (Space × Space) => (φ q.1 * (g0 q.2.1 * g1 q.2.2)) • Hd q)
    have h2 : ∫ p, (φ p.1.1 * (g0 p.1.2 * g1 p.2)) • Hd (e p)
        ∂(((volume : Measure ℝ).prod (volume : Measure Space)).prod volume) = 0 :=
      h.trans (hR5 φ hφ hφc g0 hg0 hg0c g1 hg1 hg1c)
    refine Eq.trans ?_ h2
    congr 1
    funext p
    show ((φ p.1.1 * g0 p.1.2) * g1 p.2) • Hd (e p) = (φ p.1.1 * (g0 p.1.2 * g1 p.2)) • Hd (e p)
    rw [mul_assoc])
  rw [← hmp.map_eq]
  exact (e.measurableEmbedding.ae_map_iff).2 htt

end C4primeR6d
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
end C4primeR6dPart

section C4primeR7Part
/-! # C4primeR7 — R7 for C4' (uniform exponent): from R6's a.e. vanishing (`C4primeR6d.diff_ae_zero`) to equality
of the two n = 2 continuations on the whole ordered tube, for EVERY spatial configuration.
Route (all analytic steps 1-D): entire in ζ (q8_zeta_entire) + a.e.-real ⇒ all ζ (q8_entire_zero_ae_param), countably
many w = i(1/4 + 1/(k+2)) (ae_all_iff), identity theorem in w on the upper half plane, Euclidean points for a.e. s ⇒
every s (q8_euclid_ae_to_all), then q8_tube_zero for each s. -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
namespace C4primeR7
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology

theorem shear_eq (ζ w : ℂ) :
    (fun i : Fin 2 => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) = ![ζ - w, ζ + w] := by
  funext i
  fin_cases i
  · first | (simp [sub_eq_add_neg]; done) | (simp; ring) | (show ζ + -1 * w = ζ - w; ring)
  · first | (simp; done) | (simp; ring) | (show ζ + 1 * w = ζ + w; ring)

theorem freq_seq (f : ℂ → ℂ) (c : ℂ) (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0)) (hne : ∀ k, ρ k ≠ 0)
    (h : ∀ k, f (c + ((ρ k : ℝ) : ℂ) * Complex.I) = 0) :
    ∃ᶠ z in 𝓝[≠] c, f z = 0 := by
  have h3 : Tendsto (fun k => c + ((ρ k : ℝ) : ℂ) * Complex.I) atTop
      (𝓝 (c + ((0 : ℝ) : ℂ) * Complex.I)) :=
    (((Complex.continuous_ofReal.tendsto 0).comp hρ).mul_const Complex.I).const_add c
  have ht : Tendsto (fun k => c + ((ρ k : ℝ) : ℂ) * Complex.I) atTop (𝓝[≠] c) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · convert h3 using 2
      simp
    · refine Eventually.of_forall fun k => ?_
      show c + ((ρ k : ℝ) : ℂ) * Complex.I ≠ c
      intro heq
      have h0 : ((ρ k : ℝ) : ℂ) * Complex.I = 0 := by linear_combination heq
      rcases mul_eq_zero.1 h0 with h' | h'
      · exact hne k (Complex.ofReal_eq_zero.1 h')
      · exact Complex.I_ne_zero h'
  exact ht.frequently (Frequently.of_forall h)

/-- Step 1: for `w = iρ`, `0 < ρ < 1`: for a.e. spatial pair, the difference vanishes for ALL complex centres ζ. -/
theorem ae_zero_all_zeta {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} {order' : ℕ → ℕ} (T' : Hierarchy C') (hP' : T'.Properties order')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᵐ p ∂((volume : Measure Space).prod (volume : Measure Space)), ∀ ζ : ℂ,
      T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * ((ρ : ℂ) * Complex.I))
          (MeasurableEquiv.finTwoArrow.symm p) -
        T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * ((ρ : ℂ) * Complex.I))
          (MeasurableEquiv.finTwoArrow.symm p) = 0 := by
  have hw0 : 0 < ((ρ : ℂ) * Complex.I).im := by simpa using hρ0
  have hw1 : ((ρ : ℂ) * Complex.I).im < 1 := by simpa using hρ1
  have h := C4primeR6d.diff_ae_zero T hP T' hP' hA hA' v v' hW hw0 hw1
  have hs := (Measure.measurePreserving_swap (μ := (volume : Measure Space).prod (volume : Measure Space))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h
  refine q8_entire_zero_ae_param ((volume : Measure Space).prod (volume : Measure Space))
    (fun z p => T.continuation v (fun i => z + (![-1, 1] : Fin 2 → ℂ) i * ((ρ : ℂ) * Complex.I))
        (MeasurableEquiv.finTwoArrow.symm p) -
      T'.continuation v' (fun i => z + (![-1, 1] : Fin 2 → ℂ) i * ((ρ : ℂ) * Complex.I))
        (MeasurableEquiv.finTwoArrow.symm p))
    (fun p => (q8_zeta_entire T hP.reconstruction v _ _ hw0).sub
      (q8_zeta_entire T' hP'.reconstruction v' _ _ hw0)) ?_
  filter_upwards [hs] with x hx
  show T.continuation v (fun i => (x.2 : ℂ) + (![-1, 1] : Fin 2 → ℂ) i * ((ρ : ℂ) * Complex.I))
        (MeasurableEquiv.finTwoArrow.symm x.1) -
      T'.continuation v' (fun i => (x.2 : ℂ) + (![-1, 1] : Fin 2 → ℂ) i * ((ρ : ℂ) * Complex.I))
        (MeasurableEquiv.finTwoArrow.symm x.1) = 0
  rw [shear_eq]
  exact hx

/-- Step 2: for a.e. spatial pair, the difference vanishes on the whole tube (shear coordinates). -/
theorem ae_zero_tube {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} {order' : ℕ → ℕ} (T' : Hierarchy C') (hP' : T'.Properties order')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    ∀ᵐ p ∂((volume : Measure Space).prod (volume : Measure Space)), ∀ ζ w : ℂ, 0 < w.im →
      T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) (MeasurableEquiv.finTwoArrow.symm p) -
        T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)
          (MeasurableEquiv.finTwoArrow.symm p) = 0 := by
  set ρ : ℕ → ℝ := fun k => 1 / ((k + 2 : ℕ) : ℝ) with hρdef
  have hρ0 : ∀ k, 0 < ρ k := fun k => by
    show (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ)
    positivity
  have hρle : ∀ k, ρ k ≤ 1 / 2 := fun k => by
    show 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hall : ∀ k : ℕ, ∀ᵐ p ∂((volume : Measure Space).prod (volume : Measure Space)), ∀ ζ : ℂ,
      T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * (((1 / 4 + ρ k : ℝ) : ℂ) * Complex.I))
          (MeasurableEquiv.finTwoArrow.symm p) -
        T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * (((1 / 4 + ρ k : ℝ) : ℂ) * Complex.I))
          (MeasurableEquiv.finTwoArrow.symm p) = 0 :=
    fun k => ae_zero_all_zeta T hP T' hP' hA hA' v v' hW (by linarith [hρ0 k]) (by linarith [hρle k])
  filter_upwards [ae_all_iff.2 hall] with p hp
  intro ζ w hw
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (fun w : ℂ =>
      T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) (MeasurableEquiv.finTwoArrow.symm p) -
        T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)
          (MeasurableEquiv.finTwoArrow.symm p)) {w : ℂ | 0 < w.im} :=
    (q8_w_holomorphic T hP.reconstruction v _ ζ).sub (q8_w_holomorphic T' hP'.reconstruction v' _ ζ)
  have hlim : Tendsto ρ atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
  have hfreq := freq_seq (fun w : ℂ =>
      T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) (MeasurableEquiv.finTwoArrow.symm p) -
        T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)
          (MeasurableEquiv.finTwoArrow.symm p)) (((1 / 4 : ℝ) : ℂ) * Complex.I) ρ hlim
    (fun k => (hρ0 k).ne') (fun k => by
      have e : ((1 / 4 : ℝ) : ℂ) * Complex.I + ((ρ k : ℝ) : ℂ) * Complex.I =
          ((1 / 4 + ρ k : ℝ) : ℂ) * Complex.I := by push_cast; ring
      show T.continuation v _ _ - T'.continuation v' _ _ = 0
      rw [e]
      exact hp k ζ)
  have hconv : Convex ℝ {w : ℂ | 0 < w.im} := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.im := hx
    have hy' : 0 < y.im := hy
    show 0 < (a • x + b • y).im
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]
      linarith
    · have h1 := mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hx'
      nlinarith [mul_nonneg hb hy'.le]
  have hmem : ((1 / 4 : ℝ) : ℂ) * Complex.I ∈ {w : ℂ | 0 < w.im} := by
    show (0 : ℝ) < (((1 / 4 : ℝ) : ℂ) * Complex.I).im
    rw [Complex.mul_I_im, Complex.ofReal_re]
    norm_num
  have hEq := (hd.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconv.isPreconnected hmem hfreq
  exact hEq hw

/-- **R7 for C4' (uniform exponent)**: the C4' target conclusion. -/
theorem continuation_eq {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} {order' : ℕ → ℕ} (T' : Hierarchy C') (hP' : T'.Properties order')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    ∀ z ∈ Hierarchy.orderedTube 2, ∀ s : Fin 2 → Space, T.continuation v z s = T'.continuation v' z s := by
  have hae := ae_zero_tube T hP T' hP' hA hA' v v' hW
  have hae' : ∀ᵐ p : Space × Space, ∀ ζ w : ℂ, 0 < w.im →
      T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) (MeasurableEquiv.finTwoArrow.symm p) -
        T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)
          (MeasurableEquiv.finTwoArrow.symm p) = 0 := hae
  have heu : ∀ t : Fin 2 → ℝ, StrictMono t → ∀ s : Fin 2 → Space,
      T.continuation v (fun i => (t i : ℂ) * Complex.I) s =
        T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s := by
    intro t ht
    apply q8_euclid_ae_to_all T hP.reconstruction T' hP'.reconstruction v v' t ht
    have h2 := (MeasureTheory.volume_preserving_finTwoArrow Space).quasiMeasurePreserving.ae hae'
    filter_upwards [h2] with s hs
    have ht01 : t 0 < t 1 := ht (show (0 : Fin 2) < 1 by decide)
    have hz : (fun i => (t i : ℂ) * Complex.I) = fun i : Fin 2 =>
        (((t 0 + t 1) / 2 : ℝ) : ℂ) * Complex.I +
          (![-1, 1] : Fin 2 → ℂ) i * ((((t 1 - t 0) / 2 : ℝ) : ℂ) * Complex.I) := by
      funext i
      fin_cases i
      · first | (show ((t 0 : ℝ) : ℂ) * Complex.I = (((t 0 + t 1) / 2 : ℝ) : ℂ) * Complex.I + (-1) * ((((t 1 - t 0) / 2 : ℝ) : ℂ) * Complex.I); push_cast; ring) | (simp; done) | (simp; ring) | (push_cast; simp; ring)
      · first | (show ((t 1 : ℝ) : ℂ) * Complex.I = (((t 0 + t 1) / 2 : ℝ) : ℂ) * Complex.I + 1 * ((((t 1 - t 0) / 2 : ℝ) : ℂ) * Complex.I); push_cast; ring) | (simp; done) | (simp; ring) | (push_cast; simp; ring)
    have hpos : 0 < ((((t 1 - t 0) / 2 : ℝ) : ℂ) * Complex.I).im := by
      rw [Complex.mul_I_im, Complex.ofReal_re]
      linarith
    have h1 := hs ((((t 0 + t 1) / 2 : ℝ) : ℂ) * Complex.I) ((((t 1 - t 0) / 2 : ℝ) : ℂ) * Complex.I) hpos
    rw [MeasurableEquiv.symm_apply_apply] at h1
    rw [hz]
    exact sub_eq_zero.1 h1
  intro z hz s
  have h0 := q8_tube_zero (fun z => T.continuation v z s - T'.continuation v' z s)
    ((hP.reconstruction.analytic v s).sub (hP'.reconstruction.analytic v' s)) (by
      intro ζ w hζ hw hwi
      have ht : StrictMono (![ζ.im - w.im, ζ.im + w.im] : Fin 2 → ℝ) := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        fin_cases i
        show ζ.im - w.im < ζ.im + w.im
        linarith
      have he := heu _ ht s
      have hz' : (fun i : Fin 2 => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) =
          fun i => (((![ζ.im - w.im, ζ.im + w.im] : Fin 2 → ℝ) i : ℝ) : ℂ) * Complex.I := by
        funext i
        apply Complex.ext <;> fin_cases i <;>
          first | (simp [hζ, hw]; done) | (simp [hζ, hw]; ring) | (simp [hζ, hw]; linarith)
      show T.continuation v _ s - T'.continuation v' _ s = 0
      rw [hz', he, sub_self])
  have hm : StrictMono fun i => (z i).im := hz
  have h01 : (z 0).im < (z 1).im := hm (show (0 : Fin 2) < 1 by decide)
  have hw : 0 < ((z 1 - z 0) / 2).im := by
    first | (simp; linarith) | (simp [Complex.div_im]; linarith) | (norm_num [Complex.div_im]; linarith)
  have hzz : z = fun i : Fin 2 => (z 0 + z 1) / 2 + (![-1, 1] : Fin 2 → ℂ) i * ((z 1 - z 0) / 2) := by
    funext i
    fin_cases i
    · first | (show z 0 = (z 0 + z 1) / 2 + (-1) * ((z 1 - z 0) / 2); ring) | (simp; done) | (simp; ring)
    · first | (show z 1 = (z 0 + z 1) / 2 + 1 * ((z 1 - z 0) / 2); ring) | (simp; done) | (simp; ring)
  have h1 := h0 ((z 0 + z 1) / 2) ((z 1 - z 0) / 2) hw
  rw [hzz]
  exact sub_eq_zero.1 h1

end C4primeR7
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
end C4primeR7Part

#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4primeR7.continuation_eq

section C4primeFinalPart
/-! # C4' (uniform exponent) — final theorem: the frozen C4' target (close-prime/C4-target.lean, verbatim),
proved by R7 (`C4primeR7.continuation_eq`). C4' is a STRONGER assumption than C4 ((A)(b) has one exponent N for all R). -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.Hierarchy

theorem c4prime_uniform_exponent_n2_continuation_eq {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} {order' : ℕ → ℕ} (T' : Hierarchy C') (hP' : T'.Properties order')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    ∀ z ∈ orderedTube 2, ∀ s : Fin 2 → Space, T.continuation v z s = T'.continuation v' z s
 :=
  C4primeR7.continuation_eq T hP T' hP' hA hA' v v' hW

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
end C4primeFinalPart


section C5S1aPart
/-! # C5 S1 part a (UNDER C4' (uniform exponent), a STRONGER assumption than C4): bare-function versions of the
five Q8 lemmas through which the C4' chain uses the second hierarchy T'. `G` replaces `T'.continuation v'`; only the
n = 2 facts the chain uses are assumed (holomorphy on orderedTube 2, boundary values, Euclidean continuity in space). -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
namespace C5S1

theorem zeta_entire_G (G : (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ)
    (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => G z s) (Hierarchy.orderedTube 2))
    (s : Hierarchy.OPESpacePoints 2) (w : ℂ) (hw : 0 < w.im) :
    Differentiable ℂ (fun ζ : ℂ => G (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s) := by
  have h : DifferentiableOn ℂ
      (fun ζ : ℂ => G (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s) Set.univ :=
    (hGa s).comp (q8_shear_differentiable_zeta w).differentiableOn
      (fun ζ _ => q8_mem_orderedTube2 ζ w hw)
  exact differentiableOn_univ.mp h

theorem w_holomorphic_G (G : (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ)
    (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => G z s) (Hierarchy.orderedTube 2))
    (s : Hierarchy.OPESpacePoints 2) (ζ : ℂ) :
    DifferentiableOn ℂ (fun w : ℂ => G (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s)
      {w : ℂ | 0 < w.im} :=
  (hGa s).comp (q8_shear_differentiable_w ζ).differentiableOn
    (fun w hw => q8_mem_orderedTube2 ζ w hw)

theorem boundary_diff_G {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 2 → T.Tag) (G : (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ)
    (hGb : ∀ (height : Fin 2 → ℝ), StrictMono height → ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, G (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests)))
    (height : Fin 2 → ℝ) (hh : StrictMono height) (tests : Fin 2 → TestFunction) :
    Tendsto (fun r =>
      (∫ x : Points 2, T.continuation v (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) -
      ∫ x : Points 2, G (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 0) := by
  have h := (hR.boundary v height hh tests).sub (hGb height hh tests)
  rw [sub_self] at h
  exact h

theorem euclid_ae_to_all_G {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 2 → T.Tag) (G : (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ)
    (hGc : ∀ t : Fin 2 → ℝ, StrictMono t →
      Continuous (fun s : Fin 2 → Space => G (fun i => (t i : ℂ) * Complex.I) s))
    (t : Fin 2 → ℝ) (ht : StrictMono t)
    (h : ∀ᵐ s : Fin 2 → Space, T.continuation v (fun i => (t i : ℂ) * Complex.I) s =
      G (fun i => (t i : ℂ) * Complex.I) s) :
    ∀ s : Fin 2 → Space, T.continuation v (fun i => (t i : ℂ) * Complex.I) s =
      G (fun i => (t i : ℂ) * Complex.I) s := by
  have hE := ((q8_euclid_continuous T hR v t ht).ae_eq_iff_eq volume (hGc t ht)).1 h
  exact fun s => congrFun hE s

end C5S1
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
end C5S1aPart

#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.zeta_entire_G
#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.w_holomorphic_G
#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.boundary_diff_G
#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.euclid_ae_to_all_G

section C5S1bPart
/-! # C5 S1 part b (UNDER C4' (uniform exponent)): T'' = T with its continuation replaced by `FW` at n = 2
(and unchanged for n ≠ 2). Lemmas of the C4' chain that use only explicit facts about `T'.continuation v'` then
apply to T'' verbatim; `(swapCont T FW).continuation v z s = FW v z s` holds by `rfl`. -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
namespace C5S1

/-- `FW` at two points, `T.continuation` otherwise. -/
noncomputable def Gext {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (FW : (Fin 2 → T.Tag) → (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ) :
    {n : ℕ} → (Fin n → T.Tag) → (Fin n → ℂ) → (Fin n → Space) → ℂ
  | 2, v, z, s => FW v z s
  | _, v, z, s => T.continuation v z s

/-- The hierarchy `T` with its continuation swapped for `Gext T FW`. -/
noncomputable def swapCont {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (FW : (Fin 2 → T.Tag) → (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ) : Hierarchy C :=
  { T with continuation := Gext T FW }

theorem swapCont_tag {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (FW : (Fin 2 → T.Tag) → (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ) :
    (swapCont T FW).Tag = T.Tag := rfl

theorem swapCont_two {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (FW : (Fin 2 → T.Tag) → (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ)
    (v : Fin 2 → T.Tag) (z : Fin 2 → ℂ) (s : Fin 2 → Space) :
    (swapCont T FW).continuation v z s = FW v z s := rfl

theorem swapCont_ne {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (FW : (Fin 2 → T.Tag) → (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ) :
    ∀ {n : ℕ}, n ≠ 2 → ∀ (v : Fin n → T.Tag) (z : Fin n → ℂ) (s : Fin n → Space),
      (swapCont T FW).continuation v z s = T.continuation v z s
  | 0, _, _, _, _ => rfl
  | 1, _, _, _, _ => rfl
  | 2, h, _, _, _ => absurd rfl h
  | _ + 3, _, _, _, _ => rfl

theorem swapCont_theory {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (FW : (Fin 2 → T.Tag) → (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ) :
    (swapCont T FW).theory = T.theory := rfl

end C5S1
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
end C5S1bPart

#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.swapCont_two
#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.swapCont_ne

section C5S1cPart
/-! # C5 S1 part c/d (UNDER C4' (uniform exponent), a STRONGER assumption than C4): copies `_G` of the 13 C4'
chain lemmas that took `(hP' : T'.Properties order')`; each now takes only three n = 2 facts about
`T'.continuation v'` (holomorphy on orderedTube 2, boundary values, Euclidean continuity in space). Bodies are the
originals with the T' uses of hP' rerouted through the part-a lemmas. Final: `C5S1.continuation_eq_FW`. -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Complex Filter Topology

theorem boundary_diff_G2 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hGb : ∀ (height : Fin 2 → ℝ), StrictMono height → ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)))
    (height : Fin 2 → ℝ) (hh : StrictMono height) (tests : Fin 2 → TestFunction)
    (hW : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
      T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    Tendsto (fun r =>
      (∫ x : Points 2, T.continuation v (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) -
      ∫ x : Points 2, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 0) := by
  have h := (hR.boundary v height hh tests).sub (hGb height hh tests)
  rw [hW, sub_self] at h
  exact h

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4pl
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex
open OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4pl
open scoped ContDiff in
theorem integrable_of_properties_G {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    {r : ℝ} (hr : 0 < r) (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Icc (-R0) R0 ×ˢ Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    Integrable (fun q : (ℝ × Space) × (ℝ × Space) =>
        T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2)))
      (((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume)) :=
  C4si.integrable_of_A T v (fun s => hGa s) (hA 2 v).1 (hA 2 v).2 hr R0
    t0 t1 g0 g1 hCt hCg ht htK hg hgB ht0 ht1 hg0 hg1
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4pl

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4pm
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex
open OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4pm
open scoped ContDiff in
theorem integral_eq_smeared_pairing_of_properties_G {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    {r : ℝ} (hr : 0 < r) (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Icc (-R0) R0 ×ˢ Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    ∫ q : (ℝ × Space) × (ℝ × Space),
        T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))
        ∂(((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume))
      = ∫ τ : ℝ × ℝ, (∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) *
          (t0 τ.1 * t1 τ.2) ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [integral_regroup (volume : Measure ℝ) (volume : Measure Space) (volume : Measure ℝ) (volume : Measure Space) _
    (OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4pl.integrable_of_properties_G T hA v hGa hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB ht0 ht1 hg0 hg1)]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  ring
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4pm

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Complex Filter Topology
open scoped ContDiff in
theorem c4pv_product_boundary_diff_G {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hGb : ∀ (height : Fin 2 → ℝ), StrictMono height → ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)))
    (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ)
    (h0 : ContDiff ℝ ∞ (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (hc0 : HasCompactSupport (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (h1 : ContDiff ℝ ∞ (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hc1 : HasCompactSupport (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    Tendsto (fun r : ℝ =>
      (∫ q : (ℝ × Space) × (ℝ × Space),
        T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))
        ∂(((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume))) -
      ∫ q : (ℝ × Space) × (ℝ × Space),
        T'.continuation v' ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))
        ∂(((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume)))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨φ0, hφ0⟩ := q7_pull_test (fun p : ℝ × Space => t0 p.1 * g0 p.2) h0 hc0
  obtain ⟨φ1, hφ1⟩ := q7_pull_test (fun p : ℝ × Space => t1 p.1 * g1 p.2) h1 hc1
  have key := OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.boundary_diff_G2 T hR T' v v' hGb (![-1, 1] : Fin 2 → ℝ) q8_height_strictMono ![φ0, φ1]
    (hW ![φ0, φ1])
  refine key.congr (fun r => ?_)
  beta_reduce
  rw [c4pu_boundary_integral_eq T v r φ0 φ1 t0 t1 g0 g1 (fun y => hφ0 y) (fun y => hφ1 y),
    c4pu_boundary_integral_eq T' v' r φ0 φ1 t0 t1 g0 g1 (fun y => hφ0 y) (fun y => hφ1 y)]
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Complex Filter Topology
open scoped ContDiff in
theorem c4pw_smeared_diff_tendsto_G {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T'.continuation v' z s) (Hierarchy.orderedTube 2))
    (hGb : ∀ (height : Fin 2 → ℝ), StrictMono height → ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)))
    (hGc : ∀ t : Fin 2 → ℝ, StrictMono t →
      Continuous (fun s : Fin 2 → Space => T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s))
    (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Set.Icc (-R0) R0 ×ˢ Set.Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1)
    (h0 : ContDiff ℝ ∞ (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (hc0 : HasCompactSupport (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (h1 : ContDiff ℝ ∞ (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hc1 : HasCompactSupport (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    (hI : ∀ r : ℝ, 0 < r → Integrable (fun τ : ℝ × ℝ => (∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2))
          ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    (hI' : ∀ r : ℝ, 0 < r → Integrable (fun τ : ℝ × ℝ => (∫ s : Space × Space,
            T'.continuation v' ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2))
          ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    Tendsto (fun r : ℝ => ∫ τ : ℝ × ℝ,
        ((∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) -
          ∫ s : Space × Space,
            T'.continuation v' ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) (𝓝[>] 0) (𝓝 0) := by
  refine (OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.c4pv_product_boundary_diff_G T hP.reconstruction T' v v' hGb t0 t1 g0 g1
    h0 hc0 h1 hc1 hW).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr0
  have hr : (0 : ℝ) < r := hr0
  have hgB' : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0 := by
    intro s hs
    refine hgB s (fun hm => hs ?_)
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hm ⊢
    intro i
    linarith [hm i]
  try beta_reduce
  rw [C4pm.integral_eq_smeared_pairing_of_properties T hP hA v hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB'
      ht0 ht1 hg0 hg1,
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4pm.integral_eq_smeared_pairing_of_properties_G T' hA' v' hGa hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB'
      ht0 ht1 hg0 hg1,
    ← integral_sub (hI r hr) (hI' r hr)]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  try beta_reduce
  ring
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Complex Filter Topology
open scoped ContDiff in
theorem c4px_integrable_tau_G {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2)) {r : ℝ} (hr : 0 < r)
    (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Set.Icc (-R0) R0 ×ˢ Set.Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    Integrable (fun τ : ℝ × ℝ => (∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2))
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hgB' : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0 := by
    intro s hs
    refine hgB s (fun hm => hs ?_)
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hm ⊢
    intro i
    linarith [hm i]
  have hG := OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4pl.integrable_of_properties_G T hA v hGa hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB'
    ht0 ht1 hg0 hg1
  have hmp := C4zr.measurePreserving_shuffle (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure Space) (volume : Measure Space)
  have hint := (hmp.integrable_comp hG.aestronglyMeasurable).2 hG
  refine hint.integral_prod_left.congr (ae_of_all _ fun τ => ?_)
  try beta_reduce
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  try beta_reduce
  try simp only [Function.comp_apply]
  ring
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Complex Filter Topology
open scoped ContDiff in
theorem c4px_smeared_diff_tendsto_G {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T'.continuation v' z s) (Hierarchy.orderedTube 2))
    (hGb : ∀ (height : Fin 2 → ℝ), StrictMono height → ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)))
    (hGc : ∀ t : Fin 2 → ℝ, StrictMono t →
      Continuous (fun s : Fin 2 → Space => T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s))
    (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Set.Icc (-R0) R0 ×ˢ Set.Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1)
    (h0 : ContDiff ℝ ∞ (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (hc0 : HasCompactSupport (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (h1 : ContDiff ℝ ∞ (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hc1 : HasCompactSupport (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    Tendsto (fun r : ℝ => ∫ τ : ℝ × ℝ,
        ((∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) -
          ∫ s : Space × Space,
            T'.continuation v' ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) (𝓝[>] 0) (𝓝 0) := by
  exact OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.c4pw_smeared_diff_tendsto_G T hP T' hA hA' v v' hGa hGb hGc R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB
    ht0 ht1 hg0 hg1 h0 hc0 h1 hc1 hW
    (fun r hr => c4px_integrable_tau T hP hA v hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB ht0 ht1 hg0 hg1)
    (fun r hr => OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.c4px_integrable_tau_G T' hA' v' hGa hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB ht0 ht1 hg0 hg1)
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4hi
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4hi
open scoped ContDiff in
theorem hlim_of_A_G {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T'.continuation v' z s) (Hierarchy.orderedTube 2))
    (hGb : ∀ (height : Fin 2 → ℝ), StrictMono height → ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)))
    (hGc : ∀ t : Fin 2 → ℝ, StrictMono t →
      Continuous (fun s : Fin 2 → Space => T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s))
    (g0 g1 : Space → ℂ) (hg0s : ContDiff ℝ ∞ g0) (hg0c : HasCompactSupport g0)
    (hg1s : ContDiff ℝ ∞ g1) (hg1c : HasCompactSupport g1)
    {Rg Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
      g0 s.1 * g1 s.2 = 0)
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    ∀ t0 ∈ C4e13.factorClass, ∀ t1 ∈ C4e13.factorClass,
      Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ,
        C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1
          ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I) * ((t0 q.1 * t1 q.2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  intro t0 ht0 t1 ht1
  obtain ⟨R0, Ct, hCt, ht, htKc, htK, hgB0, m0, m1⟩ := data_of_factorClass ht0 ht1 g0 g1 Rg hgB
  have p0 := C4tp.prod_test_of_factorClass ht0 hg0s hg0c
  have p1 := C4tp.prod_test_of_factorClass ht1 hg1s hg1c
  have hg0m : Measurable g0 := hg0s.continuous.measurable
  have hg1m : Measurable g1 := hg1s.continuous.measurable
  have hdiff := OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.c4px_smeared_diff_tendsto_G T hP T' hA hA' v v' hGa hGb hGc R0 (fun x => (t0 x : ℂ))
    (fun x => (t1 x : ℂ)) g0 g1 hCt hCg ht htKc hg hgB0 m0 m1 hg0m hg1m p0.1 p0.2 p1.1 p1.2 hW
  have hI := hI_of_A T v (hA 2 v).2 R0 t0 t1 g0 g1 htK hg hgB0 hg0m hg1m
  have hI' := hI_of_A T' v' (hA' 2 v').2 R0 t0 t1 g0 g1 htK hg hgB0 hg0m hg1m
  exact C4hl.hlim_of_diff (volume : Measure Space)
    (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
    (fun z0 z1 s0 s1 => T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
    g0 g1 t0 t1 hI hI' hdiff
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4hi

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4hi
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4hi
open scoped ContDiff in
theorem hint_of_A_G {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T'.continuation v' z s) (Hierarchy.orderedTube 2))
    (hGb : ∀ (height : Fin 2 → ℝ), StrictMono height → ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)))
    (hGc : ∀ t : Fin 2 → ℝ, StrictMono t →
      Continuous (fun s : Fin 2 → Space => T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s))
    (g0 g1 : Space → ℂ) (hg0m : Measurable g0) (hg1m : Measurable g1)
    {Rg Cg : ℝ} (hCg : 0 ≤ Cg) (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
      g0 s.1 * g1 s.2 = 0) :
    ∀ y : ℝ, 0 < y → ∀ t0 ∈ C4e13.factorClass, ∀ t1 ∈ C4e13.factorClass,
      Integrable (fun q : ℝ × ℝ =>
        C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1
          ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I) * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) := by
  intro y hy t0 ht0 t1 ht1
  obtain ⟨R0, Ct, hCt, ht, htKc, htK, hgB0, m0, m1⟩ := data_of_factorClass ht0 ht1 g0 g1 Rg hgB
  have h1 := c4px_integrable_tau T hP hA v hy R0 (fun x => (t0 x : ℂ)) (fun x => (t1 x : ℂ)) g0 g1
    hCt hCg ht htKc hg hgB0 m0 m1 hg0m hg1m
  have h2 := OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.c4px_integrable_tau_G T' hA' v' hGa hy R0 (fun x => (t0 x : ℂ)) (fun x => (t1 x : ℂ)) g0 g1
    hCt hCg ht htKc hg hgB0 m0 m1 hg0m hg1m
  have hI := hI_of_A T v (hA 2 v).2 R0 t0 t1 g0 g1 htK hg hgB0 hg0m hg1m
  have hI' := hI_of_A T' v' (hA' 2 v').2 R0 t0 t1 g0 g1 htK hg hgB0 hg0m hg1m
  refine (h1.sub h2).congr (ae_of_all _ fun q => ?_)
  try simp only [Pi.sub_apply]
  try beta_reduce
  by_cases hq : t0 q.1 * t1 q.2 = 0
  · simp only [Pi.sub_apply, ← Complex.ofReal_mul, hq, Complex.ofReal_zero, mul_zero, sub_zero]
  · rw [C4sd.smeared_sub (volume : Measure Space)
        (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
        (fun z0 z1 s0 s1 => T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
        g0 g1 _ _
        (by rw [C4hl.coord_sub, C4hl.coord_add]; exact hI y hy q hq)
        (by rw [C4hl.coord_sub, C4hl.coord_add]; exact hI' y hy q hq)]
    unfold C4sd.smeared
    first
      | (rw [C4hl.coord_sub, C4hl.coord_add, Complex.ofReal_mul, sub_mul]; done)
      | (rw [C4hl.coord_sub, C4hl.coord_add, Complex.ofReal_mul, sub_mul]; rfl)
      | (simp only [C4hl.coord_sub, C4hl.coord_add, Complex.ofReal_mul, sub_mul])
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4hi

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR5
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4primeR5
open scoped ContDiff in
theorem smeared_diff_ae_strip_zero_unif_G {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T'.continuation v' z s) (Hierarchy.orderedTube 2))
    (hGb : ∀ (height : Fin 2 → ℝ), StrictMono height → ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)))
    (hGc : ∀ t : Fin 2 → ℝ, StrictMono t →
      Continuous (fun s : Fin 2 → Space => T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    (g0 g1 : Space → ℂ) (hg0s : ContDiff ℝ ∞ g0) (hg0c : HasCompactSupport g0)
    (hg1s : ContDiff ℝ ∞ g1) (hg1c : HasCompactSupport g1)
    {Rg Cg : ℝ} (hRg : 0 ≤ Rg) (hCg : 0 ≤ Cg) (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ Rg} →
      g0 s.1 * g1 s.2 = 0)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ∀ᵐ p ∂(volume : Measure ℝ), ∀ w : ℂ, 0 < w.im → w.im < h →
      C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 p w = 0 := by
  -- the uniform (A) of C4' implies the per-radius (A) used by R1-R3 and D2
  have hAo : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N) := by
    intro n u
    refine ⟨(hA n u).1, fun R => ?_⟩
    obtain ⟨N, hN⟩ := (hA n u).2
    obtain ⟨K, hK⟩ := hN R
    exact ⟨K, N, hK⟩
  have hAo' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N) := by
    intro n u
    refine ⟨(hA' n u).1, fun R => ?_⟩
    obtain ⟨N, hN⟩ := (hA' n u).2
    obtain ⟨K, hK⟩ := hN R
    exact ⟨K, N, hK⟩
  have hg0m : Measurable g0 := hg0s.continuous.measurable
  have hg1m : Measurable g1 := hg1s.continuous.measurable
  obtain ⟨N, hN⟩ := (hA 2 v).2
  obtain ⟨N', hN'⟩ := (hA' 2 v').2
  have hD2 := C4hd.hfm_hF_diff_of_A T v T' v'
    (fun s => hP.reconstruction.analytic v s) (hAo 2 v).1 (hAo 2 v).2
    (fun s => hGa s) (hAo' 2 v').1 (hAo' 2 v').2
    g0 g1 hg0m hg1m hRg hCg hg hgB
  have hint := OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4hi.hint_of_A_G T hP T' hAo hAo' v v' hGa hGb hGc g0 g1 hg0m hg1m hCg hg hgB
  have hlim := OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4hi.hlim_of_A_G T hP T' hAo hAo' v v' hGa hGb hGc g0 g1 hg0s hg0c hg1s hg1c hCg hg hgB hW
  have hmeas : ∀ w : ℂ, 0 < w.im → Measurable (fun a : ℝ => C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a w) := by
    intro w hw
    have hm := hD2.1.measurable.comp (measurable_id.prodMk (measurable_const (a := w)))
    have e : (fun a : ℝ => C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a w) =
        (fun a : ℝ => {w : ℂ | 0 < w.im}.indicator (C4sf.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1))) g0 g1 a) w) := by
      funext a
      exact (Set.indicator_of_mem (s := {w : ℂ | 0 < w.im}) hw _).symm
    rw [e]
    exact hm
  refine C4primeR4.ae_strip_zero_unif_smeared T v T' v' g0 g1 N N' hN hN' hmeas hCg hg hgB hg0m hg1m rfl
    hh0 hh1 hD2.1 ?_ ?_ ?_
  · intro p
    exact (hD2.2 p).congr (fun w hw => (Set.indicator_of_mem (s := {w : ℂ | 0 < w.im}) hw _).symm)
  · intro y hy t0 t1 a0 b0 a1 b1
    exact hint y hy t0 ⟨a0, b0⟩ t1 ⟨a1, b1⟩
  · intro t0 t1 a0 b0 a1 b1
    exact hlim t0 ⟨a0, b0⟩ t1 ⟨a1, b1⟩
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR5

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR6d
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4primeR6d
open scoped ContDiff in
theorem diff_ae_zero_G {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T'.continuation v' z s) (Hierarchy.orderedTube 2))
    (hGb : ∀ (height : Fin 2 → ℝ), StrictMono height → ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)))
    (hGc : ∀ t : Fin 2 → ℝ, StrictMono t →
      Continuous (fun s : Fin 2 → Space => T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    {w : ℂ} (hw0 : 0 < w.im) (hw1 : w.im < 1) :
    ∀ᵐ q ∂((volume : Measure ℝ).prod ((volume : Measure Space).prod volume)),
      T.continuation v ![(q.1 : ℂ) - w, (q.1 : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (q.2.1, q.2.2)) -
        T'.continuation v' ![(q.1 : ℂ) - w, (q.1 : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (q.2.1, q.2.2)) = 0 := by
  set Hd : ℝ × (Space × Space) → ℂ := fun q =>
    T.continuation v ![(q.1 : ℂ) - w, (q.1 : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (q.2.1, q.2.2)) -
      T'.continuation v' ![(q.1 : ℂ) - w, (q.1 : ℂ) + w] (MeasurableEquiv.finTwoArrow.symm (q.2.1, q.2.2)) with hHd
  have hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2) :=
    fun s => hP.reconstruction.analytic v s
  have hana' : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T'.continuation v' z s) (Hierarchy.orderedTube 2) :=
    fun s => hGa s
  have hloc : LocallyIntegrable Hd ((volume : Measure ℝ).prod ((volume : Measure Space).prod volume)) :=
    (C4primeR6b.Hw_locallyIntegrable T v hana (hA 2 v).1 (hA 2 v).2 hw0).sub
      (C4primeR6b.Hw_locallyIntegrable T' v' hana' (hA' 2 v').1 (hA' 2 v').2 hw0)
  let e : (ℝ × Space) × Space ≃ᵐ ℝ × (Space × Space) := MeasurableEquiv.prodAssoc
  have hmp : MeasurePreserving e (((volume : Measure ℝ).prod (volume : Measure Space)).prod volume)
      ((volume : Measure ℝ).prod ((volume : Measure Space).prod volume)) :=
    measurePreserving_prodAssoc _ _ _
  have he : Continuous (e : (ℝ × Space) × Space → ℝ × (Space × Space)) := by
    first
      | (show Continuous fun p : (ℝ × Space) × Space => (p.1.1, (p.1.2, p.2))
         fun_prop)
      | exact (Homeomorph.prodAssoc ℝ Space Space).continuous
  have hloc' : LocallyIntegrable (fun p => Hd (e p))
      (((volume : Measure ℝ).prod (volume : Measure Space)).prod volume) := by
    rw [locallyIntegrable_iff]
    intro k hk
    have h1 := hloc.integrableOn_isCompact (hk.image he)
    have h2 := (hmp.integrableOn_comp_preimage e.measurableEmbedding).2 h1
    rwa [e.preimage_image] at h2
  -- (d): every triple tensor pairing vanishes
  have hR5 : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ g0 : Space → ℝ, ContDiff ℝ ∞ g0 → HasCompactSupport g0 →
      ∀ g1 : Space → ℝ, ContDiff ℝ ∞ g1 → HasCompactSupport g1 →
        ∫ q, (φ q.1 * (g0 q.2.1 * g1 q.2.2)) • Hd q
          ∂((volume : Measure ℝ).prod ((volume : Measure Space).prod volume)) = 0 := by
    intro φ hφ hφc g0 hg0 hg0c g1 hg1 hg1c
    obtain ⟨Rg, Cg, hRg, hCg, hg, hgB⟩ := box_data hg0.continuous hg0c hg1.continuous hg1c
    have hc0 : ContDiff ℝ ∞ (fun s => (g0 s : ℂ)) := by
      first
        | exact Complex.ofRealCLM.contDiff.comp hg0
        | fun_prop
    have hc1 : ContDiff ℝ ∞ (fun s => (g1 s : ℂ)) := by
      first
        | exact Complex.ofRealCLM.contDiff.comp hg1
        | fun_prop
    have hae := OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR5.smeared_diff_ae_strip_zero_unif_G T hP T' hA hA' v v' hGa hGb hGc hW
      (fun s => (g0 s : ℂ)) (fun s => (g1 s : ℂ)) hc0 hg0c.ofReal hc1 hg1c.ofReal hRg hCg hg hgB
      (h := (w.im + 1) / 2) (by linarith) (by linarith)
    have htc : HasCompactSupport (fun q : ℝ × (Space × Space) => φ q.1 * (g0 q.2.1 * g1 q.2.2)) :=
      C4primeR6.tensor_hasCompactSupport φ (fun s : Space × Space => g0 s.1 * g1 s.2) hφc
        (C4primeR6.tensor_hasCompactSupport g0 g1 hg0c hg1c)
    have htcont : Continuous (fun q : ℝ × (Space × Space) => φ q.1 * (g0 q.2.1 * g1 q.2.2)) := by
      have := hφ.continuous; have := hg0.continuous; have := hg1.continuous
      fun_prop
    have hint : Integrable (fun q : ℝ × (Space × Space) => (φ q.1 * (g0 q.2.1 * g1 q.2.2)) • Hd q)
        ((volume : Measure ℝ).prod ((volume : Measure Space).prod volume)) :=
      hloc.integrable_smul_left_of_hasCompactSupport htcont htc
    rw [integral_prod _ hint]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with a ha
    have hz := ha w hw0 (by linarith)
    have hin : ∫ s : Space × Space, (φ (a, s).1 * (g0 (a, s).2.1 * g1 (a, s).2.2)) • Hd (a, s)
          ∂((volume : Measure Space).prod volume) =
        (φ a : ℂ) * C4sd.smeared (volume : Measure Space)
          (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)) -
            T'.continuation v' ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
          (fun s => (g0 s : ℂ)) (fun s => (g1 s : ℂ)) a w := by
      simp only [C4sd.smeared, hHd]
      first
        | rw [← integral_const_mul]
        | rw [← integral_mul_left]
      congr 1
      funext s
      rw [Complex.real_smul]
      push_cast
      ring
    exact hin.trans (by rw [hz, mul_zero]; first | rfl | simp)
  have htt := C4primeR6.ae_zero_of_triple_tensor (fun p => Hd (e p)) hloc' (by
    intro φ hφ hφc g0 hg0 hg0c g1 hg1 hg1c
    have h := hmp.integral_comp e.measurableEmbedding
      (fun q : ℝ × (Space × Space) => (φ q.1 * (g0 q.2.1 * g1 q.2.2)) • Hd q)
    have h2 : ∫ p, (φ p.1.1 * (g0 p.1.2 * g1 p.2)) • Hd (e p)
        ∂(((volume : Measure ℝ).prod (volume : Measure Space)).prod volume) = 0 :=
      h.trans (hR5 φ hφ hφc g0 hg0 hg0c g1 hg1 hg1c)
    refine Eq.trans ?_ h2
    congr 1
    funext p
    show ((φ p.1.1 * g0 p.1.2) * g1 p.2) • Hd (e p) = (φ p.1.1 * (g0 p.1.2 * g1 p.2)) • Hd (e p)
    rw [mul_assoc])
  rw [← hmp.map_eq]
  exact (e.measurableEmbedding.ae_map_iff).2 htt
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR6d

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR7
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4primeR7
open scoped ContDiff in
theorem ae_zero_all_zeta_G {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T'.continuation v' z s) (Hierarchy.orderedTube 2))
    (hGb : ∀ (height : Fin 2 → ℝ), StrictMono height → ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)))
    (hGc : ∀ t : Fin 2 → ℝ, StrictMono t →
      Continuous (fun s : Fin 2 → Space => T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᵐ p ∂((volume : Measure Space).prod (volume : Measure Space)), ∀ ζ : ℂ,
      T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * ((ρ : ℂ) * Complex.I))
          (MeasurableEquiv.finTwoArrow.symm p) -
        T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * ((ρ : ℂ) * Complex.I))
          (MeasurableEquiv.finTwoArrow.symm p) = 0 := by
  have hw0 : 0 < ((ρ : ℂ) * Complex.I).im := by simpa using hρ0
  have hw1 : ((ρ : ℂ) * Complex.I).im < 1 := by simpa using hρ1
  have h := OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR6d.diff_ae_zero_G T hP T' hA hA' v v' hGa hGb hGc hW hw0 hw1
  have hs := (Measure.measurePreserving_swap (μ := (volume : Measure Space).prod (volume : Measure Space))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h
  refine q8_entire_zero_ae_param ((volume : Measure Space).prod (volume : Measure Space))
    (fun z p => T.continuation v (fun i => z + (![-1, 1] : Fin 2 → ℂ) i * ((ρ : ℂ) * Complex.I))
        (MeasurableEquiv.finTwoArrow.symm p) -
      T'.continuation v' (fun i => z + (![-1, 1] : Fin 2 → ℂ) i * ((ρ : ℂ) * Complex.I))
        (MeasurableEquiv.finTwoArrow.symm p))
    (fun p => (q8_zeta_entire T hP.reconstruction v _ _ hw0).sub
      (OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.zeta_entire_G (T'.continuation v') hGa _ _ hw0)) ?_
  filter_upwards [hs] with x hx
  show T.continuation v (fun i => (x.2 : ℂ) + (![-1, 1] : Fin 2 → ℂ) i * ((ρ : ℂ) * Complex.I))
        (MeasurableEquiv.finTwoArrow.symm x.1) -
      T'.continuation v' (fun i => (x.2 : ℂ) + (![-1, 1] : Fin 2 → ℂ) i * ((ρ : ℂ) * Complex.I))
        (MeasurableEquiv.finTwoArrow.symm x.1) = 0
  rw [shear_eq]
  exact hx
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR7

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR7
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4primeR7
open scoped ContDiff in
theorem ae_zero_tube_G {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T'.continuation v' z s) (Hierarchy.orderedTube 2))
    (hGb : ∀ (height : Fin 2 → ℝ), StrictMono height → ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)))
    (hGc : ∀ t : Fin 2 → ℝ, StrictMono t →
      Continuous (fun s : Fin 2 → Space => T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    ∀ᵐ p ∂((volume : Measure Space).prod (volume : Measure Space)), ∀ ζ w : ℂ, 0 < w.im →
      T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) (MeasurableEquiv.finTwoArrow.symm p) -
        T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)
          (MeasurableEquiv.finTwoArrow.symm p) = 0 := by
  set ρ : ℕ → ℝ := fun k => 1 / ((k + 2 : ℕ) : ℝ) with hρdef
  have hρ0 : ∀ k, 0 < ρ k := fun k => by
    show (0 : ℝ) < 1 / ((k + 2 : ℕ) : ℝ)
    positivity
  have hρle : ∀ k, ρ k ≤ 1 / 2 := fun k => by
    show 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hall : ∀ k : ℕ, ∀ᵐ p ∂((volume : Measure Space).prod (volume : Measure Space)), ∀ ζ : ℂ,
      T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * (((1 / 4 + ρ k : ℝ) : ℂ) * Complex.I))
          (MeasurableEquiv.finTwoArrow.symm p) -
        T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * (((1 / 4 + ρ k : ℝ) : ℂ) * Complex.I))
          (MeasurableEquiv.finTwoArrow.symm p) = 0 :=
    fun k => OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR7.ae_zero_all_zeta_G T hP T' hA hA' v v' hGa hGb hGc hW (by linarith [hρ0 k]) (by linarith [hρle k])
  filter_upwards [ae_all_iff.2 hall] with p hp
  intro ζ w hw
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ (fun w : ℂ =>
      T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) (MeasurableEquiv.finTwoArrow.symm p) -
        T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)
          (MeasurableEquiv.finTwoArrow.symm p)) {w : ℂ | 0 < w.im} :=
    (q8_w_holomorphic T hP.reconstruction v _ ζ).sub (OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.w_holomorphic_G (T'.continuation v') hGa _ ζ)
  have hlim : Tendsto ρ atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
  have hfreq := freq_seq (fun w : ℂ =>
      T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) (MeasurableEquiv.finTwoArrow.symm p) -
        T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)
          (MeasurableEquiv.finTwoArrow.symm p)) (((1 / 4 : ℝ) : ℂ) * Complex.I) ρ hlim
    (fun k => (hρ0 k).ne') (fun k => by
      have e : ((1 / 4 : ℝ) : ℂ) * Complex.I + ((ρ k : ℝ) : ℂ) * Complex.I =
          ((1 / 4 + ρ k : ℝ) : ℂ) * Complex.I := by push_cast; ring
      show T.continuation v _ _ - T'.continuation v' _ _ = 0
      rw [e]
      exact hp k ζ)
  have hconv : Convex ℝ {w : ℂ | 0 < w.im} := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.im := hx
    have hy' : 0 < y.im := hy
    show 0 < (a • x + b • y).im
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]
      linarith
    · have h1 := mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hx'
      nlinarith [mul_nonneg hb hy'.le]
  have hmem : ((1 / 4 : ℝ) : ℂ) * Complex.I ∈ {w : ℂ | 0 < w.im} := by
    show (0 : ℝ) < (((1 / 4 : ℝ) : ℂ) * Complex.I).im
    rw [Complex.mul_I_im, Complex.ofReal_re]
    norm_num
  have hEq := (hd.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconv.isPreconnected hmem hfreq
  exact hEq hw
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR7

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR7
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C4primeR7
open scoped ContDiff in
theorem continuation_eq_G {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hGa : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T'.continuation v' z s) (Hierarchy.orderedTube 2))
    (hGb : ∀ (height : Fin 2 → ℝ), StrictMono height → ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)))
    (hGc : ∀ t : Fin 2 → ℝ, StrictMono t →
      Continuous (fun s : Fin 2 → Space => T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    ∀ z ∈ Hierarchy.orderedTube 2, ∀ s : Fin 2 → Space, T.continuation v z s = T'.continuation v' z s := by
  have hae := OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR7.ae_zero_tube_G T hP T' hA hA' v v' hGa hGb hGc hW
  have hae' : ∀ᵐ p : Space × Space, ∀ ζ w : ℂ, 0 < w.im →
      T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) (MeasurableEquiv.finTwoArrow.symm p) -
        T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)
          (MeasurableEquiv.finTwoArrow.symm p) = 0 := hae
  have heu : ∀ t : Fin 2 → ℝ, StrictMono t → ∀ s : Fin 2 → Space,
      T.continuation v (fun i => (t i : ℂ) * Complex.I) s =
        T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s := by
    intro t ht
    apply OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.euclid_ae_to_all_G T hP.reconstruction v (T'.continuation v') hGc t ht
    have h2 := (MeasureTheory.volume_preserving_finTwoArrow Space).quasiMeasurePreserving.ae hae'
    filter_upwards [h2] with s hs
    have ht01 : t 0 < t 1 := ht (show (0 : Fin 2) < 1 by decide)
    have hz : (fun i => (t i : ℂ) * Complex.I) = fun i : Fin 2 =>
        (((t 0 + t 1) / 2 : ℝ) : ℂ) * Complex.I +
          (![-1, 1] : Fin 2 → ℂ) i * ((((t 1 - t 0) / 2 : ℝ) : ℂ) * Complex.I) := by
      funext i
      fin_cases i
      · first | (show ((t 0 : ℝ) : ℂ) * Complex.I = (((t 0 + t 1) / 2 : ℝ) : ℂ) * Complex.I + (-1) * ((((t 1 - t 0) / 2 : ℝ) : ℂ) * Complex.I); push_cast; ring) | (simp; done) | (simp; ring) | (push_cast; simp; ring)
      · first | (show ((t 1 : ℝ) : ℂ) * Complex.I = (((t 0 + t 1) / 2 : ℝ) : ℂ) * Complex.I + 1 * ((((t 1 - t 0) / 2 : ℝ) : ℂ) * Complex.I); push_cast; ring) | (simp; done) | (simp; ring) | (push_cast; simp; ring)
    have hpos : 0 < ((((t 1 - t 0) / 2 : ℝ) : ℂ) * Complex.I).im := by
      rw [Complex.mul_I_im, Complex.ofReal_re]
      linarith
    have h1 := hs ((((t 0 + t 1) / 2 : ℝ) : ℂ) * Complex.I) ((((t 1 - t 0) / 2 : ℝ) : ℂ) * Complex.I) hpos
    rw [MeasurableEquiv.symm_apply_apply] at h1
    rw [hz]
    exact sub_eq_zero.1 h1
  intro z hz s
  have h0 := q8_tube_zero (fun z => T.continuation v z s - T'.continuation v' z s)
    ((hP.reconstruction.analytic v s).sub (hGa s)) (by
      intro ζ w hζ hw hwi
      have ht : StrictMono (![ζ.im - w.im, ζ.im + w.im] : Fin 2 → ℝ) := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        fin_cases i
        show ζ.im - w.im < ζ.im + w.im
        linarith
      have he := heu _ ht s
      have hz' : (fun i : Fin 2 => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) =
          fun i => (((![ζ.im - w.im, ζ.im + w.im] : Fin 2 → ℝ) i : ℝ) : ℂ) * Complex.I := by
        funext i
        apply Complex.ext <;> fin_cases i <;>
          first | (simp [hζ, hw]; done) | (simp [hζ, hw]; ring) | (simp [hζ, hw]; linarith)
      show T.continuation v _ s - T'.continuation v' _ s = 0
      rw [hz', he, sub_self])
  have hm : StrictMono fun i => (z i).im := hz
  have h01 : (z 0).im < (z 1).im := hm (show (0 : Fin 2) < 1 by decide)
  have hw : 0 < ((z 1 - z 0) / 2).im := by
    first | (simp; linarith) | (simp [Complex.div_im]; linarith) | (norm_num [Complex.div_im]; linarith)
  have hzz : z = fun i : Fin 2 => (z 0 + z 1) / 2 + (![-1, 1] : Fin 2 → ℂ) i * ((z 1 - z 0) / 2) := by
    funext i
    fin_cases i
    · first | (show z 0 = (z 0 + z 1) / 2 + (-1) * ((z 1 - z 0) / 2); ring) | (simp; done) | (simp; ring)
    · first | (show z 1 = (z 0 + z 1) / 2 + 1 * ((z 1 - z 0) / 2); ring) | (simp; done) | (simp; ring)
  have h1 := h0 ((z 0 + z 1) / 2) ((z 1 - z 0) / 2) hw
  rw [hzz]
  exact sub_eq_zero.1 h1
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR7


namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology

/-- **C5 S1 (under C4' (uniform exponent)).** C4' for a bare function: if `FW` is holomorphic on orderedTube 2,
continuous in space at Euclidean points, satisfies uniform (A) at n = 2 and has T's Wightman 2-point boundary
values, then `T.continuation v = FW v` on orderedTube 2. -/
theorem continuation_eq_FW {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (FW : (Fin 2 → T.Tag) → (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ)
    (hFW_analytic : ∀ (v : Fin 2 → T.Tag) (s : Fin 2 → Space),
      DifferentiableOn ℂ (fun z => FW v z s) (Hierarchy.orderedTube 2))
    (hFW_euclid : ∀ (v : Fin 2 → T.Tag) (t : Fin 2 → ℝ), StrictMono t →
      Continuous (fun s : Fin 2 → Space => FW v (fun i => (t i : ℂ) * Complex.I) s))
    (hFW_A : ∀ v : Fin 2 → T.Tag,
      (∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin 2 → Space) => FW v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => FW v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖FW v z s‖ ≤ K * δ ^ (-N))
    (hFW_boundary : ∀ (v : Fin 2 → T.Tag) (height : Fin 2 → ℝ), StrictMono height →
      ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, FW v (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests)))
    (v : Fin 2 → T.Tag) :
    ∀ z ∈ Hierarchy.orderedTube 2, ∀ s : Fin 2 → Space, T.continuation v z s = FW v z s := by
  refine C4primeR7.continuation_eq_G T hP (swapCont T FW) hA ?_ v v
    (fun s => hFW_analytic v s) (hFW_boundary v) (hFW_euclid v) (fun _ => rfl)
  intro n
  match n with
  | 0 => exact hA 0
  | 1 => exact hA 1
  | 2 => exact hFW_A
  | k + 3 => exact hA (k + 3)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
end C5S1cPart
-- check 5: removed stray `open scoped ContDiff in` and trailing docstrings before `end`

#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.C4primeR7.continuation_eq_G
#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.continuation_eq_FW

section C5S2Part
/-! # C5 S2 (UNDER C4' (uniform exponent)): T.continuation = FW on orderedTube 2 (S1), then `root`: the selected
correlation at time-ordered points equals FW at imaginary times. -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology

/-- **C5 S2 (under C4' (uniform exponent)).** -/
theorem correlation_eq_FW {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (FW : (Fin 2 → T.Tag) → (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ)
    (hFW_analytic : ∀ (v : Fin 2 → T.Tag) (s : Fin 2 → Space),
      DifferentiableOn ℂ (fun z => FW v z s) (Hierarchy.orderedTube 2))
    (hFW_euclid : ∀ (v : Fin 2 → T.Tag) (t : Fin 2 → ℝ), StrictMono t →
      Continuous (fun s : Fin 2 → Space => FW v (fun i => (t i : ℂ) * Complex.I) s))
    (hFW_A : ∀ v : Fin 2 → T.Tag,
      (∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin 2 → Space) => FW v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => FW v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖FW v z s‖ ≤ K * δ ^ (-N))
    (hFW_boundary : ∀ (v : Fin 2 → T.Tag) (height : Fin 2 → ℝ), StrictMono height →
      ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, FW v (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests)))
    (v : Fin 2 → T.Tag) (x : Points 2)
    (hx : StrictMono fun i => OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x i)) :
    T.correlation (some T.selected) v x =
      FW v (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x) := by
  have hr := hP.reconstruction.root v x hx
  rw [← hr]
  have hmem : Hierarchy.imaginaryTimes x ∈ Hierarchy.orderedTube 2 := by
    show StrictMono fun i => (Hierarchy.imaginaryTimes x i).im
    intro a b hab
    have h := hx hab
    first | (simp only [Hierarchy.imaginaryTimes, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]; exact h) | (simpa [Hierarchy.imaginaryTimes] using h) | (simp [Hierarchy.imaginaryTimes]; exact h)
  exact continuation_eq_FW T hP hA FW hFW_analytic hFW_euclid hFW_A hFW_boundary v _ hmem _

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
end C5S2Part
-- re-run 2 (Session 138): after infra fault run 51819154012 and killed client


section C5S3Part
/-! # C5 S3 (UNDER C4' (uniform exponent)): the n = k = 1 clustering integral, with a adjoint to b and f the
time-reflected conjugate of h, equals the Laplace integral of the diagonal spectral measure of ψ b h, for r ≥ 0.
Proof: on the supports the configuration is time-ordered, so S2 (correlation = FW) turns the integrand into the
FW integrand of hψ_laplace (the frozen target's hypothesis, verbatim). -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology

/-- **C5 S3 (under C4' (uniform exponent)).** -/
theorem clustering_eq_laplace {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (FW : (Fin 2 → T.Tag) → (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ)
    (hFW_analytic : ∀ (v : Fin 2 → T.Tag) (s : Fin 2 → Space),
      DifferentiableOn ℂ (fun z => FW v z s) (Hierarchy.orderedTube 2))
    (hFW_euclid : ∀ (v : Fin 2 → T.Tag) (t : Fin 2 → ℝ), StrictMono t →
      Continuous (fun s : Fin 2 → Space => FW v (fun i => (t i : ℂ) * Complex.I) s))
    (hFW_A : ∀ v : Fin 2 → T.Tag,
      (∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin 2 → Space) => FW v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => FW v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖FW v z s‖ ≤ K * δ ^ (-N))
    (hFW_boundary : ∀ (v : Fin 2 → T.Tag) (height : Fin 2 → ℝ), StrictMono height →
      ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, FW v (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests)))
    (ψ : T.Tag → (Points 1 → ℂ) → T.H.carrier)
    (hψ_laplace : ∀ (a b : Fin 1 → T.Tag) (h : Points 1 → ℂ),
      T.theory.adjointLabel (T.toLabel (a 0).1 (a 0).2) = T.toLabel (b 0).1 (b 0).2 →
      Continuous h → HasCompactSupport h → tsupport h ⊆ {y | ∀ i, 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)} →
      ∀ r : ℝ, 0 ≤ r →
        (∫ x : Points 1, ∫ y : Points 1,
            FW (Fin.append a b)
              (Hierarchy.imaginaryTimes (WithLp.toLp 2 (Fin.append x.ofLp (fun i => y.ofLp i + EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis r)) : Points 2))
              (Hierarchy.spatialPoints (WithLp.toLp 2 (Fin.append x.ofLp (fun i => y.ofLp i + EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis r)) : Points 2)) *
            starRingEnd ℂ (h (WithLp.toLp 2 (fun i => x.ofLp i - (2 * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp i)) • EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis (1 : ℝ)))) * h y) =
          ((∫ p, Real.exp (-(r * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time p)) ∂(T.theory.energyMomentum.diagonal (ψ (b 0) h)) : ℝ) : ℂ))
    (a b : Fin 1 → T.Tag) (h : Points 1 → ℂ)
    (hab : T.theory.adjointLabel (T.toLabel (a 0).1 (a 0).2) = T.toLabel (b 0).1 (b 0).2)
    (hc : Continuous h) (hcs : HasCompactSupport h)
    (hsupp : tsupport h ⊆ {y | ∀ i, 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)})
    (r : ℝ) (hr : 0 ≤ r) :
    (∫ x : Points 1, ∫ y : Points 1,
        T.correlation (some T.selected) (Fin.append a b) (WithLp.toLp 2 (Fin.append x.ofLp (fun i => y.ofLp i + EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis r)) : Points 2) *
          starRingEnd ℂ (h (WithLp.toLp 2 (fun i => x.ofLp i - (2 * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp i)) • EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis (1 : ℝ)))) * h y) =
      ((∫ p, Real.exp (-(r * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time p)) ∂(T.theory.energyMomentum.diagonal (ψ (b 0) h)) : ℝ) : ℂ) := by
  rw [← hψ_laplace a b h hab hc hcs hsupp r hr]
  congr 1
  ext x
  congr 1
  ext y
  by_cases hy : h y = 0
  · simp [hy]
  by_cases hx : h (WithLp.toLp 2 (fun i => x.ofLp i - (2 * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp i)) • EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis (1 : ℝ))) = 0
  · simp [hx]
  have hy' : 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y.ofLp 0) := hsupp (subset_tsupport h hy) 0
  have hx' : 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp 0 - (2 * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp 0)) • EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis (1 : ℝ)) :=
    hsupp (subset_tsupport h hx) 0
  have tθ : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp 0 - (2 * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp 0)) • EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis (1 : ℝ)) =
      -OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp 0) := by
    first | (simp [OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time]; ring) | simp [OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time] | (simp [OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time]; linarith) | (simp [OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time, EuclideanSpace.single_apply]; ring)
  have tsh : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y.ofLp 0 + EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis r) = OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y.ofLp 0) + r := by
    first | (simp [OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time]; ring) | simp [OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time] | (simp [OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time]; linarith) | (simp [OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time, EuclideanSpace.single_apply]; ring)
  rw [tθ] at hx'
  have hmono : StrictMono fun i => OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time ((WithLp.toLp 2 (Fin.append x.ofLp (fun i => y.ofLp i + EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis r)) : Points 2) i) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | (show OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp 0) < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y.ofLp 0 + EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis r); rw [tsh]; linarith) | exact absurd hij (by decide)
  rw [correlation_eq_FW T hP hA FW hFW_analytic hFW_euclid hFW_A hFW_boundary (Fin.append a b) _ hmono]

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
end C5S3Part


section C5S4aPart
/-! # C5 S4 part a (UNDER C4' (uniform exponent)): adjointLabel is an involution (AdjointAxiom twice + dense domain
+ Faithful). Gives, with `covers`, for every b an a with adjointLabel (label a) = label b. -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology

theorem adj_adj {H : HilbertSpace} {Labels : FieldLabels} (θ : WightmanTheory H Labels) (hW : θ.Axioms)
    (hF : θ.fields.Faithful) (l : Labels.carrier) : θ.adjointLabel (θ.adjointLabel l) = l := by
  by_contra hne
  have hne' : l - θ.adjointLabel (θ.adjointLabel l) ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
  obtain ⟨f, hf⟩ := hF _ hne'
  apply hf
  apply LinearMap.ext
  intro u
  have hcc : conjugateTest (conjugateTest f) = f := by
    ext x
    simp [conjugateTest]
  have key : (θ.fields.field l f u).1 = (θ.fields.field (θ.adjointLabel (θ.adjointLabel l)) f u).1 := by
    refine Dense.eq_of_inner_left (𝕜 := ℂ) hW.w1.domain.denseDomain ?_
    intro w hw
    lift w to θ.fields.domain using hw
    have h1 := hW.w1.adjoint l f u w
    have h2 := hW.w1.adjoint (θ.adjointLabel l) (conjugateTest f) w u
    rw [hcc] at h2
    rw [h1, ← inner_conj_symm (θ.fields.field (θ.adjointLabel (θ.adjointLabel l)) f u).1, ← h2, inner_conj_symm]
  apply Subtype.ext
  rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.zero_apply, Submodule.coe_sub, key, sub_self]
  first | rfl | simp

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
end C5S4aPart

section C5cPart

/-!
# B1: Laplace support lemma (camp 3, pure Mathlib)

A finite measure on ℝ carried by `[0, ∞)` whose Laplace transform decays like `K·e^{-m r}`
gives zero mass to `[0, m)` (atom at 0 included); `measure_Ioo_eq_zero` is the `(0, m)` form.
Proof: Chernoff-type bound `e^{-r a} μ([0, a]) ≤ K e^{-m r}` for `a < m`, then `r → ∞` and `a ↑ m`.
-/
open Filter Topology MeasureTheory Set

namespace B1

theorem integrable_exp_neg_mul {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0)
    {r : ℝ} (hr : 0 ≤ r) : Integrable (fun E => Real.exp (-(r * E))) μ := by
  have hae : ∀ᵐ E ∂μ, 0 ≤ E := by
    rw [ae_iff]
    refine measure_mono_null (fun E hE => ?_) h0
    exact not_le.mp hE
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (by fun_prop : Continuous fun E : ℝ => Real.exp (-(r * E))).aestronglyMeasurable ?_
  filter_upwards [hae] with E hE
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hE))

theorem measure_Icc_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → ∫ E, Real.exp (-(r * E)) ∂μ ≤ K * Real.exp (-(m * r)))
    {a : ℝ} (ha : a < m) : μ (Icc 0 a) = 0 := by
  set x := μ.real (Icc 0 a) with hx
  have key : ∀ r : ℝ, 0 ≤ r → Real.exp (-(r * a)) * x ≤ K * Real.exp (-(m * r)) := by
    intro r hr
    calc Real.exp (-(r * a)) * x ≤ ∫ E in Icc 0 a, Real.exp (-(r * E)) ∂μ :=
          setIntegral_ge_of_const_le_real measurableSet_Icc (measure_ne_top _ _)
            (fun E hE => Real.exp_le_exp.mpr (by
              have := mul_le_mul_of_nonneg_left hE.2 hr
              linarith))
            (integrable_exp_neg_mul h0 hr).integrableOn
      _ ≤ ∫ E, Real.exp (-(r * E)) ∂μ :=
          setIntegral_le_integral (integrable_exp_neg_mul h0 hr)
            (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      _ ≤ K * Real.exp (-(m * r)) := hK r hr
  have key' : ∀ r : ℝ, 0 ≤ r → x ≤ K * Real.exp (-((m - a) * r)) := by
    intro r hr
    have he : Real.exp (-(m * r)) = Real.exp (-((m - a) * r)) * Real.exp (-(r * a)) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-(r * a)) * x ≤ Real.exp (-(r * a)) * (K * Real.exp (-((m - a) * r))) :=
      calc Real.exp (-(r * a)) * x ≤ K * Real.exp (-(m * r)) := key r hr
        _ = Real.exp (-(r * a)) * (K * Real.exp (-((m - a) * r))) := by rw [he]; ring
    exact le_of_mul_le_mul_left h2 (Real.exp_pos _)
  have ht : Tendsto (fun r : ℝ => K * Real.exp (-((m - a) * r))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun r : ℝ => (m - a) * r) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul K
    simpa [Function.comp_def] using this
  have hx0 : x ≤ 0 := ge_of_tendsto ht (eventually_atTop.2 ⟨0, fun r hr => key' r hr⟩)
  have hxe : x = 0 := le_antisymm hx0 measureReal_nonneg
  exact (measureReal_eq_zero_iff).mp hxe

/-- **B1.** Laplace support lemma (strong form, atom at 0 included). -/
theorem measure_Ico_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → ∫ E, Real.exp (-(r * E)) ∂μ ≤ K * Real.exp (-(m * r))) :
    μ (Ico 0 m) = 0 := by
  have hU : Ico 0 m ⊆ ⋃ n : ℕ, Icc 0 (m - 1 / ((n : ℝ) + 1)) := by
    intro E hE
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (sub_pos.mpr hE.2)
    exact mem_iUnion.2 ⟨n, hE.1, by linarith⟩
  refine measure_mono_null hU (measure_iUnion_null fun n => ?_)
  refine measure_Icc_eq_zero h0 hK ?_
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  linarith

/-- The form used for the mass gap: no spectral mass in `(0, m)`. -/
theorem measure_Ioo_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r → ∫ E, Real.exp (-(r * E)) ∂μ ≤ K * Real.exp (-(m * r))) :
    μ (Ioo 0 m) = 0 :=
  measure_mono_null Ioo_subset_Ico_self (measure_Ico_eq_zero h0 hK)

end B1

open MeasureTheory Set Filter Complex
open scoped ContDiff Topology

namespace P4

/-- Laplace transform of a push-forward (warm-up). -/
theorem integral_exp_map {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {t : X → ℝ} (ht : Measurable t)
    (r : ℝ) :
    ∫ E, Real.exp (-(r * E)) ∂(μ.map t) =
      ∫ x, Real.exp (-(r * t x)) ∂μ := by
  rw [MeasureTheory.integral_map ht.aemeasurable]
  fun_prop

/-- Integral decomposition into the vacuum atom and
the positive-energy restriction. -/
lemma integral_sub_atom_eq_restrict
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h0 : ν (Iio 0) = 0) {r : ℝ} (hr : 0 ≤ r) :
    ∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0} =
      ∫ E, Real.exp (-(r * E)) ∂(ν.restrict (Ioi 0)) := by
    let f : ℝ → ℝ := fun E => Real.exp (-(r * E))

    have hf : Integrable f ν := by
      exact B1.integrable_exp_neg_mul h0 hr

    have hneg : ∀ᵐ x ∂ν, x ∉ Iio (0 : ℝ) := by
      rw [ae_iff]
      exact measure_mono_null (fun x hx => by simpa using hx) h0

    have hsplit :
        f =ᵐ[ν]
          (Set.indicator ({0} : Set ℝ) f +
            Set.indicator (Ioi 0) f) := by
      filter_upwards [hneg] with x hx
      simp only [mem_Iio, not_lt] at hx
      by_cases hzero : x = 0
      · subst x
        simp [f]
      · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hzero)
        simp [f, hzero, hpos]

    have hfi : Integrable (Set.indicator ({0} : Set ℝ) f) ν :=
      hf.indicator (measurableSet_singleton 0)

    have hfp : Integrable (Set.indicator (Ioi 0) f) ν :=
      hf.indicator measurableSet_Ioi

    have hsum :
        ∫ x, f x ∂ν =
          ∫ x, Set.indicator ({0} : Set ℝ) f x ∂ν +
          ∫ x, Set.indicator (Ioi 0) f x ∂ν := by
      rw [integral_congr_ae hsplit]
      simp only [Pi.add_apply]
      exact integral_add hfi hfp

    have hatom :
        ∫ x, Set.indicator ({0} : Set ℝ) f x ∂ν =
          ν.real {0} := by
      rw [integral_indicator (measurableSet_singleton 0)]
      simp [f, Real.exp_zero, setIntegral_const]
      rfl

    have hpositive :
        ∫ x, Set.indicator (Ioi 0) f x ∂ν =
          ∫ E, Real.exp (-(r * E)) ∂(ν.restrict (Ioi 0)) := by
      rw [integral_indicator measurableSet_Ioi]

    rw [hsum, hatom, hpositive]
    ring

/-- Vacuum-atom version of the Laplace support lemma:
if the Laplace transform minus the atom
at `0` decays like `K e^{-m r}`, then `ν` gives no
mass to `(0, m)`. -/
theorem measure_Ioo_eq_zero_of_atom {ν : Measure ℝ}
    [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {K m : ℝ}
    (hK : ∀ r : ℝ, 0 ≤ r →
      |∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0}| ≤
        K * Real.exp (-(m * r))) :
    ν (Ioo 0 m) = 0 := by
  let ν' := ν.restrict (Ioi 0)

  have h0' : ν' (Iio 0) = 0 := by
    have hdisj : Iio (0 : ℝ) ∩ Ioi 0 = ∅ := by
      ext x
      simp
      intro h; exact h.le
    simp [ν', Measure.restrict_apply, hdisj]

  have hbound : ∀ r : ℝ, 0 ≤ r →
      ∫ E, Real.exp (-(r * E)) ∂ν' ≤
        K * Real.exp (-(m * r)) := by
    intro r hr
    have hsplit := integral_sub_atom_eq_restrict h0 hr
    calc
      ∫ E, Real.exp (-(r * E)) ∂ν' =
          ∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0} :=
        hsplit.symm
      _ ≤ |∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0}| :=
        le_abs_self _
      _ ≤ K * Real.exp (-(m * r)) := hK r hr

  have hmeasure : ν' (Ioo 0 m) = 0 :=
    B1.measure_Ioo_eq_zero h0' hbound

  have hsubset : Ioo (0 : ℝ) m ⊆ Ioi 0 := by
    intro x hx
    exact hx.1

  calc
    ν (Ioo 0 m) = ν (Ioo 0 m ∩ Ioi 0) := by
      congr 1
      exact (Set.inter_eq_left.mpr hsubset).symm
    _ = ν' (Ioo 0 m) := by
      simp [ν', Measure.restrict_apply, Set.inter_comm]
    _ = 0 := hmeasure

end P4

namespace C5b

theorem tendsto_laplace_atTop {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) :
    Tendsto (fun r : ℝ => ∫ E, Real.exp (-(r * E)) ∂ν) atTop (𝓝 (ν.real {0})) := by
  have hpos : ∀ᵐ E ∂ν, 0 ≤ E := by
    rw [ae_iff]
    convert h0 using 2
    ext E
    simp [not_le]
  rw [← integral_indicator_one (measurableSet_singleton (0 : ℝ))]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun r =>
      (by fun_prop : Continuous fun E : ℝ => Real.exp (-(r * E))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    filter_upwards [hpos] with E hE
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hE))
  · exact integrable_const _
  · filter_upwards [hpos] with E hE
    rcases hE.lt_or_eq with hE | hE
    · have hne : E ≠ 0 := hE.ne'
      have hind : ({0} : Set ℝ).indicator (1 : ℝ → ℝ) E = 0 := by
        simp [hne]
      rw [hind]
      have h1 : Tendsto (fun r : ℝ => -(r * E)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hE)
      exact Real.tendsto_exp_atBot.comp h1
    · subst hE
      have hind : ({0} : Set ℝ).indicator (1 : ℝ → ℝ) 0 = 1 := by simp
      rw [hind]
      simp

theorem const_eq_atom {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {K m c : ℝ}
    (hm : 0 < m)
    (hK : ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E)) ∂ν - c| ≤ K * Real.exp (-(m * r))) :
    c = ν.real {0} := by
  have hg : Tendsto (fun r : ℝ => K * Real.exp (-(m * r))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => -(m * r)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hm)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul K
    simpa [Function.comp] using h2
  have hlim : Tendsto (fun r : ℝ => ∫ E, Real.exp (-(r * E)) ∂ν) atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ hg
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [Real.norm_eq_abs]
    exact hK r hr
  exact tendsto_nhds_unique hlim (tendsto_laplace_atTop h0)

/-- Ready for C2: the bound with an arbitrary subtracted constant gives the bound with the atom. -/
theorem bound_with_atom {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0) {K m c : ℝ}
    (hm : 0 < m)
    (hK : ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E)) ∂ν - c| ≤ K * Real.exp (-(m * r))) :
    ∀ r : ℝ, 0 ≤ r → |∫ E, Real.exp (-(r * E)) ∂ν - ν.real {0}| ≤ K * Real.exp (-(m * r)) := by
  rw [← const_eq_atom h0 hm hK]
  exact hK

end C5b

/-! # C5c: P4 step with the complex bound H2 provides (camp 3a, pure Mathlib)
= C2 (P4.measure_Ioo_eq_zero_of_atom, verbatim) + C5b (verbatim) + the glue below. Scratch file, no submission. -/

namespace C5c

open MeasureTheory Set Filter

theorem measure_Ioo_eq_zero_of_complex_bound {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h0 : ν (Iio 0) = 0) {K m : ℝ} {c : ℂ} (hm : 0 < m)
    (hK : ∀ r : ℝ, 0 ≤ r →
      ‖((∫ E, Real.exp (-(r * E)) ∂ν : ℝ) : ℂ) - c‖ ≤ K * Real.exp (-(m * r))) :
    ν (Ioo 0 m) = 0 := by
  have hre : ∀ r : ℝ, 0 ≤ r →
      |∫ E, Real.exp (-(r * E)) ∂ν - c.re| ≤ K * Real.exp (-(m * r)) := by
    intro r hr
    refine le_trans ?_ (hK r hr)
    have h := Complex.abs_re_le_norm (((∫ E, Real.exp (-(r * E)) ∂ν : ℝ) : ℂ) - c)
    simpa using h
  exact P4.measure_Ioo_eq_zero_of_atom h0 (C5b.bound_with_atom h0 hm hre)

/-- Push-forward form (ν = μ.map t, e.g. μ = energyMomentum.diagonal ψ, t = time). -/
theorem map_Ioo_eq_zero_of_complex_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {t : X → ℝ} (ht : Measurable t) (h0 : μ.map t (Iio 0) = 0)
    {K m : ℝ} {c : ℂ} (hm : 0 < m)
    (hK : ∀ r : ℝ, 0 ≤ r →
      ‖((∫ x, Real.exp (-(r * t x)) ∂μ : ℝ) : ℂ) - c‖ ≤ K * Real.exp (-(m * r))) :
    μ.map t (Ioo 0 m) = 0 := by
  refine measure_Ioo_eq_zero_of_complex_bound (K := K) (c := c) h0 hm ?_
  intro r hr
  rw [P4.integral_exp_map μ ht r]
  exact hK r hr

end C5c
end C5cPart

section C5S4Part
/-! # C5 S4 (UNDER C4' (uniform exponent)): spectral gap for each ψ_{b,h} via C5c.
hclust (n = k = 1) with f = conj h ∘ θ, first term rewritten by S3 (clustering_eq_laplace) to the Laplace
integral of diagonal ψ_{b,h}; positive energy gives (diagonal ψ).map time (Iio 0) = 0; C5c gives the gap. -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology

theorem map_time_Iio_zero {H : HilbertSpace} {L : FieldLabels} (θ : WightmanTheory H L) (hW : θ.W0)
    (ψ : H.carrier) : (θ.energyMomentum.diagonal ψ).map OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (Iio 0) = 0 := by
  have hcone : (θ.energyMomentum.diagonal ψ) forwardConeᶜ = 0 := by
    have hid := θ.energyMomentum.diagonalIdentity forwardCone_measurable.compl ψ
    rw [hW.positiveEnergy] at hid
    simp only [ContinuousLinearMap.zero_apply, inner_zero_right, Complex.ofReal_eq_zero] at hid
    rw [Measure.real] at hid
    exact ((ENNReal.toReal_eq_zero_iff _).mp hid).resolve_right (measure_ne_top _ _)
  rw [Measure.map_apply time_continuous.measurable measurableSet_Iio]
  refine measure_mono_null ?_ hcone
  intro p hp hpc
  have h1 : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time p < 0 := hp
  have h2 : ‖spatial p‖ ≤ OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time p := hpc
  linarith [norm_nonneg (spatial p)]

theorem time_refl (y : Spacetime) :
    OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y - (2 * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time y) • EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis (1 : ℝ)) = -OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time y := by
  first | (simp [OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time]; ring) | simp [OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time] | (simp [OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time]; linarith) | (simp [OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time, EuclideanSpace.single_apply]; ring)

/-- Time reflection θ on one point. -/
noncomputable def refl1 (x : Points 1) : Points 1 :=
  WithLp.toLp 2 (fun i => x.ofLp i - (2 * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp i)) • EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis (1 : ℝ))

theorem refl1_refl1 (x : Points 1) : refl1 (refl1 x) = x := by
  have key : ∀ i, (refl1 (refl1 x)).ofLp i = x.ofLp i := by
    intro i
    show (x.ofLp i - (2 * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp i)) • EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis (1 : ℝ)) -
      (2 * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp i - (2 * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp i)) • EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis (1 : ℝ))) •
        EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis (1 : ℝ) = x.ofLp i
    rw [time_refl, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  first
  | exact WithLp.ofLp_injective 2 (funext key)
  | exact WithLp.ofLp_injective (funext key)
  | (apply PiLp.ext; exact key)
  | (ext i : 1; exact key i)

theorem refl1_cont : Continuous refl1 := by
  first
  | exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ((PiLp.continuous_apply 2 _ i).sub
      ((continuous_const.mul (time_continuous.comp (PiLp.continuous_apply 2 _ i))).smul continuous_const)))
  | (unfold refl1; fun_prop)
  | (unfold refl1; continuity)

noncomputable def refl1H : Points 1 ≃ₜ Points 1 where
  toFun := refl1
  invFun := refl1
  left_inv := refl1_refl1
  right_inv := refl1_refl1
  continuous_toFun := refl1_cont
  continuous_invFun := refl1_cont

theorem time_refl1 (x : Points 1) : OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time ((refl1 x).ofLp 0) = -OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp 0) :=
  time_refl (x.ofLp 0)

/-- **C5 S4 with the adjoint partner given** (UNDER C4' (uniform exponent)). -/
theorem gap_psi_adj {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (FW : (Fin 2 → T.Tag) → (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ)
    (hFW_analytic : ∀ (v : Fin 2 → T.Tag) (s : Fin 2 → Space),
      DifferentiableOn ℂ (fun z => FW v z s) (Hierarchy.orderedTube 2))
    (hFW_euclid : ∀ (v : Fin 2 → T.Tag) (t : Fin 2 → ℝ), StrictMono t →
      Continuous (fun s : Fin 2 → Space => FW v (fun i => (t i : ℂ) * Complex.I) s))
    (hFW_A : ∀ v : Fin 2 → T.Tag,
      (∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin 2 → Space) => FW v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => FW v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖FW v z s‖ ≤ K * δ ^ (-N))
    (hFW_boundary : ∀ (v : Fin 2 → T.Tag) (height : Fin 2 → ℝ), StrictMono height →
      ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, FW v (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests)))
    (ψ : T.Tag → (Points 1 → ℂ) → T.H.carrier)
    (hψ_laplace : ∀ (a b : Fin 1 → T.Tag) (h : Points 1 → ℂ),
      T.theory.adjointLabel (T.toLabel (a 0).1 (a 0).2) = T.toLabel (b 0).1 (b 0).2 →
      Continuous h → HasCompactSupport h → tsupport h ⊆ {y | ∀ i, 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)} →
      ∀ r : ℝ, 0 ≤ r →
        (∫ x : Points 1, ∫ y : Points 1,
            FW (Fin.append a b)
              (Hierarchy.imaginaryTimes (WithLp.toLp 2 (Fin.append x.ofLp (fun i => y.ofLp i + EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis r)) : Points 2))
              (Hierarchy.spatialPoints (WithLp.toLp 2 (Fin.append x.ofLp (fun i => y.ofLp i + EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis r)) : Points 2)) *
            starRingEnd ℂ (h (WithLp.toLp 2 (fun i => x.ofLp i - (2 * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp i)) • EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis (1 : ℝ)))) * h y) =
          ((∫ p, Real.exp (-(r * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time p)) ∂(T.theory.energyMomentum.diagonal (ψ (b 0) h)) : ℝ) : ℂ))
    {m : ℝ} (hm : 0 < m)
    (hclust : ∀ (a b : Fin 1 → T.Tag) (f h : Points 1 → ℂ),
        Continuous f → HasCompactSupport f →
        tsupport f ⊆ {x | StrictMono (fun i => OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x i)) ∧ ∀ i, OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x i) < 0} →
        Continuous h → HasCompactSupport h →
        tsupport h ⊆ {y | StrictMono (fun i => OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)) ∧ ∀ i, 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)} →
        ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
          ‖(∫ x : Points 1, ∫ y : Points 1,
              T.correlation (some T.selected) (Fin.append a b)
                (WithLp.toLp 2 (Fin.append x.ofLp
                  (fun i => y.ofLp i + EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis r))) * f x * h y) -
            (∫ x : Points 1, T.correlation (some T.selected) a x * f x) *
            (∫ y : Points 1, T.correlation (some T.selected) b y * h y)‖ ≤
            K * Real.exp (-m * r))
    (a b : Fin 1 → T.Tag) (h : Points 1 → ℂ)
    (hab : T.theory.adjointLabel (T.toLabel (a 0).1 (a 0).2) = T.toLabel (b 0).1 (b 0).2)
    (hc : Continuous h) (hcs : HasCompactSupport h)
    (hsupp : tsupport h ⊆ {y | ∀ i, 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)}) :
    (T.theory.energyMomentum.diagonal (ψ (b 0) h)).map OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (Ioo 0 m) = 0 := by
  have hfc : Continuous (fun x => starRingEnd ℂ (h (refl1 x))) :=
    Complex.continuous_conj.comp (hc.comp refl1_cont)
  have hfcs : HasCompactSupport (fun x => starRingEnd ℂ (h (refl1 x))) :=
    (hcs.comp_homeomorph refl1H).comp_left (map_zero _)
  have hsub : tsupport (fun x => starRingEnd ℂ (h (refl1 x))) ⊆ refl1 ⁻¹' tsupport h :=
    closure_minimal (fun y hy => subset_tsupport h (fun h0 => hy (by simp [h0])))
      ((isClosed_tsupport h).preimage refl1_cont)
  have hfs : tsupport (fun x => starRingEnd ℂ (h (refl1 x))) ⊆
      {x | StrictMono (fun i => OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x i)) ∧ ∀ i, OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x i) < 0} := by
    intro x hx
    have h1 : 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time ((refl1 x).ofLp 0) := hsupp (hsub hx) 0
    rw [time_refl1] at h1
    refine ⟨Subsingleton.strictMono _, fun i => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    show OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp 0) < 0
    linarith
  have hhs : tsupport h ⊆ {y | StrictMono (fun i => OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)) ∧ ∀ i, 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)} :=
    fun y hy => ⟨Subsingleton.strictMono _, hsupp hy⟩
  obtain ⟨K, hK⟩ := hclust a b _ h hfc hfcs hfs hc hcs hhs
  have h0 := map_time_Iio_zero T.theory hP.reconstruction.wightman.w0 (ψ (b 0) h)
  have hbound : ∀ r : ℝ, 0 ≤ r →
      ‖((∫ p, Real.exp (-(r * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time p)) ∂(T.theory.energyMomentum.diagonal (ψ (b 0) h)) : ℝ) : ℂ) -
        (∫ x : Points 1, T.correlation (some T.selected) a x * starRingEnd ℂ (h (refl1 x))) *
          (∫ y : Points 1, T.correlation (some T.selected) b y * h y)‖ ≤ K * Real.exp (-(m * r)) := by
    intro r hr
    have e : (∫ x : Points 1, ∫ y : Points 1,
        T.correlation (some T.selected) (Fin.append a b)
          (WithLp.toLp 2 (Fin.append x.ofLp (fun i => y.ofLp i + EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis r))) *
          starRingEnd ℂ (h (refl1 x)) * h y) =
        ((∫ p, Real.exp (-(r * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time p)) ∂(T.theory.energyMomentum.diagonal (ψ (b 0) h)) : ℝ) : ℂ) :=
      clustering_eq_laplace T hP hA FW hFW_analytic hFW_euclid hFW_A hFW_boundary ψ hψ_laplace
        a b h hab hc hcs hsupp r hr
    have h2 := hK r hr
    rw [neg_mul, e] at h2
    exact h2
  exact C5c.map_Ioo_eq_zero_of_complex_bound (T.theory.energyMomentum.diagonal (ψ (b 0) h))
    time_continuous.measurable h0 hm hbound

/-- **C5 S4: spectral gap for every ψ_{b,h}** (UNDER C4' (uniform exponent)): for every b and every continuous
compactly supported h in positive time, (diagonal ψ_{b,h}).map time (Ioo 0 m) = 0. The adjoint partner a comes from
`covers` and `adj_adj`. -/
theorem gap_psi {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (FW : (Fin 2 → T.Tag) → (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ)
    (hFW_analytic : ∀ (v : Fin 2 → T.Tag) (s : Fin 2 → Space),
      DifferentiableOn ℂ (fun z => FW v z s) (Hierarchy.orderedTube 2))
    (hFW_euclid : ∀ (v : Fin 2 → T.Tag) (t : Fin 2 → ℝ), StrictMono t →
      Continuous (fun s : Fin 2 → Space => FW v (fun i => (t i : ℂ) * Complex.I) s))
    (hFW_A : ∀ v : Fin 2 → T.Tag,
      (∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin 2 → Space) => FW v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => FW v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖FW v z s‖ ≤ K * δ ^ (-N))
    (hFW_boundary : ∀ (v : Fin 2 → T.Tag) (height : Fin 2 → ℝ), StrictMono height →
      ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, FW v (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests)))
    (ψ : T.Tag → (Points 1 → ℂ) → T.H.carrier)
    (hψ_laplace : ∀ (a b : Fin 1 → T.Tag) (h : Points 1 → ℂ),
      T.theory.adjointLabel (T.toLabel (a 0).1 (a 0).2) = T.toLabel (b 0).1 (b 0).2 →
      Continuous h → HasCompactSupport h → tsupport h ⊆ {y | ∀ i, 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)} →
      ∀ r : ℝ, 0 ≤ r →
        (∫ x : Points 1, ∫ y : Points 1,
            FW (Fin.append a b)
              (Hierarchy.imaginaryTimes (WithLp.toLp 2 (Fin.append x.ofLp (fun i => y.ofLp i + EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis r)) : Points 2))
              (Hierarchy.spatialPoints (WithLp.toLp 2 (Fin.append x.ofLp (fun i => y.ofLp i + EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis r)) : Points 2)) *
            starRingEnd ℂ (h (WithLp.toLp 2 (fun i => x.ofLp i - (2 * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x.ofLp i)) • EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis (1 : ℝ)))) * h y) =
          ((∫ p, Real.exp (-(r * OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time p)) ∂(T.theory.energyMomentum.diagonal (ψ (b 0) h)) : ℝ) : ℂ))
    {m : ℝ} (hm : 0 < m)
    (hclust : ∀ (a b : Fin 1 → T.Tag) (f h : Points 1 → ℂ),
        Continuous f → HasCompactSupport f →
        tsupport f ⊆ {x | StrictMono (fun i => OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x i)) ∧ ∀ i, OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (x i) < 0} →
        Continuous h → HasCompactSupport h →
        tsupport h ⊆ {y | StrictMono (fun i => OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)) ∧ ∀ i, 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)} →
        ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
          ‖(∫ x : Points 1, ∫ y : Points 1,
              T.correlation (some T.selected) (Fin.append a b)
                (WithLp.toLp 2 (Fin.append x.ofLp
                  (fun i => y.ofLp i + EuclideanSpace.single OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis r))) * f x * h y) -
            (∫ x : Points 1, T.correlation (some T.selected) a x * f x) *
            (∫ y : Points 1, T.correlation (some T.selected) b y * h y)‖ ≤
            K * Real.exp (-m * r))
    (b : Fin 1 → T.Tag) (h : Points 1 → ℂ)
    (hc : Continuous h) (hcs : HasCompactSupport h)
    (hsupp : tsupport h ⊆ {y | ∀ i, 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)}) :
    (T.theory.energyMomentum.diagonal (ψ (b 0) h)).map OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (Ioo 0 m) = 0 := by
  obtain ⟨a0, ha0⟩ := hP.reconstruction.covers (T.theory.adjointLabel (T.toLabel (b 0).1 (b 0).2))
  have ha0' : T.toLabel a0.1 a0.2 = T.theory.adjointLabel (T.toLabel (b 0).1 (b 0).2) := ha0
  have hab : T.theory.adjointLabel (T.toLabel ((fun _ : Fin 1 => a0) 0).1 ((fun _ : Fin 1 => a0) 0).2) =
      T.toLabel (b 0).1 (b 0).2 := by
    show T.theory.adjointLabel (T.toLabel a0.1 a0.2) = _
    rw [ha0']
    exact adj_adj T.theory hP.reconstruction.wightman hP.reconstruction.faithful _
  exact gap_psi_adj T hP hA FW hFW_analytic hFW_euclid hFW_A hFW_boundary ψ hψ_laplace hm hclust
    (fun _ => a0) b h hab hc hcs hsupp

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
end C5S4Part

section C5S5aPart
/-! # C5 S5 part a (UNDER C4' (uniform exponent)): orthogonal-complement reduction and the boundary step.
Not yet S5: the remaining piece (χ ⊥ all ψ_{b,h} ⇒ G χ b = 0 on Im z > 0 for a.e. s) is OPEN. -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology

/-- Pure Hilbert space: v lies in the closed span of S if every χ orthogonal to S is orthogonal to v. -/
theorem mem_closure_span_of_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : Set E) (v : E) (h : ∀ χ : E, (∀ u ∈ S, inner ℂ χ u = 0) → inner ℂ χ v = 0) :
    v ∈ (Submodule.span ℂ S).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro χ hχ
  rw [Submodule.mem_orthogonal'] at hχ
  exact h χ (fun u hu => hχ u (Submodule.subset_span hu))

theorem spacetime_equiv : ∃ Φ : Spacetime ≃ᵐ ℝ × Space, MeasurePreserving Φ ∧
    ∀ x : Spacetime, Φ x = (OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time x, spatial x) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))
  have hsa3 : ∀ i : Fin 3, (3 : Fin 4).succAbove i = i.castSucc := fun i => Fin.succAbove_last_apply i
  refine ⟨(((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3))).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))),
    h3.comp (h2.comp h1), ?_⟩
  intro x
  refine Prod.ext rfl ?_
  first
    | (simp [spatial, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr]
       first
         | (funext i; simp only [Fin.removeNth]; exact congrArg x.ofLp (Fin.succAbove_last_apply i))
         | (funext i; exact congrArg x.ofLp (hsa3 i))
         | (ext i; simp [Fin.removeNth, hsa3])
         | (ext i; rfl))
    | (ext i; simp [spatial, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr,
        Fin.removeNth, hsa3])
    | (ext i; exact congrArg x.ofLp (hsa3 i))

/-- Boundary step: if G χ b vanishes on the upper half plane for a.e. s, then χ ⊥ φ_b(f) Ω (hG_boundary, frozen text). -/
theorem inner_field_eq_zero_of_G_zero {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (G : T.H.carrier → T.Tag → ℂ → Space → ℂ)
    (hG_boundary : ∀ (χ : T.H.carrier) (b : T.Tag) (f : TestFunction),
      Tendsto (fun r : ℝ => ∫ x : Spacetime, G χ b ((OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time x : ℂ) + (r : ℂ) * Complex.I) (spatial x) * f x)
        (𝓝[>] 0)
        (𝓝 (inner ℂ χ (T.theory.fields.field (T.toLabel b.1 b.2) f T.theory.fields.vacuum).1)))
    (χ : T.H.carrier) (b : T.Tag)
    (hz : ∀ᵐ s : Space, ∀ z : ℂ, 0 < z.im → G χ b z s = 0) (f : TestFunction) :
    inner ℂ χ (T.theory.fields.field (T.toLabel b.1 b.2) f T.theory.fields.vacuum).1 = 0 := by
  obtain ⟨Φ, hΦ, hΦx⟩ := spacetime_equiv
  have h2 : ∀ᵐ p : ℝ × Space, ∀ z : ℂ, 0 < z.im → G χ b z p.2 = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space))).ae hz
  have h3 := hΦ.quasiMeasurePreserving.ae h2
  have hzero : ∀ r : ℝ, 0 < r → ∫ x : Spacetime, G χ b ((OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time x : ℂ) + (r : ℂ) * Complex.I) (spatial x) * f x = 0 := by
    intro r hr
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h3] with x hx
    rw [hΦx] at hx
    have him : 0 < ((OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time x : ℂ) + (r : ℂ) * Complex.I).im := by
      simp [hr]
    simp only [Pi.zero_apply]
    rw [hx _ him, zero_mul]
  have hlim0 : Tendsto (fun r : ℝ => ∫ x : Spacetime, G χ b ((OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time x : ℂ) + (r : ℂ) * Complex.I) (spatial x) * f x)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr => (hzero r hr).symm)
  exact tendsto_nhds_unique (hG_boundary χ b f) hlim0

/-- S5 reduction: if every χ ⊥ Ω and ⊥ all admissible ψ_{b,h} has G χ b = 0 on Im z > 0 for a.e. s, then every
φ_b(f) Ω lies in the closed span of {Ω} ∪ {ψ_{b,h}}. -/
theorem field_mem_closure_span_psi_of_G {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (ψ : T.Tag → (Points 1 → ℂ) → T.H.carrier)
    (G : T.H.carrier → T.Tag → ℂ → Space → ℂ)
    (hG_boundary : ∀ (χ : T.H.carrier) (b : T.Tag) (f : TestFunction),
      Tendsto (fun r : ℝ => ∫ x : Spacetime, G χ b ((OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time x : ℂ) + (r : ℂ) * Complex.I) (spatial x) * f x)
        (𝓝[>] 0)
        (𝓝 (inner ℂ χ (T.theory.fields.field (T.toLabel b.1 b.2) f T.theory.fields.vacuum).1)))
    (hred : ∀ χ : T.H.carrier, inner ℂ χ T.theory.fields.vacuum.1 = 0 →
      (∀ (b : T.Tag) (h : Points 1 → ℂ), Continuous h → HasCompactSupport h →
        tsupport h ⊆ {y | ∀ i, 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)} → inner ℂ χ (ψ b h) = 0) →
      ∀ b : T.Tag, ∀ᵐ s : Space, ∀ z : ℂ, 0 < z.im → G χ b z s = 0)
    (b : T.Tag) (f : TestFunction) :
    (T.theory.fields.field (T.toLabel b.1 b.2) f T.theory.fields.vacuum).1 ∈
      (Submodule.span ℂ (insert T.theory.fields.vacuum.1
        {v | ∃ (b' : T.Tag) (h : Points 1 → ℂ), Continuous h ∧ HasCompactSupport h ∧
          tsupport h ⊆ {y | ∀ i, 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)} ∧ v = ψ b' h})).topologicalClosure := by
  refine mem_closure_span_of_orth _ _ (fun χ hχ => ?_)
  have hΩ : inner ℂ χ T.theory.fields.vacuum.1 = 0 := hχ _ (Set.mem_insert _ _)
  have hψ : ∀ (b' : T.Tag) (h : Points 1 → ℂ), Continuous h → HasCompactSupport h →
      tsupport h ⊆ {y | ∀ i, 0 < OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time (y i)} → inner ℂ χ (ψ b' h) = 0 :=
    fun b' h hc hs ht => hχ _ (Set.mem_insert_of_mem _ ⟨b', h, hc, hs, ht, rfl⟩)
  exact inner_field_eq_zero_of_G_zero T G hG_boundary χ b (hred χ hΩ hψ b) f

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
end C5S5aPart

section C5S5bPart
/-! # C5 S5 part b (UNDER C4' (uniform exponent)): identity theorem on the upper half plane from a.e. vanishing
on the imaginary ray. Still open for S5: de-smearing (χ ⊥ all ψ_{b,h} ⇒ a.e. (t,s), t>0: G χ b (tI) s = 0). -/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology

theorem upper_isPreconnected : IsPreconnected {z : ℂ | 0 < z.im} := by
  refine Convex.isPreconnected ?_
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq, Complex.add_im, Complex.smul_im, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with h0 | h0
  · subst h0
    have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · nlinarith [mul_pos h0 hx, mul_nonneg hb hy.le]

theorem zero_of_ray {G1 : ℂ → ℂ} (hd : DifferentiableOn ℂ G1 {z | 0 < z.im})
    (hray : (fun t : ℝ => G1 ((t : ℂ) * I)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0) :
    ∀ z : ℂ, 0 < z.im → G1 z = 0 := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have han : AnalyticOnNhd ℂ G1 {z | 0 < z.im} := hd.analyticOnNhd hU
  have hc : Continuous fun t : ℝ => (t : ℂ) * I := by fun_prop
  have hcont : ContinuousOn (fun t : ℝ => G1 ((t : ℂ) * I)) (Ioi 0) :=
    hd.continuousOn.comp hc.continuousOn (fun t ht => by simpa using ht)
  have hall : EqOn (fun t : ℝ => G1 ((t : ℂ) * I)) 0 (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq hray isOpen_Ioi hcont continuousOn_const
  have hfreq : ∃ᶠ z in 𝓝[≠] I, G1 z = 0 := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[≠] 1) (𝓝[≠] I) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
        intro h; apply ht; have := congrArg Complex.im h; simpa using this
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ), G1 ((t : ℂ) * I) = 0 := by
      have : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ), (0 : ℝ) < t := nhdsWithin_le_nhds (lt_mem_nhds (one_pos : (0 : ℝ) < 1))
      filter_upwards [this] with t ht
      simpa using hall ht
    exact ht.frequently hev.frequently
  have hI : I ∈ {z : ℂ | 0 < z.im} := by simp
  intro z hz
  simpa using han.eqOn_zero_of_preconnected_of_frequently_eq_zero upper_isPreconnected hI hfreq hz

/-- a.e. in s version, shaped for `field_mem_closure_span_psi_of_G`'s `hred`. -/
theorem ae_zero_of_ray {G : ℂ → Space → ℂ} (hd : ∀ s, DifferentiableOn ℂ (fun z => G z s) {z | 0 < z.im})
    (hray : ∀ᵐ s : Space, (fun t : ℝ => G ((t : ℂ) * I) s) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0) :
    ∀ᵐ s : Space, ∀ z : ℂ, 0 < z.im → G z s = 0 := by
  filter_upwards [hray] with s hs
  exact zero_of_ray (hd s) hs

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
end C5S5bPart

-- check 4 (session 142): set_option before docstring, synth heartbeats (run 51836277509)
section C5S5cPart
/-! # C5 S5 part c (UNDER C4' (uniform exponent)): de-smearing pieces (measurability of the ray function,
pullback of test functions on ℝ × Space to Points 1). -/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open scoped ContDiff

/-- Step 1: the cut ray function (t, s) ↦ 1_{Im > 0}(tI) · G(tI, s) is measurable. -/
theorem ray_cut_measurable {G : ℂ → Space → ℂ}
    (hd : ∀ s, DifferentiableOn ℂ (fun z => G z s) {z | 0 < z.im})
    (hm : ∀ z : ℂ, 0 < z.im → Measurable (fun s => G z s)) :
    Measurable (fun p : ℝ × Space => {z : ℂ | 0 < z.im}.indicator (fun z => G z p.2) ((p.1 : ℂ) * Complex.I)) := by
  have h1 := (C4hm.stronglyMeasurable_uncurry_uhp (S := Space) (f := fun s z => G z s) hd hm).measurable
  have h2 : Measurable (fun p : ℝ × Space => (p.2, (p.1 : ℂ) * Complex.I)) :=
    measurable_snd.prodMk ((Complex.measurable_ofReal.comp measurable_fst).mul_const _)
  exact h1.comp h2

/-- Step 1': on t > 0 the cut ray function is the ray function. -/
theorem ray_cut_eq {G : ℂ → Space → ℂ} (p : ℝ × Space) (hp : 0 < p.1) :
    {z : ℂ | 0 < z.im}.indicator (fun z => G z p.2) ((p.1 : ℂ) * Complex.I) = G ((p.1 : ℂ) * Complex.I) p.2 := by
  apply Set.indicator_of_mem
  show 0 < ((p.1 : ℂ) * Complex.I).im
  simpa using hp

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Step 3: the Euclidean orthogonality hypothesis (smeared over Points 1) gives vanishing of the
real smooth test integrals on ℝ × Space supported in positive time. -/
theorem ray_tests_zero {G : ℂ → Space → ℂ}
    (h0 : ∀ h : Points 1 → ℂ, Continuous h → HasCompactSupport h →
      tsupport h ⊆ {y | ∀ i, 0 < time (y i)} →
      ∫ y : Points 1, G ((time (y 0) : ℂ) * Complex.I) (spatial (y 0)) * h y = 0)
    (g0 : ℝ × Space → ℝ) (hg : ContDiff ℝ ∞ g0) (hc : HasCompactSupport g0)
    (hU : tsupport g0 ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set Space)) :
    ∫ p : ℝ × Space, g0 p • G ((p.1 : ℂ) * Complex.I) p.2 = 0 := by
  obtain ⟨Φ, hΦ, hΦx⟩ := q7_points1_equiv
  let L : Points 1 →ₗ[ℝ] ℝ × Space :=
    { toFun := fun x => (time (x 0), spatial (x 0))
      map_add' := fun a b => Prod.ext (by first | simp [time] | rfl) (by first | (ext i; simp [spatial]) | rfl)
      map_smul' := fun c a => Prod.ext (by first | simp [time] | rfl) (by first | (ext i; simp [spatial]) | rfl) }
  have hL : (L : Points 1 → ℝ × Space) = Φ := funext fun x => (hΦx x).symm
  have hbij : Function.Bijective L := by rw [hL]; exact Φ.bijective
  let E : Points 1 ≃L[ℝ] ℝ × Space := (LinearEquiv.ofBijective L hbij).toContinuousLinearEquiv
  have hE : ∀ x, E x = (time (x 0), spatial (x 0)) := by
    intro x
    first
      | (simp only [E, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.ofBijective_apply]; rfl)
      | (rw [hΦx x]; exact congrFun hL x ▸ rfl)
      | rfl
  let h : Points 1 → ℂ := fun x => ((g0 (E x) : ℝ) : ℂ)
  have hcont : Continuous h := Complex.continuous_ofReal.comp (hg.continuous.comp E.continuous)
  have hcs0 : HasCompactSupport (g0 ∘ E.toHomeomorph) := hc.comp_homeomorph E.toHomeomorph
  have hcs : HasCompactSupport h := hcs0.comp_left Complex.ofReal_zero
  have hsupp : tsupport h ⊆ {y | ∀ i, 0 < time (y i)} := by
    intro y hy
    have h1 : y ∈ tsupport (g0 ∘ E.toHomeomorph) := tsupport_comp_subset Complex.ofReal_zero _ hy
    rw [tsupport_comp_eq_preimage] at h1
    have h2 := (hU h1).1
    intro i
    rw [Subsingleton.elim i 0]
    simpa [hE] using h2
  have hz := h0 h hcont hcs hsupp
  calc ∫ p : ℝ × Space, g0 p • G ((p.1 : ℂ) * Complex.I) p.2
      = ∫ x : Points 1, (fun p : ℝ × Space => g0 p • G ((p.1 : ℂ) * Complex.I) p.2) (Φ x) :=
        (hΦ.integral_comp' _).symm
    _ = ∫ y : Points 1, G ((time (y 0) : ℂ) * Complex.I) (spatial (y 0)) * h y := by
        congr 1; funext x
        rw [hΦx x]
        show (g0 (time (x 0), spatial (x 0))) • G ((time (x 0) : ℂ) * Complex.I) (spatial (x 0)) =
          G ((time (x 0) : ℂ) * Complex.I) (spatial (x 0)) * ((g0 (E x) : ℝ) : ℂ)
        rw [hE, Complex.real_smul, mul_comm]
    _ = 0 := hz

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
end C5S5cPart

#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.ray_cut_measurable
#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.ray_tests_zero

-- session 143 check 2 (fix hfe: simp only under binders): section C5S5dPart (de-smearing steps 2 and 4 + S5 theorem), UNDER C4' (uniform exponent)
section C5S5dPart
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open scoped ContDiff

/-- Step 2a: the cut ray function is integrable on every box [δ, R] × {‖s‖ ≤ R}, δ > 0 (uniform (A)). -/
theorem ray_cut_integrableOn_box {G : ℂ → Space → ℂ}
    (hd : ∀ s, DifferentiableOn ℂ (fun z => G z s) {z | 0 < z.im})
    (hA : (∀ z : ℂ, 0 < z.im → Measurable (fun s : Space => G z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ R → δ ≤ z.im →
        IntegrableOn (fun s : Space => G z s) {s | ‖s‖ ≤ R} ∧
        ∫ s in {s : Space | ‖s‖ ≤ R}, ‖G z s‖ ≤ K * δ ^ (-N))
    {δ R : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun p : ℝ × Space => {z : ℂ | 0 < z.im}.indicator (fun z => G z p.2) ((p.1 : ℂ) * Complex.I))
      (Icc δ R ×ˢ {s : Space | ‖s‖ ≤ R}) := by
  obtain ⟨N, hN⟩ := hA.2
  obtain ⟨K, hK⟩ := hN R
  have hmeas := ray_cut_measurable hd hA.1
  have hδ1 : 0 < min δ 1 := lt_min hδ one_pos
  have hslice : ∀ t ∈ Icc δ R,
      IntegrableOn (fun s : Space => {z : ℂ | 0 < z.im}.indicator (fun z => G z s) ((t : ℂ) * Complex.I))
        {s : Space | ‖s‖ ≤ R} ∧
      ∫ s in {s : Space | ‖s‖ ≤ R}, ‖{z : ℂ | 0 < z.im}.indicator (fun z => G z s) ((t : ℂ) * Complex.I)‖
        ≤ K * (min δ 1) ^ (-N) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hδ ht.1
    have hfe : ∀ s : Space, {z : ℂ | 0 < z.im}.indicator (fun z => G z s) ((t : ℂ) * Complex.I) =
        G ((t : ℂ) * Complex.I) s := fun s => ray_cut_eq (G := G) (t, s) ht0
    simp only [hfe]
    have hz : ‖(t : ℂ) * Complex.I‖ ≤ R := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      exact ht.2
    have him : min δ 1 ≤ ((t : ℂ) * Complex.I).im := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linarith [min_le_left δ 1, ht.1]
    exact hK _ hδ1 (min_le_right _ _) _ hz him
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun t ht => (hslice t ht).1
  · have hint_m : StronglyMeasurable (fun t : ℝ => ∫ s, ‖{z : ℂ | 0 < z.im}.indicator (fun z => G z s)
        ((t : ℂ) * Complex.I)‖ ∂((volume : Measure Space).restrict {s : Space | ‖s‖ ≤ R})) :=
      (hmeas.stronglyMeasurable.norm).integral_prod_right'
    refine Measure.integrableOn_of_bounded (M := K * (min δ 1) ^ (-N)) ?_ hint_m.aestronglyMeasurable ?_
      |> fun h => (by simpa [IntegrableOn] using h)
    · simp [Real.volume_Icc]
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hslice t ht).2

/-- Step 2: local integrability of the cut ray function on the open set (0, ∞) × Space. -/
theorem ray_cut_locallyIntegrableOn {G : ℂ → Space → ℂ}
    (hd : ∀ s, DifferentiableOn ℂ (fun z => G z s) {z | 0 < z.im})
    (hA : (∀ z : ℂ, 0 < z.im → Measurable (fun s : Space => G z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ R → δ ≤ z.im →
        IntegrableOn (fun s : Space => G z s) {s | ‖s‖ ≤ R} ∧
        ∫ s in {s : Space | ‖s‖ ≤ R}, ‖G z s‖ ≤ K * δ ^ (-N)) :
    LocallyIntegrableOn
      (fun p : ℝ × Space => {z : ℂ | 0 < z.im}.indicator (fun z => G z p.2) ((p.1 : ℂ) * Complex.I))
      (Ioi (0 : ℝ) ×ˢ (univ : Set Space)) volume := by
  have hUo : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set Space)) := isOpen_Ioi.prod isOpen_univ
  first
    | rw [locallyIntegrableOn_iff hUo.isLocallyClosed]
    | rw [locallyIntegrableOn_iff (Or.inr hUo)]
  intro k hkU hk
  rcases k.eq_empty_or_nonempty with hke | hne
  · rw [hke]; exact integrableOn_empty
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
  obtain ⟨p0, hp0k, hp0⟩ := hk.exists_isMinOn hne continuous_fst.continuousOn
  have hδ : 0 < p0.1 := (hkU hp0k).1
  refine (ray_cut_integrableOn_box hd hA (R := R) hδ).mono_set ?_
  intro q hq
  have hqR : ‖q‖ ≤ R := by simpa using hR hq
  have hmin : p0.1 ≤ q.1 := hp0 hq
  refine ⟨⟨hmin, (Real.le_norm_self _).trans ((norm_fst_le q).trans hqR)⟩, ?_⟩
  show ‖q.2‖ ≤ R
  exact (norm_snd_le q).trans hqR

/-- Step 4 (de-smearing): Euclidean orthogonality on Points 1 ⇒ for a.e. s, G(tI, s) = 0 for a.e. t > 0. -/
theorem ray_ae_zero_of_orth {G : ℂ → Space → ℂ}
    (hd : ∀ s, DifferentiableOn ℂ (fun z => G z s) {z | 0 < z.im})
    (hA : (∀ z : ℂ, 0 < z.im → Measurable (fun s : Space => G z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ R → δ ≤ z.im →
        IntegrableOn (fun s : Space => G z s) {s | ‖s‖ ≤ R} ∧
        ∫ s in {s : Space | ‖s‖ ≤ R}, ‖G z s‖ ≤ K * δ ^ (-N))
    (h0 : ∀ h : Points 1 → ℂ, Continuous h → HasCompactSupport h →
      tsupport h ⊆ {y | ∀ i, 0 < time (y i)} →
      ∫ y : Points 1, G ((time (y 0) : ℂ) * Complex.I) (spatial (y 0)) * h y = 0) :
    ∀ᵐ s : Space, (fun t : ℝ => G ((t : ℂ) * Complex.I) s) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
  have hUo : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set Space)) := isOpen_Ioi.prod isOpen_univ
  have hmeas := ray_cut_measurable hd hA.1
  have htest : ∀ g0 : ℝ × Space → ℝ, ContDiff ℝ ∞ g0 → HasCompactSupport g0 →
      tsupport g0 ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set Space) →
      ∫ p, g0 p • {z : ℂ | 0 < z.im}.indicator (fun z => G z p.2) ((p.1 : ℂ) * Complex.I) = 0 := by
    intro g0 hg hc hU
    have he : (fun p : ℝ × Space => g0 p • {z : ℂ | 0 < z.im}.indicator (fun z => G z p.2) ((p.1 : ℂ) * Complex.I)) =
        fun p => g0 p • G ((p.1 : ℂ) * Complex.I) p.2 := by
      funext p
      by_cases hp : 0 < p.1
      · rw [ray_cut_eq p hp]
      · have hg0 : g0 p = 0 := by
          first
            | exact image_eq_zero_of_notMem_tsupport (fun h => hp (hU h).1)
            | exact image_eq_zero_of_nmem_tsupport (fun h => hp (hU h).1)
        simp [hg0]
    rw [he]
    exact ray_tests_zero h0 g0 hg hc hU
  have hae := q7n1_zero_ae_of_tests _ _ hUo (ray_cut_locallyIntegrableOn hd hA) htest
  rw [Measure.volume_eq_prod] at hae
  have h1 := Measure.ae_ae_of_ae_prod hae
  have hms : MeasurableSet {p : ℝ × Space | (p.1, p.2) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Space) →
      {z : ℂ | 0 < z.im}.indicator (fun z => G z p.2) ((p.1 : ℂ) * Complex.I) = 0} := by
    have heq : {p : ℝ × Space | (p.1, p.2) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Space) →
        {z : ℂ | 0 < z.im}.indicator (fun z => G z p.2) ((p.1 : ℂ) * Complex.I) = 0} =
        (Ioi (0 : ℝ) ×ˢ (univ : Set Space))ᶜ ∪
          (fun p : ℝ × Space => {z : ℂ | 0 < z.im}.indicator (fun z => G z p.2) ((p.1 : ℂ) * Complex.I)) ⁻¹' {0} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Prod.mk.eta]
      tauto
    rw [heq]
    exact (hUo.measurableSet.compl).union (hmeas (measurableSet_singleton 0))
  have h2 := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space))
    (p := fun t s => (t, s) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Space) →
      {z : ℂ | 0 < z.im}.indicator (fun z => G z s) ((t : ℂ) * Complex.I) = 0) hms).1 h1
  filter_upwards [h2] with s hs
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hs] with t ht htpos
  have h3 := ht ⟨htpos, mem_univ _⟩
  rw [ray_cut_eq (G := G) (t, s) htpos] at h3
  simpa using h3

/-- c5.S5 (UNDER C4' (uniform exponent)): with the frozen target's hG_analytic, hG_A, hG_euclid, hG_boundary,
for every tag b and test function f, φ_b(f) Ω lies in the closed span of Ω and all ψ_{b',h}
(h continuous, compact support, positive time). -/
theorem c5_s5_field_mem_closure_span_psi {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (ψ : T.Tag → (Points 1 → ℂ) → T.H.carrier)
    (G : T.H.carrier → T.Tag → ℂ → Space → ℂ)
    (hG_analytic : ∀ (χ : T.H.carrier) (b : T.Tag) (s : Space),
      DifferentiableOn ℂ (fun z => G χ b z s) {z : ℂ | 0 < z.im})
    (hG_A : ∀ (χ : T.H.carrier) (b : T.Tag),
      (∀ z : ℂ, 0 < z.im → Measurable (fun s : Space => G χ b z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ R → δ ≤ z.im →
        IntegrableOn (fun s : Space => G χ b z s) {s | ‖s‖ ≤ R} ∧
        ∫ s in {s : Space | ‖s‖ ≤ R}, ‖G χ b z s‖ ≤ K * δ ^ (-N))
    (hG_euclid : ∀ (χ : T.H.carrier) (b : T.Tag) (h : Points 1 → ℂ),
      Continuous h → HasCompactSupport h → tsupport h ⊆ {y | ∀ i, 0 < time (y i)} →
        inner ℂ χ (ψ b h) =
          ∫ y : Points 1, G χ b ((time (y.ofLp 0) : ℂ) * Complex.I) (spatial (y.ofLp 0)) * h y)
    (hG_boundary : ∀ (χ : T.H.carrier) (b : T.Tag) (f : TestFunction),
      Tendsto (fun r : ℝ => ∫ x : Spacetime, G χ b ((time x : ℂ) + (r : ℂ) * Complex.I) (spatial x) * f x)
        (𝓝[>] 0)
        (𝓝 (inner ℂ χ (T.theory.fields.field (T.toLabel b.1 b.2) f T.theory.fields.vacuum).1)))
    (b : T.Tag) (f : TestFunction) :
    (T.theory.fields.field (T.toLabel b.1 b.2) f T.theory.fields.vacuum).1 ∈
      (Submodule.span ℂ (insert T.theory.fields.vacuum.1
        {v | ∃ (b' : T.Tag) (h : Points 1 → ℂ), Continuous h ∧ HasCompactSupport h ∧
          tsupport h ⊆ {y | ∀ i, 0 < time (y i)} ∧ v = ψ b' h})).topologicalClosure := by
  refine field_mem_closure_span_psi_of_G T ψ G hG_boundary ?_ b f
  intro χ _ hψ b0
  refine ae_zero_of_ray (hG_analytic χ b0) (ray_ae_zero_of_orth (hG_analytic χ b0) (hG_A χ b0) ?_)
  intro h hc hs ht
  have e1 := (hG_euclid χ b0 h hc hs ht).symm.trans (hψ b0 h hc hs ht)
  first
    | exact e1
    | simpa using e1

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
end C5S5dPart

#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.ray_ae_zero_of_orth
#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.c5_s5_field_mem_closure_span_psi

-- session 143 check 2 (coercion fix): section C5S6aPart (S6 part a, B2 side), UNDER C4' (uniform exponent)
section C5S6aPart
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology

/-- B2: the diagonal spectral measure of a measurable region is the squared norm of the projected state. -/
theorem diag_real_eq_norm_sq {H : HilbertSpace} (E : EnergyMomentumMeasure H) {region : Set Spacetime}
    (hr : MeasurableSet region) (ψ : H.carrier) :
    (E.diagonal ψ).real region = ‖E.projection region ψ‖ ^ 2 := by
  have h1 := E.diagonalIdentity hr ψ
  have hidem : E.projection region (E.projection region ψ) = E.projection region ψ := by
    have := congrArg (fun A : H.Operator => A ψ) (E.intersection hr hr)
    simpa [Set.inter_self] using this
  have h2 : inner ℂ ψ (E.projection region ψ) = ((‖E.projection region ψ‖ ^ 2 : ℝ) : ℂ) := by
    calc inner ℂ ψ (E.projection region ψ)
        = inner ℂ ψ (E.projection region (E.projection region ψ)) := by rw [hidem]
      _ = inner ℂ ((E.projection region).adjoint ψ) (E.projection region ψ) :=
          (ContinuousLinearMap.adjoint_inner_left (E.projection region) (E.projection region ψ) ψ).symm
      _ = inner ℂ (E.projection region ψ) (E.projection region ψ) := by rw [E.selfAdjoint hr]
      _ = ((‖E.projection region ψ‖ ^ 2 : ℝ) : ℂ) := by
          have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E.projection region ψ)
          first
            | exact h.trans (Complex.ofReal_pow _ _).symm
            | exact_mod_cast h
            | (rw [h]; simp)
            | (rw [h]; rfl)
  exact Complex.ofReal_injective (h1.trans h2)

/-- B2, energy-shell form used by C5d: ((diagonal ψ).map time).real (Ioo 0 m) = ‖P ψ‖². -/
theorem diag_map_time_real {H : HilbertSpace} (E : EnergyMomentumMeasure H) (m : ℝ) (ψ : H.carrier) :
    ((E.diagonal ψ).map time).real (Ioo 0 m) = ‖E.projection (time ⁻¹' Ioo 0 m) ψ‖ ^ 2 := by
  have hm : MeasurableSet (time ⁻¹' Ioo (0 : ℝ) m) := time_continuous.measurable measurableSet_Ioo
  rw [Measure.real, Measure.map_apply time_continuous.measurable measurableSet_Ioo]
  exact diag_real_eq_norm_sq E hm ψ

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
end C5S6aPart

#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.diag_map_time_real

-- session 144 check 3: section C5S6bPart (C5a paste + vacuum spectral fact), UNDER C4' (uniform exponent)
section C5S6bPart
open MeasureTheory Set Filter
namespace C5a

theorem diagonal_eq_zero_iff {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2) (ψ : H) :
    μ ψ s = 0 ↔ P ψ = 0 := by
  constructor
  · intro h
    have hr : (μ ψ).real s = 0 := by
      rw [measureReal_eq_zero_iff]
      exact h
    have hn : ‖P ψ‖ ^ 2 = 0 := (hdiag ψ).symm.trans hr
    have hn0 : ‖P ψ‖ = 0 := by nlinarith [norm_nonneg (P ψ)]
    exact norm_eq_zero.mp hn0
  · intro h
    have hr : (μ ψ).real s = 0 := by
      rw [hdiag ψ, h]
      simp
    rw [measureReal_eq_zero_iff] at hr
    exact hr

/-- Closed-span form of P7: vanishing on `D` propagates to the closed linear span of `D`. -/
theorem diagonal_eq_zero_on_closedSpan {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2)
    (D : Set H) (hμD : ∀ ψ ∈ D, μ ψ s = 0) :
    ∀ ψ ∈ (Submodule.span ℂ D).topologicalClosure, μ ψ s = 0 := by
  have hspan : Submodule.span ℂ D ≤ LinearMap.ker (P : H →ₗ[ℂ] H) := by
    rw [Submodule.span_le]
    intro ψ hψ
    exact (diagonal_eq_zero_iff μ P hdiag ψ).1 (hμD ψ hψ)
  have hclosed : IsClosed ((LinearMap.ker (P : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
    P.isClosed_ker
  intro ψ hψ
  have hker : ψ ∈ LinearMap.ker (P : H →ₗ[ℂ] H) :=
    Submodule.topologicalClosure_minimal (Submodule.span ℂ D) hspan hclosed hψ
  exact (diagonal_eq_zero_iff μ P hdiag ψ).2 hker

/-- With the vacuum: D ∪ {Ω} (vacuum atom handled separately by C5's caller). -/
theorem diagonal_eq_zero_on_closedSpan_insert {H α : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace α] (μ : H → Measure α) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (P : H →L[ℂ] H) {s : Set α} (hdiag : ∀ ψ, (μ ψ).real s = ‖P ψ‖ ^ 2)
    (Ω : H) (D : Set H) (hμD : ∀ ψ ∈ D, μ ψ s = 0) (hμΩ : μ Ω s = 0) :
    ∀ ψ ∈ (Submodule.span ℂ (insert Ω D)).topologicalClosure, μ ψ s = 0 := by
  apply diagonal_eq_zero_on_closedSpan μ P hdiag
  intro ψ hψ
  rcases hψ with rfl | hψ
  · exact hμΩ
  · exact hμD ψ hψ

end C5a

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology

/-- The vacuum is translation invariant (W2 vacuumInvariant + translationCompatibility). -/
theorem vacuum_translation_fixed {H : HilbertSpace} {L : FieldLabels} (θ : WightmanTheory H L)
    (hW2 : θ.W2) (x : Spacetime) :
    θ.translations.operator x θ.fields.vacuum.1 = θ.fields.vacuum.1 := by
  rw [← θ.translationCompatibility x]
  exact hW2.vacuumInvariant _

/-- Vacuum spectral fact: the diagonal measure of the vacuum is a point mass at 0. -/
theorem vacuum_diag_eq_dirac {H : HilbertSpace} {L : FieldLabels} (θ : WightmanTheory H L)
    (hW0 : θ.W0) (hW2 : θ.W2) :
    θ.energyMomentum.diagonal θ.fields.vacuum.1 =
      (θ.energyMomentum.diagonal θ.fields.vacuum.1 univ) • Measure.dirac (0 : Spacetime) := by
  set μ := θ.energyMomentum.diagonal θ.fields.vacuum.1 with hμ
  haveI : IsFiniteMeasure ((μ univ) • Measure.dirac (0 : Spacetime)) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, measure_univ (μ := Measure.dirac (0 : Spacetime)), mul_one]
    exact measure_lt_top _ _⟩
  apply Measure.ext_of_charFun
  funext t
  have ht := hW0.spectralRepresentation θ.fields.vacuum.1 t
  have h0 := hW0.spectralRepresentation θ.fields.vacuum.1 0
  rw [vacuum_translation_fixed θ hW2] at ht h0
  rw [← hμ] at ht h0
  rw [ht, ← h0, charFun_zero, charFun_apply, integral_smul_measure, integral_dirac]
  simp [Measure.real]

/-- Vacuum part of S6: no spectral mass of the vacuum at energies in (0, m). -/
theorem vacuum_map_time_Ioo {H : HilbertSpace} {L : FieldLabels} (θ : WightmanTheory H L)
    (hW0 : θ.W0) (hW2 : θ.W2) (m : ℝ) :
    (θ.energyMomentum.diagonal θ.fields.vacuum.1).map time (Ioo 0 m) = 0 := by
  have hS : MeasurableSet (time ⁻¹' Ioo (0 : ℝ) m) := time_continuous.measurable measurableSet_Ioo
  rw [Measure.map_apply time_continuous.measurable measurableSet_Ioo, vacuum_diag_eq_dirac θ hW0 hW2,
    Measure.smul_apply, Measure.dirac_apply' _ hS]
  have h0 : (0 : Spacetime) ∉ time ⁻¹' Ioo (0 : ℝ) m := by
    simp [time]
  simp [Set.indicator_of_notMem h0]

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1
end C5S6bPart

#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.C5S1.vacuum_map_time_Ioo

-- session 144 check 3: section C5S6FinalPart (frozen C5 target, UNDER C4' (uniform exponent); plain C4 stays OPEN)
section C5S6FinalPart
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex Filter Topology
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.Hierarchy

theorem c5_camp3a_under_c4prime_uniform_exponent {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    {m : ℝ} (hm : 0 < m)
    (hclust : ∀ (a b : Fin 1 → T.Tag) (f h : Points 1 → ℂ),
        Continuous f → HasCompactSupport f →
        tsupport f ⊆ {x | StrictMono (fun i => time (x i)) ∧ ∀ i, time (x i) < 0} →
        Continuous h → HasCompactSupport h →
        tsupport h ⊆ {y | StrictMono (fun i => time (y i)) ∧ ∀ i, 0 < time (y i)} →
        ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
          ‖(∫ x : Points 1, ∫ y : Points 1,
              T.correlation (some T.selected) (Fin.append a b)
                (WithLp.toLp 2 (Fin.append x.ofLp
                  (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) * f x * h y) -
            (∫ x : Points 1, T.correlation (some T.selected) a x * f x) *
            (∫ y : Points 1, T.correlation (some T.selected) b y * h y)‖ ≤
            K * Real.exp (-m * r))
    (FW : (Fin 2 → T.Tag) → (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ)
    (hFW_analytic : ∀ (v : Fin 2 → T.Tag) (s : Fin 2 → Space),
      DifferentiableOn ℂ (fun z => FW v z s) (orderedTube 2))
    (hFW_euclid : ∀ (v : Fin 2 → T.Tag) (t : Fin 2 → ℝ), StrictMono t →
      Continuous (fun s : Fin 2 → Space => FW v (fun i => (t i : ℂ) * Complex.I) s))
    (hFW_A : ∀ v : Fin 2 → T.Tag,
      (∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin 2 → Space) => FW v z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => FW v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖FW v z s‖ ≤ K * δ ^ (-N))
    (hFW_boundary : ∀ (v : Fin 2 → T.Tag) (height : Fin 2 → ℝ), StrictMono height →
      ∀ tests : Fin 2 → TestFunction,
      Tendsto (fun r => ∫ x : Points 2, FW v (complexShift r height x) (spatialPoints x) *
        tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests)))
    (ψ : T.Tag → (Points 1 → ℂ) → T.H.carrier)
    (hψ_laplace : ∀ (a b : Fin 1 → T.Tag) (h : Points 1 → ℂ),
      T.theory.adjointLabel (T.toLabel (a 0).1 (a 0).2) = T.toLabel (b 0).1 (b 0).2 →
      Continuous h → HasCompactSupport h → tsupport h ⊆ {y | ∀ i, 0 < time (y i)} →
      ∀ r : ℝ, 0 ≤ r →
        (∫ x : Points 1, ∫ y : Points 1,
            FW (Fin.append a b)
              (imaginaryTimes (WithLp.toLp 2 (Fin.append x.ofLp
                (fun i => y.ofLp i + EuclideanSpace.single timeAxis r)) : Points 2))
              (spatialPoints (WithLp.toLp 2 (Fin.append x.ofLp
                (fun i => y.ofLp i + EuclideanSpace.single timeAxis r)) : Points 2)) *
            starRingEnd ℂ (h (WithLp.toLp 2 (fun i =>
              x.ofLp i - (2 * time (x.ofLp i)) • EuclideanSpace.single timeAxis (1 : ℝ)))) * h y) =
          ((∫ p, Real.exp (-(r * time p)) ∂(T.theory.energyMomentum.diagonal (ψ (b 0) h)) : ℝ) : ℂ))
    (G : T.H.carrier → T.Tag → ℂ → Space → ℂ)
    (hG_analytic : ∀ (χ : T.H.carrier) (b : T.Tag) (s : Space),
      DifferentiableOn ℂ (fun z => G χ b z s) {z : ℂ | 0 < z.im})
    (hG_A : ∀ (χ : T.H.carrier) (b : T.Tag),
      (∀ z : ℂ, 0 < z.im → Measurable (fun s : Space => G χ b z s)) ∧
      ∃ N : ℝ, ∀ R : ℝ, ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ R → δ ≤ z.im →
        IntegrableOn (fun s : Space => G χ b z s) {s | ‖s‖ ≤ R} ∧
        ∫ s in {s : Space | ‖s‖ ≤ R}, ‖G χ b z s‖ ≤ K * δ ^ (-N))
    (hG_euclid : ∀ (χ : T.H.carrier) (b : T.Tag) (h : Points 1 → ℂ),
      Continuous h → HasCompactSupport h → tsupport h ⊆ {y | ∀ i, 0 < time (y i)} →
        inner ℂ χ (ψ b h) =
          ∫ y : Points 1, G χ b ((time (y.ofLp 0) : ℂ) * Complex.I) (spatial (y.ofLp 0)) * h y)
    (hG_boundary : ∀ (χ : T.H.carrier) (b : T.Tag) (f : TestFunction),
      Tendsto (fun r : ℝ => ∫ x : Spacetime, G χ b ((time x : ℂ) + (r : ℂ) * Complex.I) (spatial x) * f x)
        (𝓝[>] 0)
        (𝓝 (inner ℂ χ (T.theory.fields.field (T.toLabel b.1 b.2) f T.theory.fields.vacuum).1))) :
    ∀ φ ∈ (Submodule.span ℂ (insert T.theory.fields.vacuum.1
        (Set.range fun p : T.Tag × TestFunction =>
          (T.theory.fields.field (T.toLabel p.1.1 p.1.2) p.2 T.theory.fields.vacuum).1))).topologicalClosure,
      (T.theory.energyMomentum.diagonal φ).map time (Ioo 0 m) = 0 := by
  intro φ hφ
  have hW0 := hP.reconstruction.wightman.w0
  have hW2 := hP.reconstruction.wightman.w2
  have hsub : (Submodule.span ℂ (insert T.theory.fields.vacuum.1
        (Set.range fun p : T.Tag × TestFunction =>
          (T.theory.fields.field (T.toLabel p.1.1 p.1.2) p.2 T.theory.fields.vacuum).1))).topologicalClosure ≤
      (Submodule.span ℂ (insert T.theory.fields.vacuum.1
        {v | ∃ (b' : T.Tag) (h : Points 1 → ℂ), Continuous h ∧ HasCompactSupport h ∧
          tsupport h ⊆ {y | ∀ i, 0 < time (y i)} ∧ v = ψ b' h})).topologicalClosure := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]
    rintro x (rfl | ⟨p, rfl⟩)
    · exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact C5S1.c5_s5_field_mem_closure_span_psi T ψ G hG_analytic hG_A hG_euclid hG_boundary p.1 p.2
  haveI hfin : ∀ ψ' : T.H.carrier,
      IsFiniteMeasure ((fun ψ' => (T.theory.energyMomentum.diagonal ψ').map time) ψ') :=
    fun ψ' => Measure.isFiniteMeasure_map _ _
  refine C5a.diagonal_eq_zero_on_closedSpan (fun ψ' => (T.theory.energyMomentum.diagonal ψ').map time)
    (T.theory.energyMomentum.projection (time ⁻¹' Ioo 0 m))
    (fun ψ' => C5S1.diag_map_time_real T.theory.energyMomentum m ψ') _ ?_ φ (hsub hφ)
  rintro x (rfl | ⟨b', h, hc, hcs, hsupp, rfl⟩)
  · exact C5S1.vacuum_map_time_Ioo T.theory hW0 hW2 m
  · exact C5S1.gap_psi T hP hA FW hFW_analytic hFW_euclid hFW_A hFW_boundary ψ hψ_laplace hm hclust
      (fun _ => b') h hc hcs hsupp

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
end C5S6FinalPart

#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.c5_camp3a_under_c4prime_uniform_exponent

/-- The theorem `c5_camp3a_under_c4prime_uniform_exponent` under a name that also says that the P1 hypotheses are
assumed. Same statement, by reference; nothing is added or removed. Assumed: the official `Properties` of `T`; the C4′ growth
bound (one exponent for all radii, for every number of points); clustering of one field against one field; the P1
hypotheses on `FW`, `ψ` and `G`. -/
alias OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.c5_camp3a_under_c4prime_uniform_exponent_and_P1 :=
  OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.c5_camp3a_under_c4prime_uniform_exponent

#print axioms OMA.R_wpc_yang_mills_existence_and_mass_gap_R12.c5_camp3a_under_c4prime_uniform_exponent_and_P1
