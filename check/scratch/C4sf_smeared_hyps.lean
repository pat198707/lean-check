import Mathlib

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

#print axioms C4h.differentiableOn_integral
#print axioms C4hm.stronglyMeasurable_uncurry_uhp
#print axioms C4sf.differentiableOn_smeared
#print axioms C4sf.measurable_smeared
#print axioms C4sf.hfm_hF_smeared
