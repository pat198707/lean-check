import Mathlib

/-! # C4e3: integration by parts and edge limit with a parameter-dependent test (camp 3, pure Mathlib)

The C4b glue (integration by parts under a parameter integral, then the edge limit by dominated convergence)
generalised to a smooth compactly supported test `Φ p` that may depend on the parameter `p`. This is needed
when the tests are not products of a function of the parameter and a function of the line variable, e.g.
tensor tests written in shear coordinates. The file first repeats, unchanged, the C4b file (which itself
repeats the one-variable pieces of B4), then adds section C4e3. -/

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

#print axioms C4e3.param_ibp_dep
#print axioms C4e3.tendsto_param_line_integral_dep
#print axioms C4e3.tendsto_param_ibp_dep
