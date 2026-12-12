import Mathlib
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

#print axioms C4a2.continuous_clamp
#print axioms C4a2.wedgeIntegral_congr_rect
#print axioms C4a2.continuousOn_wedgeIntegral_right
#print axioms C4a2.iterPrim_clamp_measurable_continuous
#print axioms C4a2.iterPrim_clamp_hasDerivAt
