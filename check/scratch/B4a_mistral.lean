import Mathlib

open MeasureTheory Set
open scoped ContDiff

namespace B4a

/-! ### Support lemmas -/

lemma eq_zero_of_notMem_tsupport {f : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra hne
  exact hx (subset_closure (Function.mem_support.2 hne))

lemma hasCompactSupport_of_tsupport_subset_of_isCompact {f : ℝ → ℝ} {K : Set ℝ}
    (hK : IsCompact K) (h : tsupport f ⊆ K) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset hK isClosed_closure h

lemma tsupport_sub_mul_subset {f g : ℝ → ℝ} {k : ℝ} :
    tsupport (fun x => f x - k * g x) ⊆ tsupport f ∪ tsupport g := by
  calc tsupport (fun x => f x - k * g x)
      = closure (support fun x => f x - k * g x) := rfl
    _ ⊆ closure (support f ∪ support g) := by
        refine closure_mono fun z hz => ?_
        rw [Function.mem_support] at hz
        by_contra hc
        have h1 : f z = 0 := by
          by_contra hh; exact hc (Or.inl (Function.mem_support.2 hh))
        have h2 : g z = 0 := by
          by_contra hh; exact hc (Or.inr (Function.mem_support.2 hh))
        exact hz (by simp [h1, h2])
    _ = closure (support f) ∪ closure (support g) := closure_union
    _ = tsupport f ∪ tsupport g := rfl

/-- A compact `tsupport f ⊆ (A,B)` sits in a strictly smaller closed interval. -/
lemma exists_Icc_of_tsupport {A B : ℝ} {f : ℝ → ℝ} (hs : HasCompactSupport f)
    (hts : tsupport f ⊆ Ioo A B) :
    ∃ a b, A < a ∧ b < B ∧ a ≤ b ∧ tsupport f ⊆ Icc a b := by
  classical
  by_cases hne : (tsupport f).Nonempty
  · have hK : IsCompact (tsupport f) := hs
    have hcl : IsClosed (tsupport f) := isClosed_closure
    refine ⟨sInf (tsupport f), sSup (tsupport f), ?_, ?_, sInf_le_sSup hne hK.bddAbove, ?_⟩
    · exact (hts (hcl.sInf_mem hne hK.bddBelow)).1
    · exact (hts (hcl.sSup_mem hne hK.bddAbove)).2
    · exact fun x hx => ⟨sInf_le hx, le_sSup hx⟩
  · refine ⟨(A + B) / 2, (A + B) / 2, by linarith, by linarith, le_refl _, ?_⟩
    have h0 : tsupport f = ∅ := by simpa using hne
    rw [h0]
    exact Set.empty_subset _

lemma deriv_eq_zero_of_eventuallyEq_zero {f : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] 0) :
    deriv f x = 0 :=
  ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h).deriv

lemma iteratedDeriv_eq_zero_of_notMem_tsupport :
    ∀ (f : ℝ → ℝ) (k : ℕ) (x : ℝ), x ∉ tsupport f → iteratedDeriv k f x = 0 := by
  classical
  intro f k
  induction k with
  | zero => intro x hx; exact eq_zero_of_notMem_tsupport hx
  | succ k ih =>
    intro x hx
    obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball x ε ∩ support f = ∅ := by
      by_contra hc
      push_neg at hc
      exact hx (Metric.mem_closure.2 fun r hr => by
        obtain ⟨y, _, hy2⟩ := hc r hr
        exact subset_closure hy2)
    have hU : ∀ y ∈ Metric.ball x ε, f y = 0 := fun y hy => by
      by_contra hne
      exact hball (Set.mem_inter hy (Function.mem_support.2 hne))
    have hdz : ∀ z ∈ Metric.ball x ε, deriv f z = 0 := fun z hz =>
      deriv_eq_zero_of_eventuallyEq_zero
        (eventually_nhds_iff.2 ⟨Metric.ball x ε, fun w hw => hU w hw, Metric.isOpen_ball, hz⟩)
    have hxs : x ∉ tsupport (deriv f) := by
      intro hxc
      obtain ⟨z, hz1, hz2⟩ := Metric.mem_closure.1 hxc (ε / 2) (by linarith)
      have hzin : z ∈ Metric.ball x ε :=
        Metric.mem_ball.2 (lt_of_lt_of_le (Metric.mem_ball.1 hz1) (by linarith))
      exact (Function.mem_support.1 hz2) (hdz z hzin)
    rw [iteratedDeriv_succ]
    exact ih (deriv f) x hxs

lemma tsupport_iteratedDeriv_subset {m : ℕ} {f : ℝ → ℝ} :
    tsupport (iteratedDeriv m f) ⊆ tsupport f := by
  classical
  calc tsupport (iteratedDeriv m f) = closure (support (iteratedDeriv m f)) := rfl
    _ ⊆ closure (tsupport f) := by
        refine closure_mono fun z hz => ?_
        rw [Function.mem_support] at hz
        by_contra hcz
        exact hz (iteratedDeriv_eq_zero_of_notMem_tsupport f m z hcz)
    _ = tsupport f := (isClosed_closure (support f)).closure_eq

lemma interval_integral_eq_zero_of_eq_zero_on {c d : ℝ} {θ : ℝ → ℝ}
    (h : ∀ z ∈ Ι c d, θ z = 0) : ∫ x in c..d, θ x = 0 := by
  classical
  rw [show ∫ x in c..d, θ x = ∫ x in Ι c d, θ x from rfl,
    ← MeasureTheory.integral_indicator (Set.measurableSet_uIoc)]
  have hfun : Set.indicator (Ι c d) θ = Set.indicator (Ι c d) (fun _ => (0 : ℝ)) := by
    funext x
    by_cases hx : x ∈ Ι c d
    · simp [Set.indicator_of_mem hx, h x hx]
    · simp [Set.indicator_of_notMem hx]
  rw [hfun]
  simp [Set.indicator_apply]

lemma integral_eq_interval_of_zero_off_Ioo {A B : ℝ} {θ : ℝ → ℝ}
    (h0 : ∀ x ∉ Ioo A B, θ x = 0) : ∫ x, θ x = ∫ x in A..B, θ x := by
  classical
  have hfun : θ = Set.indicator (Ι A B) θ := by
    funext x
    by_cases hx : x ∈ Ι A B
    · simp [Set.indicator_of_mem hx]
    · have hx' : x ∉ Ioo A B := by
        intro hc
        rcases le_or_lt A B with hAB | hAB
        · refine hx (Set.mem_uIoc.2 ⟨?_, ?_⟩)
          · rw [min_eq_left hAB]; exact hc.1
          · rw [max_eq_right hAB]; exact hc.2.le
        · exact absurd (hc.1.trans (hc.2.trans hAB)) (lt_irrefl A)
      simp [Set.indicator_of_notMem hx, h0 x hx']
  show ∫ x, θ x = ∫ x in Ι A B, θ x
  rw [hfun, MeasureTheory.integral_indicator (Set.measurableSet_uIoc)]

/-! ### The bump -/

lemma exists_bump {A B : ℝ} (hAB : A < B) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioo A B ∧ ∫ x, χ x = 1 := by
  classical
  have hd0 : (0 : ℝ) < (B - A) / 2 := by positivity
  have h43 : (B - A) / 4 < 3 * (B - A) / 8 := by field_simp; linarith
  set c : ℝ := (A + B) / 2 with hcd
  set r : ℝ := 3 * (B - A) / 8 with hrd
  have he1 : c - r = A + (B - A) / 8 := by rw [hcd, hrd]; field_simp
  have he2 : c + r = B - (B - A) / 8 := by rw [hcd, hrd]; field_simp
  have h4 : (0 : ℝ) < (B - A) / 8 := by positivity
  let b : ContDiffBump c := ⟨(B - A) / 4, r, ⟨by positivity, h43⟩⟩
  have hrO : b.rOut = 3 * (B - A) / 8 := rfl
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.integral_normed⟩
  intro x hx
  rw [b.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, hrO] at hx
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [Set.mem_Ioo]
  constructor
  · linarith
  · linarith

/-! ### Local integrability of a test function times u (OPEN STEP) -/

/-- Multiplying `u` by a smooth compactly supported test function gives an integrable function. -/
lemma integrable_mul_contDiff_tsupport {A B : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (hts : tsupport f ⊆ Ioo A B) :
    MeasureTheory.Integrable (fun x => ((f x : ℝ) : ℂ) * u x) volume := by
  sorry

/-! ### Linearity of iterated derivative under `f - k * g` -/

lemma iteratedDeriv_sub_const_mul {m : ℕ} {k : ℝ} {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    iteratedDeriv m (fun x => f x - k * g x)
      = fun x => iteratedDeriv m f x - k * iteratedDeriv m g x := by
  classical
  induction m with
  | zero => funext x; simp [iteratedDeriv_zero]
  | succ m ih =>
    have hd : ∀ x, HasDerivAt (fun y => f y - k * g y) (deriv f x - k * deriv g x) x := by
      intro x
      have h1 : HasDerivAt f (deriv f x) x := (hf x).hasDerivAt
      have h2 : HasDerivAt g (deriv g x) x := (hg x).hasDerivAt
      exact h1.sub (h2.const_mul k)
    have hdeq : deriv (fun y => f y - k * g y) = fun y => deriv f y - k * deriv g y :=
      funext fun x => (hd x).deriv
    rw [iteratedDeriv_succ, hdeq, ih, ← iteratedDeriv_succ, ← iteratedDeriv_succ]

/-! ### Lemma Z: zero-mean test functions are derivatives of tests -/

lemma exists_antideriv_of_integral_eq_zero {A B : ℝ} {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (hts : tsupport θ ⊆ Ioo A B)
    (h0 : ∫ x, θ x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo A B ∧
      ∀ x, deriv ψ x = θ x := by
  classical
  obtain ⟨a, b, ha, hb, hab, htsab⟩ := exists_Icc_of_tsupport hs hts
  have hθin : ∀ x ∉ Icc a b, θ x = 0 := fun x hx =>
    eq_zero_of_notMem_tsupport fun hc => hx (htsab hc)
  have hint0 : ∀ ⦃c d : ℝ⦄, (∀ z ∈ Ι c d, θ z = 0) → ∫ x in c..d, θ x = 0 :=
    fun hd => interval_integral_eq_zero_of_eq_zero_on hd
  have hψvan : ∀ x ∉ Icc a b, ∫ y in A..x, θ y = 0 := by
    intro x hx
    rcases lt_or_le x a with hxa | hxa
    · rcases le_or_lt x A with h1 | h1
      · have hyz : ∀ y ∈ Ι x A, y ∉ Icc a b := by
          intro y hy hc
          have hy2 := Set.mem_uIoc.1 hy
          rw [max_eq_right h1] at hy2
          exact absurd ((Set.mem_Icc.1 hc).1.trans hy2.2) (not_lt.2 (le_of_lt ha))
        rw [intervalIntegral.integral_symm, hint0 hyz]
        simp
      · exact hint0 (fun y hy => hθin y (fun hc => by
          have hy2 := Set.mem_uIoc.1 hy
          rw [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1)] at hy2
          exact absurd (Set.mem_Icc.1 hc).1 (not_lt.2 (lt_of_le_of_lt hy2.2 hxa))))
    · have hxb : b < x := by
        rcases le_or_lt x b with hle | hgt
        · exact absurd (Set.mem_Icc.2 ⟨hxa, hle⟩) hx
        · exact hgt
      have hψb : ∫ y in A..b, θ y = 0 := by
        have h1 : ∫ y in A..B, θ y = ∫ y in A..b, θ y + ∫ y in b..B, θ y :=
          intervalIntegral.integral_add_adjacent_intervals (le_of_lt (ha.trans hab))
        have h2 : ∫ y in b..B, θ y = 0 := hint0 (fun y hy => hθin y (fun hc => by
          have hy2 := Set.mem_uIoc.1 hy
          rw [min_eq_left (le_of_lt hb)] at hy2
          exact absurd (Set.mem_Icc.1 hc).2 (not_le.2 hy2.1)))
        have h3 : ∫ y in A..B, θ y = ∫ z, θ z :=
          integral_eq_interval_of_zero_off_Ioo
            (fun z hz => eq_zero_of_notMem_tsupport fun hc => hz (hts hc))
        rw [h1, h2, h3, h0]
        ring
      rw [← intervalIntegral.integral_add_adjacent_intervals (le_of_lt (ha.trans hab)), hψb,
        hint0 (fun y hy => hθin y (fun hc => by
          have hy2 := Set.mem_uIoc.1 hy
          rw [min_eq_left (le_of_lt hxb)] at hy2
          exact absurd (Set.mem_Icc.1 hc).2 (not_le.2 hy2.1)))]
      ring
  have hψsub : tsupport (fun x => ∫ y in A..x, θ y) ⊆ Icc a b := by
    calc tsupport (fun x => ∫ y in A..x, θ y)
        = closure (support fun x => ∫ y in A..x, θ y) := rfl
      _ ⊆ closure (Icc a b) := by
          refine closure_mono fun z hz => ?_
          rw [Function.mem_support] at hz
          by_contra hzc
          exact hz (hψvan z hzc)
      _ = Icc a b := isClosed_Icc.closure_eq
  refine ⟨fun x => ∫ y in A..x, θ y, ?_,
    hasCompactSupport_of_tsupport_subset_of_isCompact
      (isCompact_Icc (le_of_lt ha) (le_of_lt hb)) hψsub, ?_, ?_⟩
  · refine (contDiff_infty_iff_deriv).2 ⟨fun x => ?_, ?_⟩
    · exact ((hθ.continuous.integral_hasStrictDerivAt A x).hasDerivAt).differentiableAt
    · have hde : deriv (fun x => ∫ y in A..x, θ y) = θ :=
        funext fun x => ((hθ.continuous.integral_hasStrictDerivAt A x).hasDerivAt.deriv)
      rw [hde]
      exact hθ
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Set.mem_Icc.1 (hψsub hx)
    exact ⟨lt_of_lt_of_le ha hx1, lt_of_le_of_lt hx2 hb⟩
  · intro x
    exact ((hθ.continuous.integral_hasStrictDerivAt A x).hasDerivAt).deriv

/-! ### Key step: L(φ) = (∫φ) · L(χ) -/

lemma integral_iteratedDeriv_eq {m : ℕ} {A B : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, ((iteratedDeriv (m + 1) φ x : ℝ) : ℂ) * u x = 0)
    (φ : ℝ → ℝ) (hφC : ContDiff ℝ ∞ φ) (hφS : HasCompactSupport φ) (hφT : tsupport φ ⊆ Ioo A B)
    (χ : ℝ → ℝ) (hχC : ContDiff ℝ ∞ χ) (hχS : HasCompactSupport χ) (hχT : tsupport χ ⊆ Ioo A B)
    (hχI : ∫ x, χ x = 1) :
    ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x
        = ((∫ x, φ x : ℝ) : ℂ) * ∫ x, ((iteratedDeriv m χ x : ℝ) : ℂ) * u x := by
  classical
  set k : ℝ := ∫ x, φ x with hk
  set θ : ℝ → ℝ := fun x => φ x - k * χ x with hθdef
  have hθC : ContDiff ℝ ∞ θ := by
    rw [hθdef]
    exact hφC.sub ((contDiff_const (c := k)).mul hχC)
  have hθS : HasCompactSupport θ := by
    rw [hθdef]
    exact hasCompactSupport_of_tsupport_subset_of_isCompact (IsCompact.union hφS hχS)
      tsupport_sub_mul_subset
  have hθT : tsupport θ ⊆ Ioo A B := by
    rw [hθdef]
    exact fun x hx => Set.union_subset hφT hχT (tsupport_sub_mul_subset hx)
  have hintθ : ∫ x, θ x = 0 := by
    rw [hθdef]
    have h1 : Integrable φ volume := hφC.continuous.integrable_of_hasCompactSupport hφS
    have h2 : Integrable χ volume := hχC.continuous.integrable_of_hasCompactSupport hχS
    rw [MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_const_mul, hχI, sub_self]
  obtain ⟨ψ, hψC, hψS, hψT, hψD⟩ := exists_antideriv_of_integral_eq_zero hθC hθS hθT hintθ
  have hψDfun : deriv ψ = θ := funext hψD
  have hθu : ∫ x, ((θ x : ℝ) : ℂ) * u x = 0 := by
    have hh := h ψ hψC hψS hψT
    rw [iteratedDeriv_succ, hψDfun] at hh
    exact hh
  have hθexp : iteratedDeriv m θ = fun x => iteratedDeriv m φ x - k * iteratedDeriv m χ x := by
    rw [hθdef]
    exact iteratedDeriv_sub_const_mul (hφC.differentiable (by simp)) (hχC.differentiable (by simp))
  have hmain : ∫ x, ((θ x : ℝ) : ℂ) * u x
      = ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x
        - (k : ℂ) * ∫ x, ((iteratedDeriv m χ x : ℝ) : ℂ) * u x := by
    have h1 : MeasureTheory.Integrable (fun x => ((iteratedDeriv m φ x : ℝ) : ℂ) * u x) volume :=
      integrable_mul_contDiff_tsupport hu hφC hφS hφT
    have h2 : MeasureTheory.Integrable
        (fun x => (k : ℂ) * (((iteratedDeriv m χ x : ℝ) : ℂ) * u x)) volume :=
      (integrable_mul_contDiff_tsupport hu hχC hχS hχT).const_mul _
    calc ∫ x, ((θ x : ℝ) : ℂ) * u x
        = ∫ x, (((iteratedDeriv m φ x : ℝ) : ℂ) - (k : ℂ) * ((iteratedDeriv m χ x : ℝ) : ℂ)) * u x := by
            simp only [hθexp, Complex.ofReal_sub, Complex.ofReal_mul]
      _ = ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x
            - (k : ℂ) * (((iteratedDeriv m χ x : ℝ) : ℂ) * u x) := by
            exact MeasureTheory.integral_congr_ae (eventually_of_forall fun x => by ring)
      _ = ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x
            - (k : ℂ) * ∫ x, ((iteratedDeriv m χ x : ℝ) : ℂ) * u x := by
            rw [MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_const_mul]
  have hfinal : ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x
      = (k : ℂ) * ∫ x, ((iteratedDeriv m χ x : ℝ) : ℂ) * u x := by
    have h2 : ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x
        - (k : ℂ) * ∫ x, ((iteratedDeriv m χ x : ℝ) : ℂ) * u x = 0 := by
      rw [← hmain]; exact hθu
    exact sub_eq_zero.1 h2
  rw [hk] at hfinal
  exact hfinal

/-! ### Lemma P0: all test integrals vanish ⇒ u = 0 -/

lemma eq_zero_of_integral_test_eq_zero {A B : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, ((φ x : ℝ) : ℂ) * u x = 0) :
    ∀ x ∈ Ioo A B, u x = 0 := by
  classical
  have hopen : IsOpen (Ioo A B) := isOpen_Ioo
  have hli : MeasureTheory.LocallyIntegrableOn u (Ioo A B) volume := hu.locallyIntegrableOn
  have hae : ∀ᵐ x ∂volume, x ∈ Ioo A B → u x = 0 := by
    refine hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hli ?_
    intro g hg hcs hts
    simp only [Complex.real_smul]
    exact h g hg hcs hts
  have hae2 : u =ᵐ[volume.restrict (Ioo A B)] fun _ => (0 : ℂ) := by
    rw [MeasureTheory.ae_restrict_eq]
    exact hae
  exact fun x hx =>
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae2 hopen hu (continuousOn_const) hx

/-! ### Integration by parts identity (OPEN STEP) -/

/-- For a test function φ: `∫ φ⁽ᵐ⁾ · xᵐ = (−1)ᵐ m! ∫ φ` on the whole line. -/
lemma integral_iteratedDeriv_mul_pow_eq {m : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∫ x, iteratedDeriv m φ x * x ^ m = (-1) ^ m * (m ! : ℝ) * ∫ x, φ x := by
  sorry

/-! ### Part 1 -/

theorem exists_const_of_integral_deriv_mul_eq_zero {A B : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, ((deriv φ x : ℝ) : ℂ) * u x = 0) :
    ∃ c : ℂ, ∀ x ∈ Ioo A B, u x = c := by
  classical
  rcases le_or_lt A B with hAB | hAB
  · refine ⟨0, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hx
    exact absurd (h1.trans h2) (not_lt.2 hAB)
  · obtain ⟨χ, hχC, hχS, hχT, hχI⟩ := exists_bump hAB
    have h1 : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
        ∫ x, ((iteratedDeriv 1 φ x : ℝ) : ℂ) * u x = 0 := by
      intro φ hφC hφS hφT
      rw [iteratedDeriv_one]
      exact h φ hφC hφS hφT
    set c : ℂ := ∫ x, ((χ x : ℝ) : ℂ) * u x with hcdef
    have hkey : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo A B →
        ∫ x, ((g x : ℝ) : ℂ) * u x = ((∫ x, g x : ℝ) : ℂ) * c := by
      intro g hgC hgS hgT
      have hk := integral_iteratedDeriv_eq (m := 0) hu h1 g hgC hgS hgT χ hχC hχS hχT hχI
      simp only [iteratedDeriv_zero] at hk
      rw [← hcdef] at hk
      exact hk
    have hfin : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo A B →
        ∫ x, ((g x : ℝ) : ℂ) * (u x - c) = 0 := by
      intro g hgC hgS hgT
      have hgi : MeasureTheory.Integrable (fun x => ((g x : ℝ) : ℂ) * c) volume := by
        refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · exact (Complex.continuous_ofReal.comp hgC.continuous).mul continuous_const
        · refine hasCompactSupport_of_tsupport_subset_of_isCompact hgS ?_
          calc tsupport (fun x => ((g x : ℝ) : ℂ) * c)
              = closure (support fun x => ((g x : ℝ) : ℂ) * c) := rfl
            _ ⊆ closure (tsupport g) := by
                refine closure_mono fun z hz => ?_
                rw [Function.mem_support] at hz
                by_contra hcz
                exact hz (by rw [eq_zero_of_notMem_tsupport hcz]; simp)
            _ = tsupport g := (isClosed_closure (support g)).closure_eq
      have h2 : ∫ x, ((g x : ℝ) : ℂ) * c = c * ((∫ x, g x : ℝ) : ℂ) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_ofReal]
      calc ∫ x, ((g x : ℝ) : ℂ) * (u x - c)
          = ∫ x, (((g x : ℝ) : ℂ) * u x - ((g x : ℝ) : ℂ) * c) := by
            exact MeasureTheory.integral_congr_ae (eventually_of_forall fun x => by ring)
        _ = ∫ x, ((g x : ℝ) : ℂ) * u x - ∫ x, ((g x : ℝ) : ℂ) * c := by
            exact MeasureTheory.integral_sub
              (integrable_mul_contDiff_tsupport hu hgC hgS hgT) hgi
        _ = ((∫ x, g x : ℝ) : ℂ) * c - c * ((∫ x, g x : ℝ) : ℂ) := by
            rw [hkey g hgC hgS hgT, h2]
        _ = 0 := by ring
    have hz := eq_zero_of_integral_test_eq_zero (hu.sub c) hfin
    exact ⟨c, fun x hx => sub_eq_zero.1 (hz x hx)⟩

/-! ### Part 2 -/

lemma exists_poly_aux (m : ℕ) {A B : ℝ} : ∀ {u : ℝ → ℂ}, ContinuousOn u (Ioo A B) →
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x = 0) →
    ∃ a : Fin m → ℂ, ∀ x ∈ Ioo A B, u x = ∑ i, a i * (x : ℂ) ^ (i : ℕ) := by
  classical
  induction m with
  | zero =>
    intro u hu h0
    refine ⟨fun _ => 0, fun x hx => ?_⟩
    have h' : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
        ∫ x, ((φ x : ℝ) : ℂ) * u x = 0 := by
      intro φ hφC hφS hφT
      rw [iteratedDeriv_zero]
      exact h0 φ hφC hφS hφT
    rw [Fin.sum_univ_zero]
    exact eq_zero_of_integral_test_eq_zero hu h' x hx
  | succ m ih =>
    intro u hu h
    rcases le_or_lt A B with hAB | hAB
    · refine ⟨fun _ => 0, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := hx
      exact absurd (h1.trans h2) (not_lt.2 hAB)
    · obtain ⟨χ, hχC, hχS, hχT, hχI⟩ := exists_bump hAB
      set c : ℂ := ∫ x, ((iteratedDeriv m χ x : ℝ) : ℂ) * u x with hcdef
      set pcoeff : ℂ := (((-1 : ℝ) ^ m * (m ! : ℝ) : ℂ))⁻¹ * c with hpcdef
      set p : ℝ → ℂ := fun x => pcoeff * (x : ℂ) ^ m with hppdef
      have hA0 : ((-1 : ℝ) ^ m * (m ! : ℝ) : ℂ) ≠ 0 := by
        refine Complex.ofReal_ne_zero.2 (mul_ne_zero ?_ ?_)
        · exact pow_ne_zero m (by norm_num)
        · exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      have hxC : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_id ℝ)
      have hpC : ContDiff ℝ ∞ p := by
        rw [hppdef]
        exact (contDiff_const (c := pcoeff)).mul (hxC.pow m)
      have hclaim : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
          ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * (u x - p x) = 0 := by
        intro φ hφC hφS hφT
        have hφmC : ContDiff ℝ ∞ (iteratedDeriv m φ) := hφC.iterate_deriv m
        have hφmS : HasCompactSupport (iteratedDeriv m φ) :=
          hasCompactSupport_of_tsupport_subset_of_isCompact hφS tsupport_iteratedDeriv_subset
        have hφmT : tsupport (iteratedDeriv m φ) ⊆ Ioo A B :=
          tsupport_iteratedDeriv_subset.trans hφT
        have hI1 : ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x = ((∫ x, φ x : ℝ) : ℂ) * c := by
          have hk := integral_iteratedDeriv_eq hu h φ hφC hφS hφT χ hχC hχS hχT hχI
          rw [← hcdef] at hk
          exact hk
        have hIbp := integral_iteratedDeriv_mul_pow_eq hφC hφS
        have hreal : ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * (x : ℂ) ^ m
            = (((-1 : ℝ) ^ m * (m ! : ℝ) : ℂ)) * ((∫ x, φ x : ℝ) : ℂ) := by
          have heq : (fun x => ((iteratedDeriv m φ x : ℝ) : ℂ) * (x : ℂ) ^ m)
              = fun x => ((iteratedDeriv m φ x * x ^ m : ℝ) : ℂ) := by
            funext x
            rw [Complex.ofReal_mul, Complex.ofReal_pow]
          rw [heq, MeasureTheory.integral_ofReal, hIbp, Complex.ofReal_mul]
        have hI2 : ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * p x = ((∫ x, φ x : ℝ) : ℂ) * c := by
          simp only [hppdef]
          rw [MeasureTheory.integral_congr_ae (eventually_of_forall fun x => by ring)]
          rw [MeasureTheory.integral_const_mul, hreal, hpcdef]
          field_simp
        have hsplit : ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * (u x - p x)
            = ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x
              - ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * p x := by
          refine MeasureTheory.integral_sub
            (integrable_mul_contDiff_tsupport hu hφC hφS hφT) ?_
          refine Continuous.integrable_of_hasCompactSupport ?_ ?_
          · exact (Complex.continuous_ofReal.comp hφmC.continuous).mul hpC.continuous
          · refine hasCompactSupport_of_tsupport_subset_of_isCompact hφmS ?_
            calc tsupport (fun x => ((iteratedDeriv m φ x : ℝ) : ℂ) * p x)
                = closure (support fun x => ((iteratedDeriv m φ x : ℝ) : ℂ) * p x) := rfl
              _ ⊆ closure (tsupport (iteratedDeriv m φ)) := by
                  refine closure_mono fun z hz => ?_
                  rw [Function.mem_support] at hz
                  by_contra hcz
                  exact hz (by
                    rw [iteratedDeriv_eq_zero_of_notMem_tsupport (iteratedDeriv m φ) 0 z hcz]??)
              _ = tsupport (iteratedDeriv m φ) :=
                (isClosed_closure (support (iteratedDeriv m φ))).closure_eq
        rw [hsplit, hI1, hI2]
        ring
      have hv : ContinuousOn (fun x => u x - p x) (Ioo A B) := hu.sub hpC.continuous.continuousOn
      obtain ⟨a, ha⟩ := ih hv hclaim
      refine ⟨Fin.snoc a pcoeff, fun x hx => ?_⟩
      have h1 := ha x hx
      have hsum : ∑ i : Fin (m + 1), (Fin.snoc a pcoeff) i * (x : ℂ) ^ (i : ℕ)
          = ∑ i : Fin m, a i * (x : ℂ) ^ (i : ℕ) + pcoeff * (x : ℂ) ^ m := by
        rw [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
          Fin.val_last]
      rw [hsum, show u x = p x + (u x - p x) from by ring, h1]
      simp only [hppdef]
      ring

theorem exists_poly_of_integral_iteratedDeriv_mul_eq_zero {A B : ℝ} (m : ℕ) {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x = 0) :
    ∃ a : Fin m → ℂ, ∀ x ∈ Ioo A B, u x = ∑ i, a i * (x : ℂ) ^ (i : ℕ) := by
  classical
  exact exists_poly_aux m hu h

end B4a

#print axioms B4a.exists_const_of_integral_deriv_mul_eq_zero
#print axioms B4a.exists_poly_of_integral_iteratedDeriv_mul_eq_zero
