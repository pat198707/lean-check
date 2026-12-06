import Mathlib

/-! # B4 step 3: a polynomial edge value forces the bottom of a primitive chain to vanish (camp 3, pure Mathlib)

Setting: `G 0, G 1, …` is a chain of holomorphic functions on the open rectangle `U = (a, b) × (0, c)` with
`(G (k+1))' = G k`. If the top member `G (N+1)` extends continuously to the real edge and its edge value is a
polynomial `P` of degree at most `N`, then `G (N+1) = P` on `U` (zero extension across the edge, which is
holomorphic by Painlevé's theorem for a line, plus the identity theorem), hence `G 0 = P^(N+1) = 0` on `U`.

The first part of this file is the reflection core: a function continuous on an open set and complex
differentiable off the real axis is complex differentiable (Morera plus Cauchy-Goursat on rectangles cut at
`Im = 0`), and its corollary for zero extensions. -/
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

#print axioms B4.zero_of_edge_poly
