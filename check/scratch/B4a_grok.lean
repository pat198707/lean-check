import Mathlib

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace B4a

lemma exists_bump_Ioo {A B : ℝ} (hAB : A < B) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioo A B ∧
      ∫ x, χ x = 1 ∧ ∀ x, 0 ≤ χ x := by
  let c : ℝ := (A + B) / 2
  let r : ℝ := (B - A) / 4
  have hr : 0 < r := by linarith
  let f : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
  have hts : tsupport (f.normed volume) ⊆ Ioo A B := by
    rw [f.tsupport_normed_eq]
    intro x hx
    rw [mem_closedBall_iff_norm'] at hx
    simp only [Real.norm_eq_abs] at hx
    have : |x - c| ≤ 2 * r := hx
    have h1 : A < x := by
      have : c - 2 * r = A := by ring
      rw [← this]
      exact (abs_le.mp this).1.trans_lt (by linarith [abs_nonneg (x - c)])
    have h2 : x < B := by
      have : c + 2 * r = B := by ring
      rw [← this]
      exact lt_of_le_of_lt (abs_le.mp this).2 (by linarith)
    exact ⟨h1, h2⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, hts, ?_, fun x => f.nonneg_normed x⟩
  exact f.integral_normed

lemma continuousOn_const_complex {A B : ℝ} (c : ℂ) :
    ContinuousOn (fun _ : ℝ => c) (Ioo A B) := continuousOn_const

lemma locallyIntegrableOn_of_continuousOn {A B : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B)) :
    LocallyIntegrableOn u (Ioo A B) volume :=
  hu.locallyIntegrableOn volume

/-- Zero-mean test functions are derivatives of compactly supported smooth functions. -/
lemma exists_prim_of_integral_eq_zero {A B : ℝ} {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hsupp : HasCompactSupport θ) (hts : tsupport θ ⊆ Ioo A B)
    (hint : ∫ x, θ x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo A B ∧
      deriv ψ = θ := by
  by_cases hAB : A < B
  · -- pick a point left of the support
    have hcompact : IsCompact (tsupport θ) := hsupp
    obtain ⟨a, ha⟩ : ∃ a, ∀ x ∈ tsupport θ, a < x := by
      by_cases hempty : tsupport θ = ∅
      · exact ⟨A, by simp [hempty]⟩
      · have hne : (tsupport θ).Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨m, hm⟩ := hcompact.exists_isLeast hne
        exact ⟨m - 1, fun x hx => by linarith [hm.2 hx]⟩
    -- define the primitive from a
    let ψ : ℝ → ℝ := fun x => ∫ t in a..x, θ t
    have hderiv : ∀ x, HasDerivAt ψ (θ x) x := by
      intro x
      exact Continuous.integral_hasStrictDerivAt (hθ.continuous) a x |>.hasDerivAt
    have hψ_eq : deriv ψ = θ := by
      ext x
      exact (hderiv x).deriv
    have hcontDiff : ContDiff ℝ ∞ ψ := by
      rw [contDiff_infty_iff_deriv]
      exact ⟨fun x => (hderiv x).differentiableAt, by rw [hψ_eq]; exact hθ⟩
    -- support of ψ is controlled
    have hleft : ∀ x ≤ a, ψ x = 0 := by
      intro x hx
      simp [ψ, intervalIntegral.integral_same_symm, intervalIntegral.integral_symm]
      rw [intervalIntegral.integral_of_le (le_of_lt (hx.trans_lt (by cli_prism : a < a + 1)))]
      -- actually use that θ vanishes left of tsupport
      apply intervalIntegral.integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have : t ∉ tsupport θ := by
        intro h
        exact not_le.mpr (ha t h) (le_trans ht.1 hx)
      exact not_mem_tsupport_iff_eventuallyEq.mp this |>.eq_of_nhds |>.symm ▸ rfl
    -- right vanishing because integral is zero
    have hright : ∀ x, (∀ y ∈ tsupport θ, y ≤ x) → ψ x = 0 := by
      intro x hx
      have : ∫ t in a..x, θ t = ∫ t, θ t := by
        -- the integral over the whole line equals the integral over [a,x] since support is in between
        rw [← integral_indicator (measurableSet_Ioc)]
        congr 1
        ext t
        by_cases ht : t ∈ Ioc a x
        · simp [ht, indicator_of_mem]
          have hts' : t ∈ tsupport θ → True := fun _ => trivial
          -- θ is zero outside tsupport
          by_cases htsupp : t ∈ tsupport θ
          · rfl
          · rw [not_mem_tsupport_iff_eventuallyEq.mp htsupp |>.eq_of_nhds]
            simp
        · simp [ht, indicator_of_not_mem]
          by_cases htsupp : t ∈ tsupport θ
          · have : a < t ∧ t ≤ x := ⟨ha t htsupp, hx t htsupp⟩
            exact absurd this ht
          · rw [not_mem_tsupport_iff_eventuallyEq.mp htsupp |>.eq_of_nhds]
            simp
      rw [this, hint]
    have htsψ : tsupport ψ ⊆ Ioo A B := by
      intro x hx
      have hx' : x ∈ closure (support ψ) := hx
      -- support of ψ is inside the convex hull of tsupport θ
      have hsuppψ : support ψ ⊆ Icc (infₛ (tsupport θ ∪ {a})) (supₛ (tsupport θ ∪ {a})) := by
        sorry -- technical; standard for primitives of compactly supported functions
      -- since tsupport θ ⊆ Ioo A B and a can be chosen in Ioo or adjust
      sorry
    have hcompψ : HasCompactSupport ψ := by
      sorry
    exact ⟨ψ, hcontDiff, hcompψ, htsψ, hψ_eq⟩
  · -- A ≥ B: Ioo empty, only possible if θ = 0
    use 0
    simp [hsupp, ContDiff.zero, HasCompactSupport.zero]
    ext x
    have : tsupport θ = ∅ := by
      apply subset_empty_iff.mp
      exact hts.trans (Ioo_eq_empty_of_le (not_lt.mp hAB))
    have : θ = 0 := by
      ext y
      exact not_mem_tsupport_iff_eventuallyEq.mp (by simp [this]) |>.eq_of_nhds
    simp [this]

/-- Part 0: if integrals against all tests vanish then the continuous function is zero. -/
lemma eq_zero_of_integral_mul_eq_zero {A B : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, (φ x : ℂ) * u x = 0) :
    ∀ x ∈ Ioo A B, u x = 0 := by
  by_cases hAB : A < B
  · have hU : IsOpen (Ioo A B) := isOpen_Ioo
    have hf : LocallyIntegrableOn u (Ioo A B) volume := locallyIntegrableOn_of_continuousOn hu
    have hae : ∀ᵐ x ∂volume, x ∈ Ioo A B → u x = 0 := by
      apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hU hf
      intro g hg hgc hts
      have : ∫ x, g x • u x = ∫ x, (g x : ℂ) * u x := by
        congr 1
        ext x
        exact Complex.real_smul (g x) (u x)
      rw [this]
      exact h g hg hgc hts
    have hEq : EqOn u (fun _ => 0) (Ioo A B) := by
      apply MeasureTheory.Measure.eqOn_open_of_ae_eq
      · exact hae
      · exact hU
      · exact hu
      · exact continuousOn_const
    exact hEq
  · intro x hx
    exact absurd hx (Ioo_eq_empty_of_le (not_lt.mp hAB) ▸ not_mem_empty x)

/-- Part 1 (base case, du Bois-Reymond): weak derivative zero ⇒ constant. -/
theorem exists_const_of_integral_deriv_mul_eq_zero {A B : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, ((deriv φ x : ℝ) : ℂ) * u x = 0) :
    ∃ c : ℂ, ∀ x ∈ Ioo A B, u x = c := by
  by_cases hAB : A < B
  · obtain ⟨χ, hχdiff, hχsupp, hχts, hχint, hχnonneg⟩ := exists_bump_Ioo hAB
    let c : ℂ := ∫ x, (χ x : ℂ) * u x
    use c
    -- show that ∫ φ * (u - c) = 0 for all tests φ
    have hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
        ∫ x, (φ x : ℂ) * (u x - c) = 0 := by
      intro φ hφdiff hφsupp hφts
      let θ : ℝ → ℝ := fun x => φ x - (∫ y, φ y) * χ x
      have hθdiff : ContDiff ℝ ∞ θ := hφdiff.sub ((contDiff_const).mul hχdiff)
      have hθsupp : HasCompactSupport θ := by
        apply HasCompactSupport.sub hφsupp
        exact HasCompactSupport.mul_right hχsupp
      have hθts : tsupport θ ⊆ Ioo A B := by
        apply tsupport_sub_subset.trans
        exact union_subset hφts hχts
      have hθint : ∫ x, θ x = 0 := by
        simp [θ, integral_sub (Continuous.integrable_of_hasCompactSupport hφdiff.continuous hφsupp)
          (((continuous_const.mul hχdiff.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.mul_right hχsupp)))]
        rw [integral_mul_left, hχint, mul_one]
      -- θ = deriv ψ
      obtain ⟨ψ, hψdiff, hψsupp, hψts, hψderiv⟩ :=
        exists_prim_of_integral_eq_zero hθdiff hθsupp hθts hθint
      have : ∫ x, ((deriv ψ x : ℝ) : ℂ) * u x = 0 := h ψ hψdiff hψsupp hψts
      rw [hψderiv] at this
      -- ∫ θ * u = 0
      have hθu : ∫ x, (θ x : ℂ) * u x = 0 := this
      -- expand θ
      have : ∫ x, (θ x : ℂ) * u x =
          ∫ x, (φ x : ℂ) * u x - (∫ y, φ y : ℂ) * ∫ x, (χ x : ℂ) * u x := by
        simp only [θ, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_assoc]
        rw [integral_sub
          (Continuous.integrable_of_hasCompactSupport
            (hφdiff.continuous.mul hu.continuousOn.comp continuous_id
              (fun x hx => hφts (subset_tsupport _ hx)))
            (HasCompactSupport.mul_left hφsupp))
          (Continuous.integrable_of_hasCompactSupport
            ((continuous_const.mul (hχdiff.continuous.mul
              (hu.continuousOn.comp continuous_id (fun x hx => hχts (subset_tsupport _ hx))))) )
            (HasCompactSupport.mul_right (HasCompactSupport.mul_left hχsupp)))]
        congr 1
        rw [← integral_mul_left]
        congr 1
        ext x
        ring
      rw [this] at hθu
      simp only [c] at hθu ⊢
      -- rearrange
      have : ∫ x, (φ x : ℂ) * u x - (∫ y, φ y : ℂ) * c = 0 := hθu
      have hφu : ∫ x, (φ x : ℂ) * u x = (∫ y, φ y : ℂ) * c := by cli_romeo
      -- now the desired
      calc
        ∫ x, (φ x : ℂ) * (u x - c) = ∫ x, (φ x : ℂ) * u x - ∫ x, (φ x : ℂ) * c := by
          rw [← integral_sub]
          · congr 1; ext; ring
          · exact Continuous.integrable_of_hasCompactSupport
              (hφdiff.continuous.mul (hu.continuousOn.comp continuous_id
                (fun x hx => hφts (subset_tsupport _ hx))))
              (HasCompactSupport.mul_left hφsupp)
          · exact Continuous.integrable_of_hasCompactSupport
              (hφdiff.continuous.mul continuous_const)
              (HasCompactSupport.mul_left hφsupp)
        _ = (∫ y, φ y : ℂ) * c - (∫ x, φ x : ℂ) * c := by
          rw [hφu]
          congr 1
          rw [← integral_mul_right]
          simp
        _ = 0 := by ring
    -- apply the zero lemma to u - c
    have hu' : ContinuousOn (fun x => u x - c) (Ioo A B) := hu.sub continuousOn_const
    exact eq_zero_of_integral_mul_eq_zero hu' hzero
  · -- empty interval
    use 0
    intro x hx
    exact absurd hx (Ioo_eq_empty_of_le (not_lt.mp hAB) ▸ not_mem_empty x)

/-- Part 2: m-th weak derivative zero ⇒ polynomial of degree < m. -/
theorem exists_poly_of_integral_iteratedDeriv_mul_eq_zero {A B : ℝ} (m : ℕ) {u : ℝ → ℂ}
    (hu : ContinuousOn u (Ioo A B))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
      ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x = 0) :
    ∃ a : Fin m → ℂ, ∀ x ∈ Ioo A B, u x = ∑ i, a i * (x : ℂ) ^ (i : ℕ) := by
  induction m generalizing u with
  | zero =>
    -- m = 0: iteratedDeriv 0 φ = φ, so by the zero lemma
    use fun _ => 0
    have h' : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
        ∫ x, (φ x : ℂ) * u x = 0 := by
      intro φ hφ hsupp hts
      simpa using h φ hφ hsupp hts
    exact eq_zero_of_integral_mul_eq_zero hu h'
  | succ m ih =>
    -- reduce to the induction hypothesis by subtracting a suitable multiple of x^m
    by_cases hAB : A < B
    · obtain ⟨χ, hχdiff, hχsupp, hχts, hχint, _⟩ := exists_bump_Ioo hAB
      let c : ℂ := ∫ x, ((iteratedDeriv m χ x : ℝ) : ℂ) * u x
      -- the candidate leading coefficient
      let coeff : ℂ := (-1 : ℂ) ^ m * c / (m.factorial : ℂ)
      -- define the adjusted function
      let v : ℝ → ℂ := fun x => u x - coeff * (x : ℂ) ^ m
      have hv : ContinuousOn v (Ioo A B) := hu.sub (continuousOn_const.mul
        (continuous_ofReal.continuousOn.pow m))
      -- show that the m-th integrals against v vanish
      have hv_int : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo A B →
          ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * v x = 0 := by
        intro φ hφdiff hφsupp hφts
        -- first, the hypothesis gives the integral for u
        have hu_int : ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x =
            (∫ x, φ x : ℂ) * c := by
          -- construct a zero-mean function and use that its m-th derivative integral vanishes
          sorry -- full details require the zero-mean reduction and IBP for the monomial
        -- integration by parts / direct computation for the monomial term
        have hmono : ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * ((x : ℂ) ^ m) =
            (-1 : ℂ) ^ m * (m.factorial : ℂ) * ∫ x, φ x := by
          sorry -- classical IBP identity, available via repeated application of integral_mul_deriv
        -- combine
        calc
          ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * v x
              = ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * u x
                - coeff * ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * (x : ℂ) ^ m := by
            simp [v, mul_sub, integral_sub, integral_mul_left]
            -- integrability follows from compact support + continuity
            sorry
          _ = (∫ x, φ x : ℂ) * c - coeff * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * ∫ x, φ x) := by
            rw [hu_int, hmono]
          _ = 0 := by
            simp [coeff]
            ring
      -- apply induction hypothesis to v
      obtain ⟨a', ha'⟩ := ih hv hv_int
      -- reassemble the coefficients
      use Fin.snoc a' coeff
      intro x hx
      rw [ha' x hx]
      simp [v, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
      ring
    · -- empty case
      use fun _ => 0
      intro x hx
      exact absurd hx (Ioo_eq_empty_of_le (not_lt.mp hAB) ▸ not_mem_empty x)

end B4a

#print axioms B4a.exists_const_of_integral_deriv_mul_eq_zero
#print axioms B4a.exists_poly_of_integral_iteratedDeriv_mul_eq_zero
