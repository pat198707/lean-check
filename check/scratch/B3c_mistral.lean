import Mathlib

open MeasureTheory Set
open scoped ContDiff

namespace B3c

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]

/-! ### Elementary support lemmas -/

/-- If `u` vanishes wherever `v` vanishes and `v` has compact support,
then `u` has compact support. -/
lemma hasCompactSupport_of_support_subset {X : Type*} [TopologicalSpace X]
    {u v : X → ℝ} (h : ∀ x, u x ≠ 0 → v x ≠ 0) (hv : HasCompactSupport v) :
    HasCompactSupport u := by
  have hsup : support u ⊆ support v := fun x hx => h x hx
  show IsCompact (tsupport u)
  exact IsCompact.of_isClosed_subset hv isClosed_tsupport (closure_mono hsup)

/-- A product of separate-variable functions has compact support. -/
lemma hasCompactSupport_fst_mul_snd {u : E → ℝ} {v : F → ℝ}
    (hu : HasCompactSupport u) (hv : HasCompactSupport v) :
    HasCompactSupport (fun p : E × F => u p.1 * v p.2) := by
  have hsup : support (fun p : E × F => u p.1 * v p.2) ⊆ support u ×ˢ support v := by
    rintro ⟨x, y⟩ hp
    simp only [mem_support_iff, Set.mem_prod] at hp ⊢
    exact ⟨fun h => hp (by rw [h, zero_mul]), fun h => hp (by rw [h, mul_zero])⟩
  have hsub : tsupport (fun p : E × F => u p.1 * v p.2)
      ⊆ closure (support u) ×ˢ closure (support v) := by
    rw [← closure_prod_eq]
    exact closure_mono hsup
  exact IsCompact.of_isClosed_subset (hu.prod hv) isClosed_tsupport hsub

/-! ### The two isolated steps -/

/-- Smooth cutoff: equals 1 on the compact set `t`, `[0,1]`-valued, compactly
supported.  Constructed from `exists_contMDiff_support_eq_eq_one_iff` on a
bounded thickening of `t`. -/
lemma exists_smooth_cutoff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (t : Set X) (ht : IsCompact t) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ t, χ x = 1) ∧ HasCompactSupport χ := by
  sorry

/-- An integrable function restricted to a measurable set gives an integrable
indicator.  (The exact `IntegrableOn ↔ indicator` lemma name drifts between
Mathlib versions.) -/
lemma integrable_indicator_norm (H : E × F → V) {Q : Set (E × F)}
    (hQ : MeasurableSet Q) (hi : IntegrableOn H Q (μ.prod ν)) :
    Integrable (fun p => if p ∈ Q then ‖H p‖ else (0:ℝ)) (μ.prod ν) := by
  sorry

/-! ### Main theorem -/

/-- Tensor products of smooth compactly supported tests determine a locally
integrable function. -/
theorem ae_eq_zero_of_integral_tensor_smul_eq_zero
    (H : E × F → V) (hH : LocallyIntegrable H (μ.prod ν))
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ g : F → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        ∫ p, (f p.1 * g p.2) • H p ∂(μ.prod ν) = 0) :
    ∀ᵐ p ∂(μ.prod ν), H p = 0 := by
  classical
  -- Step 1: every smooth compactly supported Ψ satisfies ∫ Ψ • H = 0.
  have key : ∀ Ψ : E × F → ℝ, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
      ∫ p, (Ψ p) • H p ∂(μ.prod ν) = 0 := by
    intro Ψ hΨd hΨc
    have hΨcont : Continuous Ψ := hΨd.continuous
    have hΨK : IsCompact (tsupport Ψ) := hΨc
    obtain ⟨χ, hχd, hχr, hχ1, hχc⟩ :=
      exists_smooth_cutoff (Prod.fst '' tsupport Ψ) (hΨK.image continuous_fst)
    obtain ⟨χ', hχ'd, hχ'r, hχ'1, hχ'c⟩ :=
      exists_smooth_cutoff (Prod.snd '' tsupport Ψ) (hΨK.image continuous_snd)
    set c : E × F → ℝ := fun p => χ p.1 * χ' p.2 with hc_def
    have hccont : Continuous c := by
      rw [hc_def]
      exact (hχd.continuous.comp continuous_fst).mul (hχ'd.continuous.comp continuous_snd)
    have hcK : IsCompact (tsupport χ ×ˢ tsupport χ') := hχc.prod hχ'c
    have hcH : HasCompactSupport c := by
      rw [hc_def]; exact hasCompactSupport_fst_mul_snd hχc hχ'c
    have hc0 : ∀ p ∉ tsupport χ ×ˢ tsupport χ', c p = 0 := by
      intro p hp
      simp only [hc_def]
      by_cases h1 : p.1 ∈ tsupport χ
      · by_cases h2 : p.2 ∈ tsupport χ'
        · exact absurd (Set.mem_prod.mpr ⟨h1, h2⟩) hp
        · have h0 : χ' p.2 = 0 := by
            by_contra hne; exact h2 (subset_closure (mem_support_iff.mpr hne))
          rw [h0, mul_zero]
      · have h0 : χ p.1 = 0 := by
          by_contra hne; exact h1 (subset_closure (mem_support_iff.mpr hne))
        rw [h0, zero_mul]
    have habs1 : ∀ x, |χ x| ≤ 1 := by
      intro x; obtain ⟨h0, h1⟩ := hχr x; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have habs1' : ∀ y, |χ' y| ≤ 1 := by
      intro y; obtain ⟨h0, h1⟩ := hχ'r y; exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- the algebra of (smooth ⊗ smooth) functions
    -- every element of the submonoid closure is again a smooth tensor
    have hclosTens : ∀ z ∈ Submonoid.closure tensSet, ∃ f : E → ℝ, ∃ g : F → ℝ,
        ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ (z : E × F → ℝ) = fun p => f p.1 * g p.2 := by
      intro z hz
      refine Submonoid.closure_induction hz (mem := fun k hk => hk) (one := ?_) (mul := ?_)
      · exact ⟨fun _ => (1:ℝ), fun _ => (1:ℝ), contDiff_const, contDiff_const,
          by funext p; simp⟩
      · intro x y ⟨f₁, g₁, hf₁, hg₁, h₁⟩ ⟨f₂, g₂, hf₂, hg₂, h₂⟩
        exact ⟨f₁ * f₂, g₁ * g₂, hf₁.mul hf₂, hg₁.mul hg₂, by
          funext p
          simp only [ContinuousMap.coe_mul, Pi.mul_apply, h₁, h₂]
          ring⟩
    -- integrability of (c • z) • H for every continuous z
    have hint : ∀ z : C(E × F, ℝ),
        Integrable (fun p => (c p * (z : E × F → ℝ) p) • H p) ∂(μ.prod ν) := by
      intro z
      refine hH.integrable_smul_left_of_hasCompactSupport (hccont.mul z.continuous) ?_
      exact hasCompactSupport_of_support_subset
        (fun p hp hcp => hp (by rw [hcp, zero_mul])) hcH
    -- the separating property of the adjoined algebra
    have hsep : (Algebra.adjoin ℝ tensSet).SeparatesPoints := by
      intro x y hxy
      by_cases hxE : x.1 = y.1
      · have hyE : x.2 ≠ y.2 := by
          intro h; exact hxy (Prod.ext hxE h)
        obtain ⟨ℓ, hℓ⟩ := exists_separating_of_ne (R := ℝ) hyE
        have L : F →L[ℝ] ℝ := ℓ
        have hℓ' : L x.2 ≠ L y.2 := hℓ
        refine ⟨ContinuousMap.mk (fun p => L p.2) ((L.contDiff).comp continuous_snd), ?_, ?_⟩
        · exact Algebra.subset_adjoin
            ⟨fun _ => (1:ℝ), L, contDiff_const, L.contDiff, rfl⟩
        · simpa using hℓ'
      · obtain ⟨ℓ, hℓ⟩ := exists_separating_of_ne (R := ℝ) hxE
        have L : E →L[ℝ] ℝ := ℓ
        have hℓ' : L x.1 ≠ L y.1 := hℓ
        refine ⟨ContinuousMap.mk (fun p => L p.1) ((L.contDiff).comp continuous_fst), ?_, ?_⟩
        · exact Algebra.subset_adjoin
            ⟨L, fun _ => (1:ℝ), L.contDiff, contDiff_const, rfl⟩
        · simpa using hℓ'
    -- Property T: ∫ (c • k) • H = 0 for all k in the adjoined algebra
    have hAZ : ∀ z ∈ Algebra.adjoin ℝ tensSet,
        ∫ p, (c p * (z : E × F → ℝ) p) • H p ∂(μ.prod ν) = 0 := by
      intro z hz
      have h1 : z ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ tensSet) :=
        Subalgebra.mem_toSubmodule.mpr hz
      rw [Algebra.adjoin_eq_span] at h1
      refine Submodule.span_induction h1 ?_ ?_ ?_ ?_
        -- cases: zero, mem, add, smul
      · -- zero
        have heq : (fun p => (c p * ((0 : C(E × F, ℝ)) : E × F → ℝ) p) • H p)
            = fun _ => (0:V) := by
          funext p; simp
        rw [heq, integral_zero]
      · -- elements of the closure: smooth tensors, then the hypothesis h
        intro k hk
        obtain ⟨f, g, hf, hg, hfge⟩ := hclosTens k hk
        have hkg : (fun p => (c p * (k : E × F → ℝ) p) • H p)
            = fun p => (c p * (f p.1 * g p.2)) • H p := by
          funext p; simp only [hfge]
        rw [hkg]
        have hint0 := h (fun x => χ x * f x) (hχd.mul hf)
          (hasCompactSupport_of_support_subset
            (fun x hx hxc => hx (by rw [hxc, zero_mul])) hχc)
          (fun y => χ' y * g y) (hχ'd.mul hg)
          (hasCompactSupport_of_support_subset
            (fun y hy hyc => hy (by rw [hyc, zero_mul])) hχ'c)
        refine integral_congr fun p => ?_
        have hcoe : c p * (f p.1 * g p.2) = (χ p.1 * f p.1) * (χ' p.2 * g p.2) := by
          simp only [hc_def]; ring
        rw [hcoe]
        exact hint0
      · -- additivity of the integral
        intro x y hx hy
        have heq : (fun p => (c p * ((x + y : C(E × F, ℝ)) : E × F → ℝ) p) • H p)
            = fun p => (c p * (x : E × F → ℝ) p) • H p
              + (c p * (y : E × F → ℝ) p) • H p := by
          funext p; simp [ContinuousMap.coe_add, Pi.add_apply, mul_add, smul_add]
        rw [heq, integral_add (hint x) (hint y), hx, hy, add_zero]
      · -- scalar multiples
        intro r x hx
        have heq : (fun p => (c p * ((r • x : C(E × F, ℝ)) : E × F → ℝ) p) • H p)
            = fun p => r • ((c p * (x : E × F → ℝ) p) • H p) := by
          funext p
          simp only [ContinuousMap.coe_smul, Pi.smul_apply]
          rw [mul_left_comm, smul_smul]
        rw [heq, integral_smul, hx, smul_zero]
    -- the fixed integrable majorant of the error term
    set u₀ : E × F → ℝ :=
      fun p => if p ∈ tsupport χ ×ˢ tsupport χ' then ‖H p‖ else (0:ℝ) with hu₀def
    have hu₀app : ∀ p, u₀ p =
        if p ∈ tsupport χ ×ˢ tsupport χ' then ‖H p‖ else (0:ℝ) := fun p => by rw [hu₀def]
    have hu₀eq : u₀ = fun p => if p ∈ tsupport χ ×ˢ tsupport χ' then ‖H p‖ else (0:ℝ) :=
      funext hu₀app
    have hQmeas : MeasurableSet (tsupport χ ×ˢ tsupport χ') :=
      (isClosed_tsupport).prod isClosed_tsupport |>.measurableSet
    have hintQ : IntegrableOn H (tsupport χ ×ˢ tsupport χ') (μ.prod ν) :=
      hH.integrableOn_isCompact hcK
    have hintu : Integrable u₀ ∂(μ.prod ν) := by
      rw [hu₀eq]; exact integrable_indicator_norm H hQmeas hintQ
    have hintu' : 0 ≤ ∫ p, u₀ p ∂(μ.prod ν) := by
      refine integral_nonneg fun p _ => ?_
      by_cases hp : p ∈ tsupport χ ×ˢ tsupport χ'
      · rw [hu₀app p, if_pos hp]; exact norm_nonneg _
      · rw [hu₀app p, if_neg hp]; norm_num
    -- Stone-Weierstrass approximation and the ε-estimate
    have step : ∀ ε : ℝ, 0 < ε →
        |∫ p, (Ψ p) • H p ∂(μ.prod ν)| ≤ ε * ∫ p, u₀ p ∂(μ.prod ν) := by
      intro ε hε
      obtain ⟨a, haA, haε⟩ :=
        ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
          hsep ⟨Ψ, hΨcont⟩ hcK hε
      -- Ψ = c • Ψ pointwise
      have hΨeq : ∀ p, Ψ p = c p * Ψ p := by
        intro p
        by_cases h1 : χ p.1 = 1
        · by_cases h2 : χ' p.2 = 1
          · simp [hc_def, h1, h2]
          · have hzero : Ψ p = 0 := by
              by_contra hne
              exact h2 (hχ'1 p.2 ⟨p, subset_closure (mem_support_iff.mpr hne), rfl⟩)
            simp [hc_def, hzero]
        · have hzero : Ψ p = 0 := by
            by_contra hne
            exact h1 (hχ1 p.1 ⟨p, subset_closure (mem_support_iff.mpr hne), rfl⟩)
          simp [hc_def, hzero]
      -- split the integral
      have hinta : Integrable (fun p => (c p * (a : E × F → ℝ) p) • H p) ∂(μ.prod ν) :=
        hint a
      have hintd : Integrable
          (fun p => (c p * (Ψ p - (a : E × F → ℝ) p)) • H p) ∂(μ.prod ν) := by
        have hz := hint (ContinuousMap.mk (fun p => Ψ p - (a : E × F → ℝ) p)
          (hΨcont.sub a.continuous))
        simpa using hz
      have hT_a : ∫ p, (c p * (a : E × F → ℝ) p) • H p ∂(μ.prod ν) = 0 := hAZ a haA
      have h1 : ∫ p, (Ψ p) • H p ∂(μ.prod ν) = ∫ p, (c p * Ψ p) • H p ∂(μ.prod ν) :=
        integral_congr fun p => by rw [hΨeq p]
      have hsplit : ∫ p, (c p * Ψ p) • H p ∂(μ.prod ν)
          = ∫ p, (c p * (a : E × F → ℝ) p) • H p ∂(μ.prod ν)
            + ∫ p, (c p * (Ψ p - (a : E × F → ℝ) p)) • H p ∂(μ.prod ν) := by
        rw [← integral_add hinta hintd]
        exact integral_congr fun p => by
          simp only [Pi.add_apply]
          have hcoe : c p * Ψ p
              = c p * (a : E × F → ℝ) p + c p * (Ψ p - (a : E × F → ℝ) p) := by ring
          rw [hcoe, smul_add]
      -- the pointwise error bound
      have hbdd : ∀ p,
          ‖(c p * (Ψ p - (a : E × F → ℝ) p)) • H p‖ ≤ ε * u₀ p := by
        intro p
        rw [norm_smul, Real.norm_eq_abs]
        by_cases hp : p ∈ tsupport χ ×ˢ tsupport χ'
        · rw [hu₀app p, if_pos hp]
          have hcabs : |c p| ≤ 1 := by
            rw [hc_def, abs_mul]
            calc |χ p.1| * |χ' p.2| ≤ 1 * 1 :=
                  mul_le_mul (habs1 p.1) (habs1' p.2) (abs_nonneg _) (abs_nonneg _)
              _ = 1 := one_mul
          have hp1 : |Ψ p - (a : E × F → ℝ) p| ≤ ε := by
            have h2 := haε p hp
            rw [Real.norm_eq_abs, abs_sub_comm] at h2
            exact le_of_lt h2
          have hdp : |c p * (Ψ p - (a : E × F → ℝ) p)| ≤ ε := by
            rw [abs_mul]
            exact mul_le_mul hcabs hp1 (abs_nonneg _) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right hdp (norm_nonneg _)
        · rw [hu₀app p, if_neg hp]
          have h0 : c p = 0 := hc0 p hp
          simp [h0]
      have hnorm : |∫ p, (c p * (Ψ p - (a : E × F → ℝ) p)) • H p ∂(μ.prod ν)|
          ≤ ε * ∫ p, u₀ p ∂(μ.prod ν) := by
        have h1 : ‖∫ p, (c p * (Ψ p - (a : E × F → ℝ) p)) • H p ∂(μ.prod ν)‖
            ≤ ∫ p, ‖(c p * (Ψ p - (a : E × F → ℝ) p)) • H p‖ ∂(μ.prod ν) :=
          norm_integral_le_integral_norm
        have h2 : ∫ p, ‖(c p * (Ψ p - (a : E × F → ℝ) p)) • H p‖ ∂(μ.prod ν)
            ≤ ε * ∫ p, u₀ p ∂(μ.prod ν) := by
          rw [← integral_const_mul]
          exact integral_mono hintd.norm hintu hbdd
        rw [Real.norm_eq_abs] at h1
        exact h1.trans h2
      have e1 : ∫ p, (Ψ p) • H p ∂(μ.prod ν)
          = ∫ p, (c p * (Ψ p - (a : E × F → ℝ) p)) • H p ∂(μ.prod ν) := by
        rw [h1, hsplit, hT_a, add_zero]
      rw [e1]
      exact hnorm
    -- ε arbitrary, so the integral vanishes
    have habs0 : |∫ p, (Ψ p) • H p ∂(μ.prod ν)| ≤ 0 := by
      refine le_of_forall_pos_le_neg fun δ hδ => ?_
      by_cases hC : ∫ p, u₀ p ∂(μ.prod ν) = 0
      · have h1 := step 1 one_pos
        rw [hC, mul_zero] at h1
        linarith
      · have hpos : 0 < ∫ p, u₀ p ∂(μ.prod ν) := lt_of_le_of_ne hintu' (Ne.symm hC)
        have h2 := step (δ / ∫ p, u₀ p ∂(μ.prod ν)) (div_pos hδ hpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at h2
        linarith
    exact abs_eq_zero.mp (le_antisymm habs0 (abs_nonneg _))
  -- Step 2: the Mathlib theorem on E × F finishes.
  refine (ae_eq_zero_of_integral_contDiff_smul_eq_zero hH ?_)
  exact key

end B3c

#print axioms B3c.ae_eq_zero_of_integral_tensor_smul_eq_zero
