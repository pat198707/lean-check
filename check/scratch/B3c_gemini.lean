import Mathlib

open MeasureTheory Set
open scoped ContDiff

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
  have hsub : closure (Function.support φ) ⊆ Metric.closedThickening 1 K :=
    (closure_mono hφ).trans Metric.thickening_subset_closedThickening
  exact (Metric.isCompact_closedThickening hK 1).of_isClosed_subset isClosed_closure hsub

private lemma exists_smooth_cutoff_one_on {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {K : Set G} (hK : IsCompact K) :
    ∃ χ : G → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x ∈ K, χ x = 1) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) := by
  obtain ⟨χ, hmd, hrange, hsupp, heq1⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (n := (∞ : ℕ∞))
      Metric.isOpen_thickening hK.isClosed (Metric.self_subset_thickening zero_lt_one K)
  refine ⟨χ, contMDiff_iff_contDiff.mp hmd, ?_, ?_, ?_⟩
  · refine hasCompactSupport_of_support_subset_thickening hK ?_
    simp [hsupp]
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
  have hK₁ : IsCompact K₁ := (isCompact_tsupport Ψ).image continuous_fst
  have hK₂ : IsCompact K₂ := (isCompact_tsupport Ψ).image continuous_snd
  obtain ⟨χ, hχ_diff, hχ_supp, hχ_one, hχ_bounds⟩ := exists_smooth_cutoff_one_on hK₁
  obtain ⟨χ', hχ'_diff, hχ'_supp, hχ'_one, hχ'_bounds⟩ := exists_smooth_cutoff_one_on hK₂
  let cut : E × F → ℝ := fun p => χ p.1 * χ' p.2
  have hcut_cont : Continuous cut :=
    (hχ_diff.continuous.comp continuous_fst).mul (hχ'_diff.continuous.comp continuous_snd)
  let Q : Set (E × F) := tsupport χ ×ˢ tsupport χ'
  have hQ : IsCompact Q := (isCompact_tsupport χ).prod (isCompact_tsupport χ')
  have hcut_supp : HasCompactSupport cut := by
    have hsub : Function.support cut ⊆ Q := by
      intro p hp
      simp only [Function.mem_support, cut, mul_ne_zero_iff, not_or] at hp
      exact ⟨subset_closure hp.1, subset_closure hp.2⟩
    exact hQ.of_isClosed_subset isClosed_closure (closure_mono hsub)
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
    {k | ∃ (f : E → ℝ) (g : F → ℝ), ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      k = ⟨fun p => f p.1 * g p.2,
        (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩}
  let A : Subalgebra ℝ C(E × F, ℝ) := Algebra.adjoin ℝ S
  have hA_sep : A.SeparatesPoints := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ y₂ := fun h => hne (by simp [hx, h])
      obtain ⟨ℓ, hℓ⟩ := exists_separating_of_ne hy
      let k : C(E × F, ℝ) :=
        ⟨fun p => (1 : ℝ) * ℓ p.2, continuous_const.mul (ℓ.continuous.comp continuous_snd)⟩
      have hk_mem : k ∈ A := Algebra.subset_adjoin ⟨fun _ => 1, ℓ, contDiff_const, ℓ.contDiff, rfl⟩
      exact ⟨k, hk_mem, by simpa [k] using hℓ⟩
    · obtain ⟨ℓ, hℓ⟩ := exists_separating_of_ne hx
      let k : C(E × F, ℝ) :=
        ⟨fun p => ℓ p.1 * (1 : ℝ), (ℓ.continuous.comp continuous_fst).mul continuous_const⟩
      have hk_mem : k ∈ A := Algebra.subset_adjoin ⟨ℓ, fun _ => 1, ℓ.contDiff, contDiff_const, rfl⟩
      exact ⟨k, hk_mem, by simpa [k] using hℓ⟩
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
      simp only [cut, ContinuousMap.coe_mk]
      ring
    simpa [hfun] using h0
  have hT_sub : ∀ a ∈ A, ∫ p, (cut p * a p) • H p ∂(μ.prod ν) = 0 := by
    intro a ha
    have ha_span : a ∈ Submodule.span ℝ S := by
      rw [← Algebra.adjoin_eq_span]
      exact ha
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
          (fun p => (cut p * x p) • H p) + (fun p => (cut p * y p) • H p) by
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

#print axioms B3c.ae_eq_zero_of_integral_tensor_smul_eq_zero
