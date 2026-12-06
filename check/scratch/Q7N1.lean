import Mathlib
/-! Q7 (Session 27, 6 Dec 2026): n = 1 boundary uniqueness, steps (ii)-(iii), ABSTRACT form.
Step (i) is already VERIFIED against the real statement (`n1_boundary_exact`, run 47569043828).
Here `G z s` plays `T.continuation v (fun _ => z) s` (orderedTube 1 = univ, so each slice is entire);
`fun p => G (p.1 * I) p.2` is the Euclidean slice (`root` + `smooth`, separated 1 = univ). -/
open Filter Topology MeasureTheory Complex Set
open scoped Nat ContDiff

noncomputable section
namespace Q7

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Taylor coefficients at 0 of the entire slice `z ↦ G z s`. -/
def coeff (G : ℂ → E → ℂ) (m : ℕ) (s : E) : ℂ := iteratedDeriv m (fun z => G z s) 0

/-- Baire pieces: Cauchy-type coefficient bound at radius ρ with constant N. -/
def goodSet (G : ℂ → E → ℂ) (ρ : ℝ) (N : ℕ) : Set E :=
  {s | ∀ m, ‖coeff G m s‖ ≤ N * (m ! : ℝ) / ρ ^ m}

/-- (ii-a) Taylor expansion of each entire slice (Mathlib, Complex.TaylorSeries). -/
theorem slice_taylor (G : ℂ → E → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (z : ℂ) (s : E) :
    ∑' m, (m ! : ℂ)⁻¹ * coeff G m s * (z - 0) ^ m = G z s := by
  unfold coeff
  first
    | exact Complex.taylorSeries_eq_of_entire' 0 z (hG s)
    | exact Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) (hG s)
    | exact?

/-- (ii-b) MISSING PIECE A: Taylor coefficients are continuous in space. Paper: c_m(s) = (-i)^m ∂_t^m S(0,s)
with S(t,s) = G(t I, s) jointly C^∞. Needs: complex iterated derivative of an entire function equals
(-i)^m times the real iterated derivative along the imaginary axis (restrictScalars + composition with t ↦ t I). -/
theorem coeff_continuous (G : ℂ → E → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × E => G ((p.1 : ℂ) * I) p.2)) (m : ℕ) :
    Continuous (coeff G m) := by
  sorry

/-- (ii-c) PIECE B (Session 28 attempt, Mathlib Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le): Cauchy estimate for iterated derivatives of an entire function
(|f^(m)(0)| ≤ m! M_ρ / ρ^m with M_ρ = max on the circle |z| = ρ). Gives that the good sets cover. -/
theorem goodSet_cover (G : ℂ → E → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (ρ : ℝ) (hρ : 0 < ρ) :
    (⋃ N : ℕ, goodSet G ρ N) = univ := by
  refine eq_univ_of_forall fun s => ?_
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hG s).continuous.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine mem_iUnion.2 ⟨N, fun m => ?_⟩
  unfold coeff
  have hρm : (0 : ℝ) < ρ ^ m := pow_pos hρ m
  have hf : (0 : ℝ) ≤ (m ! : ℝ) := by positivity
  calc ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ (m ! : ℝ) * C / ρ ^ m :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hρ (hG s).diffContOnCl hC
    _ ≤ (m ! : ℝ) * N / ρ ^ m := by
        apply div_le_div_of_nonneg_right _ hρm.le
        exact mul_le_mul_of_nonneg_left hN hf
    _ = N * (m ! : ℝ) / ρ ^ m := by ring

/-- (ii-d) PROVED: each good set is closed (coefficients continuous). -/
theorem goodSet_closed (G : ℂ → E → ℂ) (hc : ∀ m, Continuous (coeff G m)) (ρ : ℝ) (N : ℕ) :
    IsClosed (goodSet G ρ N) := by
  unfold goodSet
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun m => isClosed_le (hc m).norm continuous_const

/-- (ii-e) PROVED modulo A, B: Baire, the union of interiors of the good sets is dense. -/
theorem good_dense (G : ℂ → E → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × E => G ((p.1 : ℂ) * I) p.2)) (ρ : ℝ) (hρ : 0 < ρ) :
    Dense (⋃ N : ℕ, interior (goodSet G ρ N)) :=
  dense_iUnion_interior_of_closed (fun N => goodSet_closed G (coeff_continuous G hG hS) ρ N)
    (goodSet_cover G hG ρ hρ)

/-- (ii-f) PIECE C (Session 28 attempt): on a good set the slice is bounded on the disc of radius ρ/2
(geometric series in the Taylor expansion `slice_taylor`). -/
theorem bound_on_good (G : ℂ → E → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (ρ : ℝ) (hρ : 0 < ρ)
    (N : ℕ) (s : E) (hs : s ∈ goodSet G ρ N) (z : ℂ) (hz : ‖z‖ ≤ ρ / 2) : ‖G z s‖ ≤ 2 * N := by
  have hterm : ∀ m : ℕ, ‖(m ! : ℂ)⁻¹ * coeff G m s * (z - 0) ^ m‖ ≤ (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
    intro m
    rw [sub_zero, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hfp : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hρm : (0 : ℝ) < ρ ^ m := pow_pos hρ m
    have hzm : ‖z‖ ^ m ≤ (ρ / 2) ^ m := pow_le_pow_left₀ (norm_nonneg z) hz m
    have hcm : ‖coeff G m s‖ ≤ N * (m ! : ℝ) / ρ ^ m := hs m
    have hNn : (0 : ℝ) ≤ N * (m ! : ℝ) / ρ ^ m := by positivity
    calc (m ! : ℝ)⁻¹ * ‖coeff G m s‖ * ‖z‖ ^ m
        ≤ (m ! : ℝ)⁻¹ * (N * (m ! : ℝ) / ρ ^ m) * (ρ / 2) ^ m := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hcm (by positivity)) hzm (by positivity)
          positivity
      _ = (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
          rw [div_pow, one_div_pow]
          field_simp
  have hsum : Summable (fun m : ℕ => (N : ℝ) * ((1 : ℝ) / 2) ^ m) := summable_geometric_two.mul_left _
  have hsn : Summable (fun m : ℕ => ‖(m ! : ℂ)⁻¹ * coeff G m s * (z - 0) ^ m‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  calc ‖G z s‖ = ‖∑' m : ℕ, (m ! : ℂ)⁻¹ * coeff G m s * (z - 0) ^ m‖ := by
        rw [slice_taylor G hG z s]
    _ ≤ ∑' m : ℕ, ‖(m ! : ℂ)⁻¹ * coeff G m s * (z - 0) ^ m‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' m : ℕ, (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
        first
          | exact hsn.tsum_le_tsum hterm hsum
          | exact tsum_le_tsum hterm hsn hsum
    _ = 2 * N := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-- (ii-g) PIECE D (Session 28 attempt, modulo A): the real slice is jointly measurable (pointwise limit of the continuous
Taylor partial sums Σ_{m ≤ M} c_m(s) t^m / m!, using A). -/
theorem real_slice_measurable (G : ℂ → E → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × E => G ((p.1 : ℂ) * I) p.2)) :
    Measurable (fun p : ℝ × E => G (p.1 : ℂ) p.2) := by
  have hc := coeff_continuous G hG hS
  refine measurable_of_tendsto_metrizable
    (f := fun M (p : ℝ × E) => ∑ m ∈ Finset.range M, (m ! : ℂ)⁻¹ * coeff G m p.2 * ((p.1 : ℂ) - 0) ^ m)
    (fun M => ?_) ?_
  · apply Continuous.measurable
    exact continuous_finset_sum _ fun m _ => (continuous_const.mul ((hc m).comp continuous_snd)).mul
      (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).pow m)
  · rw [tendsto_pi_nhds]
    intro p
    have hs : HasSum (fun m : ℕ => (m ! : ℂ)⁻¹ * coeff G m p.2 * ((p.1 : ℂ) - 0) ^ m) (G (p.1 : ℂ) p.2) := by
      have h0 := Complex.hasSum_taylorSeries_of_entire (hG p.2) 0 (p.1 : ℂ)
      simp only [smul_eq_mul] at h0
      unfold coeff
      convert h0 using 1
      funext m
      ring
    exact hs.tendsto_sum_nat

/-- (iii-a) Mathlib (du Bois-Reymond): a locally integrable function on an open set that integrates to 0
against every smooth compactly supported test inside it vanishes a.e. there. -/
theorem zero_ae_of_tests (f : ℝ × E → ℂ) (U : Set (ℝ × E)) (hU : IsOpen U)
    (hf : LocallyIntegrableOn f U volume)
    (h : ∀ g : ℝ × E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U → ∫ p, g p • f p = 0) :
    ∀ᵐ p ∂volume, p ∈ U → f p = 0 := by
  first
    | exact hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf h
    | exact IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hU hf h
    | exact ae_eq_zero_of_integral_contDiff_smul_eq_zero hU hf h
    | sorry

/-- (iii-b) PROVED: identity theorem for one slice. If an entire function vanishes on a nonempty open
real interval it vanishes identically. -/
theorem slice_zero_of_interval (g : ℂ → ℂ) (hg : Differentiable ℂ g) (a b : ℝ) (hab : a < b)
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

/-- (iii) TARGET (n = 1 uniqueness, abstract): two candidate continuations with the same real-time
smearings against every smooth compactly supported test coincide. Bochner junk is allowed in the
hypothesis; the Baire good sets make both integrands genuinely integrable on sub-boxes.
Assembly from the pieces above is NOT yet written (named sorry). -/
theorem n1_unique (F F' : ℂ → E → ℂ)
    (hF : ∀ s, Differentiable ℂ (fun z => F z s)) (hF' : ∀ s, Differentiable ℂ (fun z => F' z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × E => F ((p.1 : ℂ) * I) p.2))
    (hS' : ContDiff ℝ ∞ (fun p : ℝ × E => F' ((p.1 : ℂ) * I) p.2))
    (h : ∀ g : ℝ × E → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ p, F (p.1 : ℂ) p.2 * g p = ∫ p, F' (p.1 : ℂ) p.2 * g p) :
    F = F' := by
  sorry

end Q7
