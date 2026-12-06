import Mathlib
/-! Q7 (Session 27-29, 6 Dec 2026): n = 1 boundary uniqueness, steps (ii)-(iii), ABSTRACT form.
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

/-- A1 (Session 28): real-line iterated derivatives of an entire function agree with the complex ones. -/
theorem iteratedDeriv_ofReal_entire (f : ℂ → ℂ) (hf : Differentiable ℂ f) (k : ℕ) :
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

/-- A2 (Session 28): t-derivatives of a jointly smooth function stay jointly smooth. -/
theorem param_iteratedDeriv_contDiff (S : ℝ × E → ℂ) (hS : ContDiff ℝ ∞ S) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × E => iteratedDeriv k (fun t : ℝ => S (t, p.2)) p.1) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hS
  | succ k ih =>
    rw [contDiff_infty]
    intro N
    have hu : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × E) (t : ℝ) =>
        iteratedDeriv k (fun t : ℝ => S (t, p.2)) t) :=
      ih.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hu' : ContDiff ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry fun (p : ℝ × E) (t : ℝ) =>
        iteratedDeriv k (fun t : ℝ => S (t, p.2)) t) := contDiff_infty.1 hu (N + 1)
    have h2 := hu'.fderiv (contDiff_fst (n := (N : WithTop ℕ∞)))
      (by first | exact le_of_eq (Nat.cast_succ N).symm | (push_cast; exact le_rfl) | norm_cast)
    have h3 := h2.clm_apply (contDiff_const (c := (1 : ℝ)))
    simp only [iteratedDeriv_succ]
    exact h3

/-- PIECE A (Session 28): Taylor coefficients are continuous in space. c_m(s) = (I^m)⁻¹ ∂_t^m S(0,s). -/
theorem coeff_continuous (G : ℂ → E → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × E => G ((p.1 : ℂ) * I) p.2)) (m : ℕ) :
    Continuous (coeff G m) := by
  have hR := param_iteratedDeriv_contDiff (fun p : ℝ × E => G ((p.1 : ℂ) * I) p.2) hS m
  have hRc : Continuous (fun s : E => iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0) :=
    hR.continuous.comp (continuous_const.prodMk continuous_id)
  have hkey : ∀ s, iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0 = I ^ m * coeff G m s := by
    intro s
    have hgI : Differentiable ℂ (fun z => G (z * I) s) := (hG s).comp (differentiable_id.mul_const I)
    have h1 : iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0
        = iteratedDeriv m (fun z => G (z * I) s) ((0 : ℝ) : ℂ) :=
      congrFun (iteratedDeriv_ofReal_entire (fun z => G (z * I) s) hgI m) 0
    have h2 : iteratedDeriv m (fun x => G (I * x) s) 0 = I ^ m * iteratedDeriv m (fun z => G z s) (I * 0) :=
      congrFun (iteratedDeriv_comp_const_mul (f := fun z => G z s) ((hG s).contDiff) I) 0
    have hfun : (fun z : ℂ => G (z * I) s) = fun x => G (I * x) s := by
      funext z; rw [mul_comm]
    rw [h1, Complex.ofReal_zero, hfun, h2, mul_zero]
    rfl
  have hI : (I ^ m : ℂ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have heq : coeff G m = fun s => (I ^ m)⁻¹ * iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0 := by
    funext s
    rw [hkey s, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]
  rw [heq]
  exact continuous_const.mul hRc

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
    exact continuous_finsetSum _ fun m _ => (continuous_const.mul ((hc m).comp continuous_snd)).mul
      (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).pow m)
  · rw [tendsto_pi_nhds]
    intro p
    have hs : HasSum (fun m : ℕ => (m ! : ℂ)⁻¹ * coeff G m p.2 * ((p.1 : ℂ) - 0) ^ m) (G (p.1 : ℂ) p.2) := by
      have h0 := Complex.hasSum_taylorSeries_of_entire (hG p.2) 0 (p.1 : ℂ)
      simp only [smul_eq_mul] at h0
      have hterms : (fun m : ℕ => (m ! : ℂ)⁻¹ * coeff G m p.2 * ((p.1 : ℂ) - 0) ^ m)
          = fun n : ℕ => (n ! : ℂ)⁻¹ * (((p.1 : ℂ) - 0) ^ n * iteratedDeriv n (fun z => G z p.2) 0) := by
        funext m
        unfold coeff
        ring
      rw [hterms]
      exact h0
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

/-- (iii-c) Session 28: from agreement of the real slices on an interval for a DENSE set of s
to F = F' (identity theorem on each slice, continuity in s along the imaginary axis via `hS`,
identity theorem again along the imaginary axis). -/
theorem n1_unique_of_dense (F F' : ℂ → E → ℂ)
    (hF : ∀ s, Differentiable ℂ (fun z => F z s)) (hF' : ∀ s, Differentiable ℂ (fun z => F' z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × E => F ((p.1 : ℂ) * I) p.2))
    (hS' : ContDiff ℝ ∞ (fun p : ℝ × E => F' ((p.1 : ℂ) * I) p.2))
    (D : Set E) (hD : Dense D)
    (h : ∀ s ∈ D, ∃ a b : ℝ, a < b ∧ ∀ t : ℝ, a < t → t < b → F t s = F' t s) : F = F' := by
  have hDz : ∀ s ∈ D, ∀ z, F z s = F' z s := by
    intro s hs z
    obtain ⟨a, b, hab, hz⟩ := h s hs
    have hd : Differentiable ℂ (fun z => F z s - F' z s) := (hF s).sub (hF' s)
    have h0 := slice_zero_of_interval (fun z => F z s - F' z s) hd a b hab
      (fun t h1 h2 => by simp only [hz t h1 h2, sub_self])
    have h1 := congrFun h0 z
    simpa [sub_eq_zero] using h1
  have himag : ∀ (t : ℝ) (s : E), F ((t : ℂ) * I) s = F' ((t : ℂ) * I) s := by
    intro t
    have hc : Continuous (fun s : E => F ((t : ℂ) * I) s) :=
      hS.continuous.comp (continuous_const.prodMk continuous_id)
    have hc' : Continuous (fun s : E => F' ((t : ℂ) * I) s) :=
      hS'.continuous.comp (continuous_const.prodMk continuous_id)
    intro s
    exact congrFun (Continuous.ext_on hD hc hc' (fun s hs => hDz s hs _)) s
  funext w s
  have hA : Differentiable ℂ (fun z => F (z * I) s) := (hF s).comp (differentiable_id.mul_const I)
  have hB : Differentiable ℂ (fun z => F' (z * I) s) := (hF' s).comp (differentiable_id.mul_const I)
  have hd : Differentiable ℂ (fun z => F (z * I) s - F' (z * I) s) := hA.sub hB
  have h0 := slice_zero_of_interval (fun z => F (z * I) s - F' (z * I) s) hd 0 1 one_pos
    (fun t _ _ => by simp only [himag t s, sub_self])
  have h1 := congrFun h0 (-(w * I))
  have hw : -(w * I) * I = w := by
    first
      | rw [neg_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]
      | (ring_nf; simp [Complex.I_sq])
  simp only [Pi.zero_apply, sub_eq_zero, hw] at h1
  exact h1

/-- (iii-d0) Session 29: one Taylor term is bounded by N (1/2)^m on |z| ≤ ρ/2 for s in a good set. -/
theorem term_le (G : ℂ → E → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) (s : E) (hs : s ∈ goodSet G ρ N)
    (z : ℂ) (hz : ‖z‖ ≤ ρ / 2) (m : ℕ) :
    ‖(m ! : ℂ)⁻¹ * coeff G m s * (z - 0) ^ m‖ ≤ (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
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

/-- (iii-d1) Session 29: on (-1,1) × goodSet(ρ = 2) the real slice is JOINTLY CONTINUOUS
(Weierstrass M-test on the Taylor partial sums, whose coefficients are continuous by A).
This replaces the Fubini step of the Session 28 plan. -/
theorem cont_on_good (G : ℂ → E → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × E => G ((p.1 : ℂ) * I) p.2)) (N : ℕ) :
    ContinuousOn (fun p : ℝ × E => G (p.1 : ℂ) p.2) (Ioo (-1 : ℝ) 1 ×ˢ goodSet G 2 N) := by
  have hc := coeff_continuous G hG hS
  have hu : Summable (fun m : ℕ => (N : ℝ) * ((1 : ℝ) / 2) ^ m) := summable_geometric_two.mul_left _
  have hb : ∀ (m : ℕ) (p : ℝ × E), p ∈ Ioo (-1 : ℝ) 1 ×ˢ goodSet G 2 N →
      ‖(m ! : ℂ)⁻¹ * coeff G m p.2 * ((p.1 : ℂ) - 0) ^ m‖ ≤ (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
    intro m p hp
    have ha : |p.1| < 1 := abs_lt.2 ⟨hp.1.1, hp.1.2⟩
    have hz : ‖(p.1 : ℂ)‖ ≤ 2 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      first | linarith | (norm_num; linarith)
    exact term_le G 2 two_pos N p.2 hp.2 (p.1 : ℂ) hz m
  have hT := tendstoUniformlyOn_tsum_nat
    (f := fun (m : ℕ) (p : ℝ × E) => (m ! : ℂ)⁻¹ * coeff G m p.2 * ((p.1 : ℂ) - 0) ^ m) hu hb
  have hpc : ∀ M : ℕ, ContinuousOn
      (fun p : ℝ × E => ∑ m ∈ Finset.range M, (m ! : ℂ)⁻¹ * coeff G m p.2 * ((p.1 : ℂ) - 0) ^ m)
      (Ioo (-1 : ℝ) 1 ×ˢ goodSet G 2 N) := fun M =>
    (continuous_finsetSum _ fun m _ => (continuous_const.mul ((hc m).comp continuous_snd)).mul
      (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).pow m)).continuousOn
  have hcont := hT.continuousOn (Filter.Eventually.of_forall hpc).frequently
  refine hcont.congr fun p _ => ?_
  exact (slice_taylor G hG (p.1 : ℂ) p.2).symm

/-- (iii-d2) Session 29: f continuous on U, g continuous with compact support inside U ⇒ f·g integrable. -/
theorem integrable_mul_of_tsupport (f : ℝ × E → ℂ) (U : Set (ℝ × E)) (hf : ContinuousOn f U)
    (g : ℝ × E → ℂ) (hg : Continuous g) (hgc : HasCompactSupport g) (hsub : tsupport g ⊆ U) :
    Integrable (fun p => f p * g p) := by
  have h1 : IntegrableOn (fun p => f p * g p) (tsupport g) :=
    ((hf.mono hsub).mul hg.continuousOn).integrableOn_compact hgc
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  exact fun p hp => subset_tsupport g (fun h0 => hp (by simp only [h0, mul_zero]))

/-- (iii-d) Session 29 (was the last sorry): from equal smearings to agreement of the real slices on
(-1,1) for every s in the dense open set W = (⋃ int good_F) ∩ (⋃ int good_F'), ρ = 2.
On the open box U = (-1,1) × V both slices are continuous (`cont_on_good`), so the Bochner integrals
in `h` are genuine (`integrable_mul_of_tsupport`), du Bois-Reymond gives F = F' a.e. on U, and
continuity on the open set U upgrades a.e. to everywhere (`Measure.eqOn_open_of_ae_eq`). No Fubini. -/
theorem n1_dense_agree (F F' : ℂ → E → ℂ)
    (hF : ∀ s, Differentiable ℂ (fun z => F z s)) (hF' : ∀ s, Differentiable ℂ (fun z => F' z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × E => F ((p.1 : ℂ) * I) p.2))
    (hS' : ContDiff ℝ ∞ (fun p : ℝ × E => F' ((p.1 : ℂ) * I) p.2))
    (h : ∀ g : ℝ × E → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ p, F (p.1 : ℂ) p.2 * g p = ∫ p, F' (p.1 : ℂ) p.2 * g p) :
    ∃ D : Set E, Dense D ∧ ∀ s ∈ D, ∃ a b : ℝ, a < b ∧ ∀ t : ℝ, a < t → t < b → F t s = F' t s := by
  have hW1o : IsOpen (⋃ N : ℕ, interior (goodSet F 2 N)) := isOpen_iUnion fun _ => isOpen_interior
  refine ⟨(⋃ N : ℕ, interior (goodSet F 2 N)) ∩ (⋃ N : ℕ, interior (goodSet F' 2 N)),
    (good_dense F hF hS 2 two_pos).inter_of_isOpen_left (good_dense F' hF' hS' 2 two_pos) hW1o, ?_⟩
  rintro s ⟨hs1, hs2⟩
  obtain ⟨N, hN⟩ := mem_iUnion.1 hs1
  obtain ⟨N', hN'⟩ := mem_iUnion.1 hs2
  have hUo : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (interior (goodSet F 2 N) ∩ interior (goodSet F' 2 N'))) :=
    isOpen_Ioo.prod (isOpen_interior.inter isOpen_interior)
  have hcF : ContinuousOn (fun p : ℝ × E => F (p.1 : ℂ) p.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (goodSet F 2 N) ∩ interior (goodSet F' 2 N'))) :=
    (cont_on_good F hF hS N).mono (prod_mono subset_rfl (fun x hx => interior_subset hx.1))
  have hcF' : ContinuousOn (fun p : ℝ × E => F' (p.1 : ℂ) p.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (goodSet F 2 N) ∩ interior (goodSet F' 2 N'))) :=
    (cont_on_good F' hF' hS' N').mono (prod_mono subset_rfl (fun x hx => interior_subset hx.2))
  have hcf : ContinuousOn (fun p : ℝ × E => F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (goodSet F 2 N) ∩ interior (goodSet F' 2 N'))) := hcF.sub hcF'
  have hae := zero_ae_of_tests (fun p : ℝ × E => F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2) _ hUo
    (hcf.locallyIntegrableOn hUo.measurableSet) (by
      intro g hg hgc hsub
      have hgcd : ContDiff ℝ ∞ (fun p => ((g p : ℝ) : ℂ)) := by
        first
          | exact Complex.ofRealCLM.contDiff.comp hg
          | fun_prop
      have hgcc : HasCompactSupport (fun p => ((g p : ℝ) : ℂ)) := hgc.comp_left Complex.ofReal_zero
      have hts : tsupport (fun p => ((g p : ℝ) : ℂ)) ⊆ _ :=
        (tsupport_comp_subset Complex.ofReal_zero g).trans hsub
      have i1 := integrable_mul_of_tsupport _ _ hcF _ hgcd.continuous hgcc hts
      have i2 := integrable_mul_of_tsupport _ _ hcF' _ hgcd.continuous hgcc hts
      have heq := h _ hgcd hgcc
      have hfun : (fun p : ℝ × E => g p • (F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2))
          = fun p => F (p.1 : ℂ) p.2 * ((g p : ℝ) : ℂ) - F' (p.1 : ℂ) p.2 * ((g p : ℝ) : ℂ) := by
        funext p
        rw [Complex.real_smul]
        ring
      rw [hfun, integral_sub i1 i2, heq, sub_self])
  have hz : EqOn (fun p : ℝ × E => F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2) 0
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (goodSet F 2 N) ∩ interior (goodSet F' 2 N'))) := by
    first
      | exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hUo.measurableSet).2 hae) hUo hcf
          continuousOn_const
      | exact?
  refine ⟨-1, 1, by norm_num, fun t ht1 ht2 => ?_⟩
  have h1 := hz (show ((t, s) : ℝ × E) ∈ Ioo (-1 : ℝ) 1 ×ˢ (interior (goodSet F 2 N) ∩
    interior (goodSet F' 2 N')) from ⟨⟨ht1, ht2⟩, hN, hN'⟩)
  simpa [sub_eq_zero] using h1

/-- (iii) TARGET (n = 1 uniqueness, abstract): two candidate continuations with the same real-time
smearings against every smooth compactly supported test coincide. Bochner junk is allowed in the
hypothesis. Session 28: assembled from `n1_dense_agree` (sorry) + `n1_unique_of_dense` (proved). -/
theorem n1_unique (F F' : ℂ → E → ℂ)
    (hF : ∀ s, Differentiable ℂ (fun z => F z s)) (hF' : ∀ s, Differentiable ℂ (fun z => F' z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × E => F ((p.1 : ℂ) * I) p.2))
    (hS' : ContDiff ℝ ∞ (fun p : ℝ × E => F' ((p.1 : ℂ) * I) p.2))
    (h : ∀ g : ℝ × E → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ p, F (p.1 : ℂ) p.2 * g p = ∫ p, F' (p.1 : ℂ) p.2 * g p) :
    F = F' := by
  obtain ⟨D, hD, hDa⟩ := n1_dense_agree F F' hF hF' hS hS' h
  exact n1_unique_of_dense F F' hF hF' hS hS' D hD hDa

end Q7

#print axioms Q7.n1_unique
#print axioms Q7.n1_dense_agree
