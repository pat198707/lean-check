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

/-- (ii-c) MISSING PIECE B: Cauchy estimate for iterated derivatives of an entire function
(|f^(m)(0)| ≤ m! M_ρ / ρ^m with M_ρ = max on the circle |z| = ρ). Gives that the good sets cover. -/
theorem goodSet_cover (G : ℂ → E → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (ρ : ℝ) (hρ : 0 < ρ) :
    (⋃ N : ℕ, goodSet G ρ N) = univ := by
  sorry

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

/-- (ii-f) MISSING PIECE C (elementary): on a good set the slice is bounded on the disc of radius ρ/2
(geometric series in the Taylor expansion `slice_taylor`). -/
theorem bound_on_good (G : ℂ → E → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (ρ : ℝ) (hρ : 0 < ρ)
    (N : ℕ) (s : E) (hs : s ∈ goodSet G ρ N) (z : ℂ) (hz : ‖z‖ ≤ ρ / 2) : ‖G z s‖ ≤ 2 * N := by
  sorry

/-- (ii-g) MISSING PIECE D: the real slice is jointly measurable (pointwise limit of the continuous
Taylor partial sums Σ_{m ≤ M} c_m(s) t^m / m!, using A). -/
theorem real_slice_measurable (G : ℂ → E → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × E => G ((p.1 : ℂ) * I) p.2)) :
    Measurable (fun p : ℝ × E => G (p.1 : ℂ) p.2) := by
  sorry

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
