import Mathlib

/-! # B4 step 1: repeated integration by parts on a horizontal line (camp 3, pure Mathlib)

Fixed-height step of one-variable boundary-value uniqueness. Let `G k` be a chain of primitives
(`G (k+1)' = G k`) along the horizontal line `Im z = y`, and let `φ` be a smooth real test function
supported in `(a, b)`. Then the pairing of `G 0` on that line with `φ` equals `(-1)^m` times the
pairing of `G m` with the `m`-th derivative of `φ`, for every `m`. -/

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

#print axioms B4.ibp_iter
#print axioms B4.ibp_line
