import Mathlib
open MeasureTheory Filter Set Complex Topology Metric
open scoped Interval

/-! R4, Meta step 2 (one integration by parts in t).
  For f holomorphic on {Im > 0}, ψ ∈ C¹ with ψ 1 = 0 and Im w > 0:
    d/dw ∫₀¹ f(w+tI) ψ(t) dt = I·ψ(0)·f(w) + I·∫₀¹ f(w+tI) ψ'(t) dt.
  Iterating this L times with ψ_k = t^(L-k)/(L-k)!·η gives F^(L) = f + R (Meta §5, item 2). -/
namespace C4R4m2

theorem primitive_hasDerivAt {f : ℂ → ℂ} {φ : ℝ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) (hφ : Continuous φ) :
    ∀ x₀ : ℂ, 0 < x₀.im → HasDerivAt (fun w => ∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * φ t)
      (∫ t in (0:ℝ)..1, deriv f (x₀ + (t:ℂ) * I) * φ t) x₀ := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hf' : ContinuousOn (deriv f) {z : ℂ | 0 < z.im} := (hf.deriv hU).continuousOn
  have him : ∀ (w : ℂ) (t : ℝ), (w + (t:ℂ) * I).im = w.im + t := by
    intro w t; simp
  intro x₀ hx₀
  have hx₀' : 0 < x₀.im := hx₀
  set ε := x₀.im / 2 with hε
  have εpos : 0 < ε := by positivity
  have hmem : ∀ w ∈ closedBall x₀ ε, ∀ t : ℝ, 0 ≤ t → w + (t:ℂ) * I ∈ {z : ℂ | 0 < z.im} := by
    intro w hw t ht
    have h1 : |(w - x₀).im| ≤ ‖w - x₀‖ := Complex.abs_im_le_norm _
    have h2 : ‖w - x₀‖ ≤ ε := by rw [← dist_eq_norm]; exact hw
    have h3 : (w - x₀).im = w.im - x₀.im := by simp
    rw [h3] at h1
    show 0 < (w + (t:ℂ) * I).im
    rw [him]
    have := (abs_le.mp (h1.trans h2)).1
    linarith
  -- compact set of shifted points
  set K : Set ℂ := (fun p : ℂ × ℝ => p.1 + (p.2:ℂ) * I) '' (closedBall x₀ ε ×ˢ Icc (0:ℝ) 1) with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall x₀ ε).prod isCompact_Icc).image (by fun_prop)
  have hKU : K ⊆ {z : ℂ | 0 < z.im} := by
    rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    exact hmem w hw t ht.1
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hf'.mono hKU)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hφ.continuousOn
  have hcontw : ∀ w ∈ closedBall x₀ ε,
      ContinuousOn (fun t : ℝ => f (w + (t:ℂ) * I) * φ t) (Icc (0:ℝ) 1) := by
    intro w hw
    refine ContinuousOn.mul ?_ hφ.continuousOn
    refine hf.continuousOn.comp (by fun_prop) ?_
    intro t ht; exact hmem w hw t ht.1
  have hsub : Ι (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0:ℝ)) (b := 1) (x₀ := x₀)
    (F := fun w t => f (w + (t:ℂ) * I) * φ t)
    (F' := fun w t => deriv f (w + (t:ℂ) * I) * φ t)
    (bound := fun _ => C * D) (closedBall_mem_nhds x₀ εpos) ?meas ?int ?meas' ?bd ?bint ?diff
  · exact key.2
  case meas =>
    filter_upwards [closedBall_mem_nhds x₀ εpos] with w hw
    exact ((hcontw w hw).mono hsub).aestronglyMeasurable measurableSet_uIoc
  case int =>
    exact (hcontw x₀ (mem_closedBall_self εpos.le)).intervalIntegrable_of_Icc zero_le_one
  case meas' =>
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine ContinuousOn.mul ?_ hφ.continuousOn
    refine hf'.comp (by fun_prop) ?_
    intro t ht; exact hmem x₀ (mem_closedBall_self εpos.le) t (hsub ht).1
  case bd =>
    refine Filter.Eventually.of_forall (fun t ht w hw => ?_)
    have hw' : w ∈ closedBall x₀ ε := hw
    have htI := hsub ht
    rw [norm_mul]
    have h1 : ‖deriv f (w + (t:ℂ) * I)‖ ≤ C := hC _ ⟨⟨w, t⟩, ⟨hw', htI⟩, rfl⟩
    have h2 : ‖φ t‖ ≤ D := hD t htI
    have hC0 : 0 ≤ C := (norm_nonneg _).trans h1
    exact mul_le_mul h1 h2 (norm_nonneg _) hC0
  case bint => exact intervalIntegrable_const
  case diff =>
    refine Filter.Eventually.of_forall (fun t ht w hw => ?_)
    have hw' : w ∈ closedBall x₀ ε := hw
    have hin := hmem w hw' t (hsub ht).1
    have hd : DifferentiableAt ℂ f (w + (t:ℂ) * I) := hf.differentiableAt (hU.mem_nhds hin)
    have h1 : HasDerivAt (fun x : ℂ => x + (t:ℂ) * I) 1 w := (hasDerivAt_id w).add_const _
    have h2 := hd.hasDerivAt.comp w h1
    simpa using h2.mul_const (φ t)


/-- Integration by parts in t, using d/dt f(w+tI) = I·f'(w+tI). -/
theorem ibp_shift {f : ℂ → ℂ} {ψ ψ' : ℝ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hψ' : Continuous ψ') (h1 : ψ 1 = 0)
    {w : ℂ} (hw : 0 < w.im) :
    (∫ t in (0:ℝ)..1, deriv f (w + (t:ℂ) * I) * ψ t) =
      I * ψ 0 * f w + I * ∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * ψ' t := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hf' : ContinuousOn (deriv f) {z : ℂ | 0 < z.im} := (hf.deriv hU).continuousOn
  have hmem : ∀ t : ℝ, 0 ≤ t → w + (t:ℂ) * I ∈ {z : ℂ | 0 < z.im} := by
    intro t ht
    have him : (w + (t:ℂ) * I).im = w.im + t := by simp
    show 0 < (w + (t:ℂ) * I).im
    rw [him]; linarith
  have hv : ∀ t ∈ [[(0:ℝ), 1]],
      HasDerivAt (fun s : ℝ => f (w + (s:ℂ) * I)) (deriv f (w + (t:ℂ) * I) * I) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hd : DifferentiableAt ℂ f (w + (t:ℂ) * I) := hf.differentiableAt (hU.mem_nhds (hmem t ht.1))
    have h1 : HasDerivAt (fun z : ℂ => w + z * I) I (t:ℂ) := by
      simpa using ((hasDerivAt_id (t:ℂ)).mul_const I).const_add w
    have h2 : HasDerivAt (fun z : ℂ => f (w + z * I)) (deriv f (w + (t:ℂ) * I) * I) (t:ℂ) :=
      hd.hasDerivAt.comp (t:ℂ) h1
    exact h2.comp_ofReal
  have hv' : IntervalIntegrable (fun t : ℝ => deriv f (w + (t:ℂ) * I) * I) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul ?_ continuousOn_const
    refine hf'.comp (by fun_prop) ?_
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact hmem t ht.1
  have key : (∫ x in (0:ℝ)..1, ψ x * (deriv f (w + (x:ℂ) * I) * I)) =
      ψ 1 * f (w + ((1:ℝ):ℂ) * I) - ψ 0 * f (w + ((0:ℝ):ℂ) * I) -
        ∫ x in (0:ℝ)..1, ψ' x * f (w + (x:ℂ) * I) :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => hψ t) hv
      (hψ'.intervalIntegrable 0 1) hv'
  have e1 : (∫ x in (0:ℝ)..1, ψ x * (deriv f (w + (x:ℂ) * I) * I)) =
      I * ∫ x in (0:ℝ)..1, deriv f (w + (x:ℂ) * I) * ψ x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x; ring
  have e2 : (∫ x in (0:ℝ)..1, ψ' x * f (w + (x:ℂ) * I)) =
      ∫ x in (0:ℝ)..1, f (w + (x:ℂ) * I) * ψ' x := by
    congr 1; funext x; ring
  have hw0 : w + ((0:ℝ):ℂ) * I = w := by simp
  rw [e1, e2, h1, hw0] at key
  linear_combination (-I) * key + (∫ x in (0:ℝ)..1, deriv f (w + (x:ℂ) * I) * ψ x) * I_sq

/-- Step 2, one step: derivative of the ψ-primitive. -/
theorem primitive_hasDerivAt_ibp {f : ℂ → ℂ} {ψ ψ' : ℝ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hψ' : Continuous ψ') (h1 : ψ 1 = 0)
    {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (fun z => ∫ t in (0:ℝ)..1, f (z + (t:ℂ) * I) * ψ t)
      (I * ψ 0 * f w + I * ∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * ψ' t) w := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr (fun t => (hψ t).continuousAt)
  rw [← ibp_shift hf hψ hψ' h1 hw]
  exact primitive_hasDerivAt hf hψc w hw

/-- d/dt t^(m+1)/(m+1)! = t^m/m! (complex-valued, real variable). -/
theorem pow_div_fact_hasDerivAt (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s:ℂ) ^ (m+1) / ((m+1).factorial : ℂ))
      ((t:ℂ) ^ m / (m.factorial : ℂ)) t := by
  have h := ((hasDerivAt_pow (m+1) (t:ℂ)).div_const (((m+1).factorial : ℕ) : ℂ)).comp_ofReal
  convert h using 1
  have h1 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2 : ((m:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

/-- Step 2, concrete weights ψ_n = t^n/n!·η (n = m+1 ≥ 1, so ψ_n(0) = 0):
  d/dw F_{m+1} = I·F_m + I·R_{m+1}, with R the η'-weighted primitive. -/
theorem step_succ {f : ℂ → ℂ} {η η' : ℝ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hη : ∀ t, HasDerivAt η (η' t) t) (hη' : Continuous η') (h1 : η 1 = 0)
    (m : ℕ) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (fun z => ∫ t in (0:ℝ)..1,
        f (z + (t:ℂ) * I) * ((t:ℂ) ^ (m+1) / ((m+1).factorial : ℂ) * η t))
      (I * (∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * ((t:ℂ) ^ m / (m.factorial : ℂ) * η t)) +
       I * ∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * ((t:ℂ) ^ (m+1) / ((m+1).factorial : ℂ) * η' t)) w := by
  have hηc : Continuous η := continuous_iff_continuousAt.mpr (fun t => (hη t).continuousAt)
  have hψ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (s:ℂ) ^ (m+1) / ((m+1).factorial : ℂ) * η s)
      ((t:ℂ) ^ m / (m.factorial : ℂ) * η t + (t:ℂ) ^ (m+1) / ((m+1).factorial : ℂ) * η' t) t :=
    fun t => (pow_div_fact_hasDerivAt m t).mul (hη t)
  have hψ' : Continuous (fun t : ℝ =>
      (t:ℂ) ^ m / (m.factorial : ℂ) * η t + (t:ℂ) ^ (m+1) / ((m+1).factorial : ℂ) * η' t) := by
    fun_prop
  have h1' : (fun s : ℝ => (s:ℂ) ^ (m+1) / ((m+1).factorial : ℂ) * η s) 1 = 0 := by
    simp [h1]
  have key := primitive_hasDerivAt_ibp hf hψ hψ' h1' hw
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hfc : ContinuousOn (fun t : ℝ => f (w + (t:ℂ) * I)) [[(0:ℝ), 1]] := by
    refine hf.continuousOn.comp (by fun_prop) ?_
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have him : (w + (t:ℂ) * I).im = w.im + t := by simp
    show 0 < (w + (t:ℂ) * I).im
    rw [him]; linarith [ht.1]
  have i1 : IntervalIntegrable (fun t : ℝ => f (w + (t:ℂ) * I) * ((t:ℂ) ^ m / (m.factorial : ℂ) * η t))
      volume 0 1 :=
    (hfc.mul (by fun_prop : Continuous fun t : ℝ => (t:ℂ) ^ m / (m.factorial : ℂ) * η t).continuousOn).intervalIntegrable
  have i2 : IntervalIntegrable (fun t : ℝ => f (w + (t:ℂ) * I) *
      ((t:ℂ) ^ (m+1) / ((m+1).factorial : ℂ) * η' t)) volume 0 1 :=
    (hfc.mul (by fun_prop : Continuous fun t : ℝ =>
      (t:ℂ) ^ (m+1) / ((m+1).factorial : ℂ) * η' t).continuousOn).intervalIntegrable
  have hint : (∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) *
      ((t:ℂ) ^ m / (m.factorial : ℂ) * η t + (t:ℂ) ^ (m+1) / ((m+1).factorial : ℂ) * η' t)) =
      (∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * ((t:ℂ) ^ m / (m.factorial : ℂ) * η t)) +
      ∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * ((t:ℂ) ^ (m+1) / ((m+1).factorial : ℂ) * η' t) := by
    rw [← intervalIntegral.integral_add i1 i2]
    congr 1; funext t; ring
  have h0 : ((0:ℝ):ℂ) ^ (m+1) / ((m+1).factorial : ℂ) * η 0 = 0 := by simp
  rw [h0, hint] at key
  convert key using 1
  ring


/-! Step 2, closing: L-fold iteration. ψs n is the n-th derivative of the weight ψs 0,
  all vanishing at t = 1. -/

theorem iteratedDeriv_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) :
    ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m f) {z : ℂ | 0 < z.im} := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  intro m
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv hU

theorem iter_ibp {f : ℂ → ℂ} {ψs : ℕ → ℝ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hψ : ∀ n t, HasDerivAt (ψs n) (ψs (n+1) t) t) (h1 : ∀ n, ψs n 1 = 0) :
    ∀ k : ℕ, ∀ w : ℂ, 0 < w.im →
      iteratedDeriv k (fun z => ∫ t in (0:ℝ)..1, f (z + (t:ℂ) * I) * ψs 0 t) w =
        (∑ j ∈ Finset.range k, I ^ (j+1) * ψs j 0 * iteratedDeriv (k-1-j) f w) +
          I ^ k * ∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * ψs k t := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hcont : ∀ n, Continuous (ψs n) := fun n =>
    continuous_iff_continuousAt.mpr (fun t => (hψ n t).continuousAt)
  have hD := iteratedDeriv_differentiableOn hf
  intro k
  induction k with
  | zero => intro w _; simp
  | succ k ih =>
    intro w hw
    have hev : iteratedDeriv k (fun z => ∫ t in (0:ℝ)..1, f (z + (t:ℂ) * I) * ψs 0 t) =ᶠ[𝓝 w]
        fun z => (∑ j ∈ Finset.range k, I ^ (j+1) * ψs j 0 * iteratedDeriv (k-1-j) f z) +
          I ^ k * ∫ t in (0:ℝ)..1, f (z + (t:ℂ) * I) * ψs k t := by
      filter_upwards [hU.mem_nhds hw] with z hz using ih z hz
    have hsum : HasDerivAt
        (fun z => ∑ j ∈ Finset.range k, I ^ (j+1) * ψs j 0 * iteratedDeriv (k-1-j) f z)
        (∑ j ∈ Finset.range k, I ^ (j+1) * ψs j 0 * iteratedDeriv (k-1-j+1) f w) w := by
      have hj : ∀ j ∈ Finset.range k, HasDerivAt
          (fun z => I ^ (j+1) * ψs j 0 * iteratedDeriv (k-1-j) f z)
          (I ^ (j+1) * ψs j 0 * iteratedDeriv (k-1-j+1) f w) w := by
        intro j _
        have hd : DifferentiableAt ℂ (iteratedDeriv (k-1-j) f) w :=
          (hD (k-1-j)).differentiableAt (hU.mem_nhds hw)
        have := hd.hasDerivAt.const_mul (I ^ (j+1) * ψs j 0)
        first
          | (rw [← iteratedDeriv_succ] at this; exact this)
          | simpa [iteratedDeriv_succ] using this
      have h := HasDerivAt.sum (u := Finset.range k)
        (A := fun j z => I ^ (j+1) * ψs j 0 * iteratedDeriv (k-1-j) f z)
        (A' := fun j => I ^ (j+1) * ψs j 0 * iteratedDeriv (k-1-j+1) f w) hj
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      first
        | (simp only [Finset.sum_apply]; done)
        | (rw [Finset.sum_apply]; done)
        | simp [Finset.sum_apply]
    have hP := (primitive_hasDerivAt_ibp hf (hψ k) (hcont (k+1)) (h1 k) hw).const_mul (I ^ k)
    have htot : HasDerivAt
        (fun z => (∑ j ∈ Finset.range k, I ^ (j+1) * ψs j 0 * iteratedDeriv (k-1-j) f z) +
          I ^ k * ∫ t in (0:ℝ)..1, f (z + (t:ℂ) * I) * ψs k t)
        ((∑ j ∈ Finset.range k, I ^ (j+1) * ψs j 0 * iteratedDeriv (k-1-j+1) f w) +
          I ^ k * (I * ψs k 0 * f w + I * ∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * ψs (k+1) t)) w :=
      hsum.add hP
    rw [iteratedDeriv_succ, hev.deriv_eq, htot.deriv, Finset.sum_range_succ]
    have hcongr : (∑ j ∈ Finset.range k, I ^ (j+1) * ψs j 0 * iteratedDeriv (k-1-j+1) f w) =
        ∑ j ∈ Finset.range k, I ^ (j+1) * ψs j 0 * iteratedDeriv (k+1-1-j) f w := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have : k - 1 - j + 1 = k + 1 - 1 - j := by omega
      rw [this]
    have hk : k + 1 - 1 - k = 0 := by omega
    rw [hcongr, hk, iteratedDeriv_zero]
    ring

/-- Meta §5 item 2: with ψs j 0 = 0 for j < n and ψs n 0 = 1 (weight t^n/n!·η, η = 1 near 0),
  F^(n+1) = I^(n+1)·(f + R), R = ∫₀¹ f(w+tI)·ψs (n+1) t dt. -/
theorem iter_ibp_top {f : ℂ → ℂ} {ψs : ℕ → ℝ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hψ : ∀ n t, HasDerivAt (ψs n) (ψs (n+1) t) t) (h1 : ∀ n, ψs n 1 = 0)
    (n : ℕ) (h0 : ∀ j < n, ψs j 0 = 0) (hn : ψs n 0 = 1) {w : ℂ} (hw : 0 < w.im) :
    iteratedDeriv (n+1) (fun z => ∫ t in (0:ℝ)..1, f (z + (t:ℂ) * I) * ψs 0 t) w =
      I ^ (n+1) * (f w + ∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * ψs (n+1) t) := by
  rw [iter_ibp hf hψ h1 (n+1) w hw, Finset.sum_range_succ]
  have hz : (∑ j ∈ Finset.range n, I ^ (j+1) * ψs j 0 * iteratedDeriv (n+1-1-j) f w) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [h0 j (Finset.mem_range.mp hj)]
    ring
  have hk : n + 1 - 1 - n = 0 := by omega
  rw [hz, hk, iteratedDeriv_zero, hn]
  ring

end C4R4m2

#print axioms C4R4m2.iter_ibp
#print axioms C4R4m2.iter_ibp_top
namespace C4R4m2c

theorem iteratedDeriv_eqOn_open {g₁ g₂ : ℝ → ℂ} {S : Set ℝ} (hS : IsOpen S) (h : EqOn g₁ g₂ S) :
    ∀ k : ℕ, EqOn (iteratedDeriv k g₁) (iteratedDeriv k g₂) S := by
  intro k
  induction k with
  | zero => simpa [iteratedDeriv_zero] using h
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv k g₁ =ᶠ[𝓝 t] iteratedDeriv k g₂ := by
      filter_upwards [hS.mem_nhds ht] with x hx using ih hx
    exact hev.deriv_eq

theorem pow_div_fact_hasDerivAt (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s:ℂ) ^ (m+1) / ((m+1).factorial : ℂ))
      ((t:ℂ) ^ m / (m.factorial : ℂ)) t := by
  have h := ((hasDerivAt_pow (m+1) (t:ℂ)).div_const (((m+1).factorial : ℕ) : ℂ)).comp_ofReal
  convert h using 1
  have h1 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2 : ((m:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

theorem iteratedDeriv_pow_div_fact (n : ℕ) :
    ∀ k ≤ n, iteratedDeriv k (fun s : ℝ => (s:ℂ) ^ n / (n.factorial : ℂ)) =
      fun s : ℝ => (s:ℂ) ^ (n-k) / ((n-k).factorial : ℂ) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [iteratedDeriv_succ, ih (by omega)]
    funext t
    have e : n - k = (n - (k+1)) + 1 := by omega
    rw [e]
    exact (pow_div_fact_hasDerivAt (n - (k+1)) t).deriv

theorem weight_facts {η : ℝ → ℂ} (hη : ContDiff ℝ ⊤ η) {δ s : ℝ}
    (hδ : 0 < δ) (hs : s < 1) (hη0 : EqOn η (fun _ => 1) (Iio δ)) (hη1 : EqOn η (fun _ => 0) (Ioi s))
    (n : ℕ) :
    let ψs : ℕ → ℝ → ℂ := fun k => iteratedDeriv k (fun t : ℝ => (t:ℂ) ^ n / (n.factorial : ℂ) * η t)
    (∀ k t, HasDerivAt (ψs k) (ψs (k+1) t) t) ∧ (∀ k, ψs k 1 = 0) ∧
      (∀ j < n, ψs j 0 = 0) ∧ ψs n 0 = 1 ∧ EqOn (ψs (n+1)) (fun _ => 0) (Iio δ) := by
  intro ψs
  set ψ : ℝ → ℂ := fun t : ℝ => (t:ℂ) ^ n / (n.factorial : ℂ) * η t with hψdef
  have hψc : ContDiff ℝ ⊤ ψ := by
    have : ContDiff ℝ ⊤ (fun t : ℝ => (t:ℂ) ^ n / (n.factorial : ℂ)) :=
      ((ofRealCLM.contDiff).pow n).div_const _
    exact this.mul hη
  have hpoly : EqOn ψ (fun t : ℝ => (t:ℂ) ^ n / (n.factorial : ℂ)) (Iio δ) := by
    intro t ht; simp [hψdef, hη0 ht]
  have hzero : EqOn ψ (fun _ => (0:ℂ)) (Ioi s) := by
    intro t ht; simp [hψdef, hη1 ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k t
    have hd : Differentiable ℝ (iteratedDeriv k ψ) :=
      hψc.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)
    have := (hd t).hasDerivAt
    rw [← iteratedDeriv_succ] at this
    exact this
  · intro k
    have h := iteratedDeriv_eqOn_open isOpen_Ioi hzero k (show (1:ℝ) ∈ Ioi s from hs)
    show iteratedDeriv k ψ 1 = 0
    rw [h]; simp [iteratedDeriv_const]
  · intro j hj
    have h := iteratedDeriv_eqOn_open isOpen_Iio hpoly j (show (0:ℝ) ∈ Iio δ from hδ)
    show iteratedDeriv j ψ 0 = 0
    rw [h, iteratedDeriv_pow_div_fact n j hj.le]
    have : n - j ≠ 0 := by omega
    simp [this]
  · have h := iteratedDeriv_eqOn_open isOpen_Iio hpoly n (show (0:ℝ) ∈ Iio δ from hδ)
    show iteratedDeriv n ψ 0 = 1
    rw [h, iteratedDeriv_pow_div_fact n n le_rfl]
    simp
  · intro t ht
    have h := iteratedDeriv_eqOn_open isOpen_Iio hpoly (n+1) ht
    show iteratedDeriv (n+1) ψ t = 0
    rw [h, iteratedDeriv_succ, iteratedDeriv_pow_div_fact n n le_rfl]
    simp

end C4R4m2c

namespace C4R4m2

/-- Meta §5 item 2 (closed form). F(w) = ∫₀¹ f(w+tI)·t^n/n!·η(t) dt, L = n+1:
  F^(L)(w) = I^L·(f(w) + ∫₀¹ f(w+tI)·ρ(t) dt) on Im w > 0, with ρ = ψ^(L) vanishing on Iio δ. -/
theorem step2_closed {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    {η : ℝ → ℂ} (hη : ContDiff ℝ ⊤ η) {δ s : ℝ}
    (hδ : 0 < δ) (hs : s < 1) (hη0 : EqOn η (fun _ => 1) (Iio δ)) (hη1 : EqOn η (fun _ => 0) (Ioi s))
    (n : ℕ) :
    EqOn (iteratedDeriv (n+1) (fun t : ℝ => (t:ℂ) ^ n / (n.factorial : ℂ) * η t)) (fun _ => 0) (Iio δ) ∧
    ∀ w : ℂ, 0 < w.im →
      iteratedDeriv (n+1) (fun z => ∫ t in (0:ℝ)..1, f (z + (t:ℂ) * I) * ((t:ℂ) ^ n / (n.factorial : ℂ) * η t)) w =
        I ^ (n+1) * (f w + ∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) *
          iteratedDeriv (n+1) (fun t : ℝ => (t:ℂ) ^ n / (n.factorial : ℂ) * η t) t) := by
  obtain ⟨hd, h1, h0, hn, hR⟩ := C4R4m2c.weight_facts hη hδ hs hη0 hη1 n
  refine ⟨hR, fun w hw => ?_⟩
  have := iter_ibp_top (ψs := fun k => iteratedDeriv k (fun t : ℝ => (t:ℂ) ^ n / (n.factorial : ℂ) * η t))
    hf hd h1 n h0 hn hw
  simpa [iteratedDeriv_zero] using this

end C4R4m2

#print axioms C4R4m2.step2_closed
-- rerun after infra fault (run 51792775206)
