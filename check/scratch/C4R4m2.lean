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
  field_simp <;> ring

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
  have hψ : ∀ t, HasDerivAt (fun s : ℝ => (s:ℂ) ^ (m+1) / ((m+1).factorial : ℂ) * η s)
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

end C4R4m2

#print axioms C4R4m2.ibp_shift
#print axioms C4R4m2.primitive_hasDerivAt_ibp
#print axioms C4R4m2.step_succ
