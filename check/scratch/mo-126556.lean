import Mathlib

/-!
# Lyapunov exponents for PDEs

Source: https://mathoverflow.net/questions/126556

The question asks how to define and calculate Lyapunov exponents for PDEs, and whether
there are nonlinear PDEs for which they can be computed analytically. This statement
answers the existence question and gives an analytic calculation by linearizing at an
equilibrium and taking the long-time logarithmic growth rate in the spatial sup norm.

Consider the scalar transport equation on the real line
`∂ₜ u + ∂ₓ u = u log u` with positive solution values. For each differentiable positive
initial profile `f`, its unique positive differentiable solution is
`u(t,x) = exp (exp t * log (f (x - t)))`. The constant solution `u = 1` is an
equilibrium, and the derivative of the reaction term there is `1`. The variational
equation is therefore `∂ₜ w + ∂ₓ w = w`. For every bounded, nonzero differentiable
initial perturbation `v`, its solution is `w(t,x) = exp t * v (x - t)`.
This is also the infinitesimal variation of the nonlinear solutions with initial
profiles `exp (ε * v)` at `ε = 0). Translation preserves the sup norm and hence
`‖w(t)‖∞ = exp t * ‖v‖∞`. The Lyapunov exponent at this equilibrium is `1` in
every such direction, with the time limit taken at positive infinity.
-/

namespace OMA.S_mo_126556

/-- The reaction term, used only at positive solution values. -/
noncomputable def reaction (u : ℝ) : ℝ := u * Real.log u

/-- For a differentiable function of time and space, its derivative in direction
`(1, 1)` is the sum of the time and space derivatives. -/
def SolvesTransport (g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  Differentiable ℝ (Function.uncurry u) ∧
    ∀ t x : ℝ, fderiv ℝ (Function.uncurry u) (t, x) (1, 1) = g (u t x)

/-- The solution formula for positive initial profiles. -/
noncomputable def evolution (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (Real.exp t * Real.log (f (x - t)))

/-- The solution formula for perturbations at the equilibrium. -/
noncomputable def tangentEvolution (v : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp t * v (x - t)

/-- Boundedness and the spatial sup norm for real-valued profiles. -/
def BoundedProfile (v : ℝ → ℝ) : Prop :=
  BddAbove (Set.range (fun x => |v x|))

noncomputable def supNorm (v : ℝ → ℝ) : ℝ :=
  sSup (Set.range (fun x => |v x|))

/-- The exponent is the limiting logarithmic growth rate of a bounded,
nonzero infinitesimal perturbation, measured in the spatial sup norm. -/
def HasLyapunovExponent (w : ℝ → ℝ → ℝ) (exponent : ℝ) : Prop :=
  (∀ t, BoundedProfile (w t) ∧ 0 < supNorm (w t)) ∧
    Filter.Tendsto (fun t => Real.log (supNorm (w t) / supNorm (w 0)) / t)
      Filter.atTop (nhds exponent)

theorem main :
    reaction 2 ≠ reaction 1 + reaction 1 ∧
    SolvesTransport reaction (fun _ _ => 1) ∧
    HasDerivAt reaction 1 1 ∧
    (∀ f : ℝ → ℝ, Differentiable ℝ f → (∀ x, 0 < f x) →
      ∀ u : ℝ → ℝ → ℝ,
        (SolvesTransport reaction u ∧ (∀ t x, 0 < u t x) ∧ u 0 = f) ↔
          u = evolution f) ∧
    (∀ v : ℝ → ℝ, Differentiable ℝ v → ∀ w : ℝ → ℝ → ℝ,
      (SolvesTransport (fun z => deriv reaction 1 * z) w ∧ w 0 = v) ↔
        w = tangentEvolution v) ∧
    (∀ (v : ℝ → ℝ) (t x : ℝ),
      HasDerivAt (fun ε => evolution (fun y => Real.exp (ε * v y)) t x)
        (tangentEvolution v t x) 0) ∧
    (∀ v : ℝ → ℝ, Differentiable ℝ v → BoundedProfile v → v ≠ 0 →
      (∀ t, supNorm (tangentEvolution v t) = Real.exp t * supNorm v) ∧
        HasLyapunovExponent (tangentEvolution v) 1) := by
  sorry


theorem ode_exp_aux (h : ℝ → ℝ) (hd : ∀ s, HasDerivAt h (h s) s) (t : ℝ) :
    h t = Real.exp t * h 0 := by
  have hg : ∀ s, HasDerivAt (fun s => Real.exp (-s) * h s) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-s)) s := by
      have := ((hasDerivAt_id s).neg).exp
      simpa using this
    have h2 := h1.mul (hd s)
    exact h2.congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  simp only [neg_zero, Real.exp_zero, one_mul] at hc
  rw [← hc, ← mul_assoc, ← Real.exp_add]
  simp

theorem char_aux (U : ℝ × ℝ → ℝ) (hU : Differentiable ℝ U) (c s : ℝ) :
    HasDerivAt (fun s => U (s, c + s)) (fderiv ℝ U (s, c + s) (1, 1)) s := by
  have hγ : HasDerivAt (fun s : ℝ => (s, c + s)) ((1 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_id s).prodMk ((hasDerivAt_id s).const_add c)
  exact (hU (s, c + s)).hasFDerivAt.comp_hasDerivAt s hγ

theorem main_proof : type_of% @main := by
  have hR : HasDerivAt reaction 1 1 := by
    show HasDerivAt (fun u => u * Real.log u) 1 1
    have := (hasDerivAt_id' (1:ℝ)).mul (Real.hasDerivAt_log one_ne_zero)
    exact this.congr_deriv (by simp)
  refine ⟨?_, ?_, hR, ?_, ?_, ?_, ?_⟩
  · simp only [reaction, Real.log_one, mul_zero, add_zero]
    exact mul_ne_zero two_ne_zero (Real.log_pos one_lt_two).ne'
  · have hc : Function.uncurry (fun (_ : ℝ) (_ : ℝ) => (1:ℝ)) = fun _ => 1 := rfl
    refine ⟨?_, fun t x => ?_⟩
    · rw [hc]; exact differentiable_const _
    · rw [hc]; simp [reaction]
  · intro f hf hfpos u
    constructor
    · rintro ⟨⟨hd, hsol⟩, hpos, h0⟩
      funext t x
      have hφ : ∀ s, HasDerivAt (fun s => Real.log (u s (x - t + s)))
          (Real.log (u s (x - t + s))) s := by
        intro s
        have h1 : HasDerivAt (fun s => u s (x - t + s)) (reaction (u s (x - t + s))) s := by
          have := char_aux (Function.uncurry u) hd (x - t) s
          rw [hsol] at this
          exact this
        have hne := (hpos s (x - t + s)).ne'
        convert h1.log hne using 1
        simp only [reaction]
        field_simp
      have := ode_exp_aux _ hφ t
      simp only [sub_add_cancel, add_zero] at this
      rw [h0] at this
      unfold evolution
      rw [← this, Real.exp_log (hpos t x)]
    · rintro rfl
      have hdiff : Differentiable ℝ (Function.uncurry (evolution f)) := by
        show Differentiable ℝ
          (fun p : ℝ × ℝ => Real.exp (Real.exp p.1 * Real.log (f (p.2 - p.1))))
        exact Differentiable.exp (Differentiable.mul (Differentiable.exp differentiable_fst)
          (Differentiable.log (hf.comp (differentiable_snd.sub differentiable_fst))
            (fun p => (hfpos _).ne')))
      refine ⟨⟨hdiff, fun t x => ?_⟩, fun t x => Real.exp_pos _, ?_⟩
      · have h1 := char_aux _ hdiff (x - t) t
        rw [sub_add_cancel] at h1
        have h2 := ((Real.hasDerivAt_exp t).mul_const (Real.log (f (x - t)))).exp
        have h3 : HasDerivAt (fun s => Function.uncurry (evolution f) (s, x - t + s)) _ t :=
          h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
            simp [evolution, Function.uncurry])
        rw [h1.unique h3]
        simp [reaction, evolution, Real.log_exp]
      · funext x
        simp [evolution, Real.exp_log (hfpos x)]
  · intro v hv w
    have hd1 : deriv reaction 1 = 1 := hR.deriv
    simp only [hd1, one_mul]
    constructor
    · rintro ⟨⟨hd, hsol⟩, h0⟩
      funext t x
      have hφ : ∀ s, HasDerivAt (fun s => w s (x - t + s)) (w s (x - t + s)) s := by
        intro s
        have := char_aux (Function.uncurry w) hd (x - t) s
        rw [hsol] at this
        exact this
      have := ode_exp_aux _ hφ t
      simp only [sub_add_cancel, add_zero] at this
      rw [this, h0]
      rfl
    · rintro rfl
      have hdiff : Differentiable ℝ (Function.uncurry (tangentEvolution v)) := by
        show Differentiable ℝ (fun p : ℝ × ℝ => Real.exp p.1 * v (p.2 - p.1))
        exact Differentiable.mul (Differentiable.exp differentiable_fst)
          (hv.comp (differentiable_snd.sub differentiable_fst))
      refine ⟨⟨hdiff, fun t x => ?_⟩, ?_⟩
      · have h1 := char_aux _ hdiff (x - t) t
        rw [sub_add_cancel] at h1
        have h2 := (Real.hasDerivAt_exp t).mul_const (v (x - t))
        have h3 : HasDerivAt
            (fun s => Function.uncurry (tangentEvolution v) (s, x - t + s)) _ t :=
          h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
            simp [tangentEvolution, Function.uncurry])
        rw [h1.unique h3]
        simp [tangentEvolution]
      · funext x
        simp [tangentEvolution]
  · intro v t x
    have h2 := (((hasDerivAt_id (0:ℝ)).mul_const (v (x - t))).const_mul (Real.exp t)).exp
    have h3 : HasDerivAt (fun ε => evolution (fun y => Real.exp (ε * v y)) t x) _ 0 :=
      h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => by
        simp [evolution, Real.log_exp])
    convert h3 using 1
    simp [tangentEvolution]
  · intro v hv hb hne
    have hsup : ∀ t, supNorm (tangentEvolution v t) = Real.exp t * supNorm v := by
      intro t
      unfold supNorm tangentEvolution
      have hs : Function.Surjective fun x : ℝ => x - t := fun y => ⟨y + t, by ring⟩
      have hr : Set.range (fun x => |v (x - t)|) = Set.range (fun x => |v x|) :=
        hs.range_comp (fun x => |v x|)
      simp_rw [abs_mul, abs_of_pos (Real.exp_pos t)]
      rw [← hr]
      exact (Real.mul_iSup_of_nonneg (Real.exp_pos t).le _).symm
    have hS : 0 < supNorm v := by
      obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (funext h)
      exact lt_of_lt_of_le (abs_pos.mpr hx) (le_csSup hb ⟨x, rfl⟩)
    refine ⟨hsup, ⟨fun t => ⟨?_, ?_⟩, ?_⟩⟩
    · obtain ⟨M, hM⟩ := hb
      refine ⟨Real.exp t * M, ?_⟩
      rintro _ ⟨x, rfl⟩
      simp only [tangentEvolution, abs_mul, abs_of_pos (Real.exp_pos t)]
      exact mul_le_mul_of_nonneg_left (hM ⟨x - t, rfl⟩) (Real.exp_pos t).le
    · rw [hsup]
      exact mul_pos (Real.exp_pos t) hS
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with t ht
      rw [hsup, hsup, Real.exp_zero, one_mul, mul_div_assoc, div_self hS.ne', mul_one,
        Real.log_exp, div_self ht.ne']

#print axioms main_proof

end OMA.S_mo_126556
