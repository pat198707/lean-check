import OMAStatements.S_mo_126556
import Mathlib.Tactic

-- Problem: mo-126556: Lyapunov exponents for PDEs
-- Upstream: formal-conjectures statements/mo-126556.lean:0 (declaration OMA.S_mo_126556.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: along each characteristic s -> (s, x - t + s) the chain rule turns the transport equation
-- into the ODE phi' = phi (for log u, resp. for w), so exp(-s) * phi(s) is constant; this gives
-- uniqueness, and the converse is a direct derivative computation. Sup norms scale by exp t
-- (translation preserves the range, Real.mul_iSup_of_nonneg), so the log growth rate is t/t = 1.
open OMA.S_mo_126556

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

theorem OMA.solution : type_of% @OMA.S_mo_126556.main := by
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
