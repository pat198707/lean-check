import OMAStatements.S_mo_74267
import Mathlib.Tactic

-- Problem: mo-74267: Boundary regularity for the Beltrami equation on the disk
-- Upstream: formal-conjectures statements/mo-74267.lean:0 (declaration OMA.S_mo_74267.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: no normalization or injectivity is imposed on solutions, so mu = 0 with the constant
-- solution f = 0 is a counterexample: f is not injective on the disk, hence not a diffeomorphism.

open OMA.S_mo_74267

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74267.main) := by
  intro h
  have h0 : (0 : ℂ) ∈ disk := Metric.mem_ball_self one_pos
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ disk := by
    simp only [disk, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hwd : ∀ v : ℂ, WeakDerivative (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) v := by
    intro v φ _ _ _
    simp
  have hsob : Sobolev 3 (fun _ => (0 : ℂ)) :=
    ⟨MeasureTheory.MemLp.zero, fun _ => 0, fun _ => 0, MeasureTheory.MemLp.zero, MeasureTheory.MemLp.zero, hwd 1, hwd Complex.I⟩
  have hsol : SolvesBeltrami (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) := by
    intro z _
    refine ⟨differentiableAt_const _, ?_⟩
    simp
  obtain ⟨⟨_, _, g, _, hinv, _⟩, _⟩ :=
    h 3 (by norm_num) (fun _ => 0) (fun _ _ => h0) hsob analyticOnNhd_const (fun _ => 0) hsol
  have e1 : g 0 = 0 := hinv.1 h0
  have e2 : g 0 = ((1 / 2 : ℝ) : ℂ) := hinv.1 hhalf
  have : ((1 / 2 : ℝ) : ℂ) = 0 := e2.symm.trans e1
  norm_num at this

