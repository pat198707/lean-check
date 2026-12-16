import OMAStatements.S_mo_362570
import Mathlib.Tactic

-- Problem: mo-362570: Differentiable dependence on the initial condition of an SDE
-- Upstream: formal-conjectures statements/mo-362570.lean:0 (declaration OMA.S_mo_362570.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: take b = sigma = 0 and X x t w = x + 1[W 1 w = x]. Each set {W 1 = x} is null (W 1 is
-- Gaussian with variance 1, so it has no atoms), hence F 0-measurable by completeness, and X x solves
-- the equation outside it. But for every w the map x -> X x 0 w jumps by 1 at x = W 1 w, so it is
-- not even continuous there: no single null set can be removed.
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_362570
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_362570.main := by
  intro Ω m P hP F W hnull _hrc hW hall
  have hlaw := hW.1.toIsPreBrownianReal.hasLaw_eval 1
  have hN : ∀ x : ℝ, P {ω | W 1 ω = x} = 0 := by
    intro x
    have h1 := hlaw.measure_eq (p := fun y => y = x) (measurableSet_singleton x)
    rw [h1, Set.ofPred_eq_eq_singleton]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton x
  let X : ℝ → ℝ≥0 → Ω → ℝ := fun x _ ω => x + Set.indicator {ω | W 1 ω = x} (fun _ => (1 : ℝ)) ω
  have hsol : Solves P F W (fun _ => 0) (fun _ => 0) X := by
    intro x
    have hmeas : MeasurableSet[F 0] {ω | W 1 ω = x} := hnull _ (hN x)
    refine ⟨?_, ?_, fun _ _ => 0, ?_, ?_, ?_, ?_⟩
    · intro t
      have hmt : MeasurableSet[F t] {ω | W 1 ω = x} := F.mono (by simp) _ hmeas
      exact (measurable_const.indicator hmt).const_add x
    · exact Filter.Eventually.of_forall fun ω => continuous_const
    · intro t; exact measurable_const
    · exact Filter.Eventually.of_forall fun ω => continuous_const
    · intro t ε hε
      simp [itoSum, hε.ne']
    · have hae : ∀ᵐ ω ∂P, ω ∉ {ω | W 1 ω = x} := measure_eq_zero_iff_ae_notMem.mp (hN x)
      filter_upwards [hae] with ω hω t
      have hω' : ¬ W 1 ω = x := hω
      simp [X, Set.indicator_apply, hω']
  obtain ⟨N, hN0, hgood⟩ := hall (fun _ => 0) (fun _ => 0) X (differentiable_const 0)
    (differentiable_const 0) ⟨0, LipschitzWith.const 0⟩ ⟨0, LipschitzWith.const 0⟩ hsol
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ N := by
    by_contra h
    push_neg at h
    have hU : N = Set.univ := Set.eq_univ_of_forall h
    rw [hU, measure_univ] at hN0
    exact one_ne_zero hN0
  have hd := hgood ω hω 0
  have hgc : Continuous (fun x => X x 0 ω - x) := hd.continuous.sub continuous_id
  have hg1 : X (W 1 ω) 0 ω - W 1 ω = 1 := by simp [X, Set.indicator_apply]
  have hg0 : ∀ x, W 1 ω ≠ x → X x 0 ω - x = 0 := by
    intro x hx
    simp [X, Set.indicator_apply, hx]
  have hu : Filter.Tendsto (fun n : ℕ => W 1 ω + 1 / ((n : ℝ) + 1)) Filter.atTop
      (nhds (W 1 ω)) := by
    simpa using (tendsto_const_nhds (x := W 1 ω)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hc := (hgc.tendsto (W 1 ω)).comp hu
  have hfun : ((fun x => X x 0 ω - x) ∘ fun n : ℕ => W 1 ω + 1 / ((n : ℝ) + 1)) =
      fun _ => (0 : ℝ) := by
    funext n
    apply hg0
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    intro h
    linarith
  rw [hfun, hg1] at hc
  exact one_ne_zero (tendsto_nhds_unique hc tendsto_const_nhds)

