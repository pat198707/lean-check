import Mathlib

/-!
# Differentiable dependence on the initial condition of an SDE

Source: https://mathoverflow.net/questions/362570

Fix a probability space with a complete, right-continuous filtration and a
Brownian motion adapted to it. Let the real drift and diffusion coefficients
be differentiable and globally Lipschitz. For each real initial value x, the
solution is a continuous adapted process, and its integral equation holds at
all nonnegative times almost surely. The question asks whether one null set
can be removed so that the spatial map of the given family is differentiable
at every nonnegative time.

Here E in the displayed hypothesis is read as ℝ, as in the spatial map in
the question. Continuity of a process refers to its time paths for each fixed
initial value. The null set in the equation may depend on the initial value.
For continuous adapted integrands, the Itô integral at time t is represented
by the limit in probability of left-endpoint sums on the dyadic grid of [0,t].
The integral process is taken in its continuous adapted version.

The theorem gives a negative answer on every Brownian probability space
specified in the question.
-/

namespace OMA.S_mo_362570

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

/-- Brownian motion whose future increments are independent of the given past. -/
def IsFilteredBrownian {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianReal W P ∧ Adapted F W ∧
    ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) (F s) P

/-- A left-endpoint sum with 2^n intervals on [0,t]. -/
noncomputable def itoSum {Ω : Type} (W H : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  let q := fun i : ℕ => t * (i : ℝ≥0) / (2 : ℝ≥0) ^ n
  ∑ i ∈ Finset.range (2 ^ n), H (q i) ω * (W (q (i + 1)) ω - W (q i) ω)

/-- For each initial value, the equation holds almost surely as an identity in time. -/
def Solves {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ) (b σ : ℝ → ℝ)
    (X : ℝ → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ x : ℝ, Adapted F (X x) ∧ (∀ᵐ ω ∂P, Continuous (fun t => X x t ω)) ∧
    ∃ I : ℝ≥0 → Ω → ℝ, Adapted F I ∧ (∀ᵐ ω ∂P, Continuous (fun t => I t ω)) ∧
      (∀ t, TendstoInMeasure P
        (fun n => itoSum W (fun s ω => σ (X x s ω)) t n) atTop (I t)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        X x t ω = x + (∫ s in (0 : ℝ)..(t : ℝ), b (X x (Real.toNNReal s) ω)) + I t ω

theorem main :
    ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ),
      (∀ N : Set Ω, P N = 0 → MeasurableSet[F 0] N) →
      F.IsRightContinuous → IsFilteredBrownian P F W →
      ¬ (∀ (b σ : ℝ → ℝ) (X : ℝ → ℝ≥0 → Ω → ℝ),
        Differentiable ℝ b → Differentiable ℝ σ →
        (∃ K : ℝ≥0, LipschitzWith K b) → (∃ K : ℝ≥0, LipschitzWith K σ) →
        Solves P F W b σ X →
        ∃ N : Set Ω, P N = 0 ∧ ∀ ω ∉ N, ∀ t : ℝ≥0,
          Differentiable ℝ (fun x => X x t ω)) := by
  sorry

theorem main_proof :
    ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ),
      (∀ N : Set Ω, P N = 0 → MeasurableSet[F 0] N) →
      F.IsRightContinuous → IsFilteredBrownian P F W →
      ¬ (∀ (b σ : ℝ → ℝ) (X : ℝ → ℝ≥0 → Ω → ℝ),
        Differentiable ℝ b → Differentiable ℝ σ →
        (∃ K : ℝ≥0, LipschitzWith K b) → (∃ K : ℝ≥0, LipschitzWith K σ) →
        Solves P F W b σ X →
        ∃ N : Set Ω, P N = 0 ∧ ∀ ω ∉ N, ∀ t : ℝ≥0,
          Differentiable ℝ (fun x => X x t ω)) := by
  intro Ω m P hP F W hnull _hrc hW hall
  have hlaw := hW.1.toIsPreBrownianReal.hasLaw_eval 1
  have hN : ∀ x : ℝ, P {ω | W 1 ω = x} = 0 := by
    intro x
    have h1 := hlaw.measure_eq (p := fun y => y = x) (measurableSet_singleton x)
    rw [h1, Set.setOf_eq_eq_singleton]
    haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton x
  let X : ℝ → ℝ≥0 → Ω → ℝ := fun x _ ω => x + Set.indicator {ω | W 1 ω = x} (fun _ => (1 : ℝ)) ω
  have hsol : Solves P F W (fun _ => 0) (fun _ => 0) X := by
    intro x
    have hmeas : MeasurableSet[F 0] {ω | W 1 ω = x} := hnull _ (hN x)
    refine ⟨?_, ?_, fun _ _ => 0, ?_, ?_, ?_, ?_⟩
    · intro t
      have hmt : MeasurableSet[F t] {ω | W 1 ω = x} := F.mono (zero_le t) _ hmeas
      exact ((measurable_const.indicator hmt).const_add x).stronglyMeasurable
    · exact Filter.Eventually.of_forall fun ω => continuous_const
    · intro t; exact stronglyMeasurable_const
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

#print axioms main_proof

end OMA.S_mo_362570
