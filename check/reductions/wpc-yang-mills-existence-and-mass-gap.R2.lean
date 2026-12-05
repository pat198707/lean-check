import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-!
# R2-v2 (not submitted): Yang–Mills existence and mass gap in four hypotheses

The owner's five parts map onto the four allowed hypotheses as follows (5 Dec 2026):

* old H1 (`IsSimple → 1 ≤ n`): proved inline as the lemma `simple_one_le_n`, so it is not a hypothesis.
* `H1` := owner's H2a, existence. Every simple gauge group has a regular Wilson family, an ordered
  continuum limit and a hierarchy with `Properties`, curvature field content and a stress tensor.
  It also has a nonzero trace vector `φ_trace(f) Ω`, which is normalisable because it lies in the Hilbert space.
* `H2` := owner's H2b, uniform clustering in Euclidean time. It holds for every hierarchy built from a
  regular Wilson family. There is one common rate `m > 0`. Correlations are only ever **smeared**,
  against continuous, compactly supported test functions:
  - `f` is supported in strictly time-ordered negative-time configurations;
  - `h` is supported in strictly time-ordered positive-time configurations.
  After the shift by `r ≥ 0`, the joint configuration is strictly time-ordered. So no correlation is ever
  evaluated at coinciding points (this fixes Session 1 finding 1). The constant `K` may depend on the
  labels and on `f` and `h` (the "vector").
* `H3` := spectral-measure form. Clustering at rate `m` implies that every diagonal spectral measure,
  pushed forward by `time`, gives zero mass to `(0, m)`.
* `H4` := unique vacuum plus a nonzero trace vector. Under `Properties` (whose `W0` contains uniqueness of
  the vacuum), a nonzero trace vector has spectral mass at some finite positive energy.

The pure lemmas `projection_eq_zero_of_diagonal` and `projection_ne_zero_of_diagonal` turn the
spectral-measure statements into the projection statements of `PositiveFiniteMassGap`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set

lemma simple_one_le_n (g : GaugeGroup) (hg : g.IsSimple) : 1 ≤ g.n := by
  obtain ⟨⟨X, _, Y, _, hXY⟩, _⟩ := hg
  by_contra h
  have h0 : g.n = 0 := by omega
  apply hXY
  have key : ∀ (m : ℕ), m = 0 → ∀ X Y : Matrix (Fin (m+1)) (Fin (m+1)) ℂ,
      X * Y - Y * X = 0 := by
    intro m hm
    subst hm
    intro X Y
    ext i j
    obtain rfl : i = 0 := Fin.ext (by omega)
    obtain rfl : j = 0 := Fin.ext (by omega)
    simp [Matrix.mul_apply, mul_comm]
  exact key g.n h0 X Y

lemma time_continuous : Continuous time :=
  PiLp.continuous_apply 2 _ timeAxis

lemma energySet_eq (c : ℝ) : {p : Spacetime | 0 < time p ∧ time p < c} = time ⁻¹' Ioo 0 c := rfl

lemma energySet_measurable (c : ℝ) : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < c} := by
  rw [energySet_eq]; exact time_continuous.measurable measurableSet_Ioo

lemma projection_eq_zero_of_diagonal {H : HilbertSpace} (E : EnergyMomentumMeasure H) (c : ℝ)
    (h : ∀ ψ : H.carrier, (E.diagonal ψ).map time (Ioo 0 c) = 0) :
    E.projection {p | 0 < time p ∧ time p < c} = 0 := by
  have hS := energySet_measurable c
  set P := E.projection {p : Spacetime | 0 < time p ∧ time p < c} with hPdef
  have hidem : P.comp P = P := by rw [hPdef, E.intersection hS hS, Set.inter_self]
  have hadj : P.adjoint = P := E.selfAdjoint hS
  ext ψ
  have hmass : E.diagonal ψ {p : Spacetime | 0 < time p ∧ time p < c} = 0 := by
    have := h ψ
    rwa [Measure.map_apply time_continuous.measurable measurableSet_Ioo, ← energySet_eq] at this
  have hin : inner ℂ ψ (P ψ) = 0 := by
    rw [hPdef, ← E.diagonalIdentity hS ψ]
    simp [Measure.real, hmass]
  have hsq : inner ℂ (P ψ) (P ψ) = (0 : ℂ) := by
    calc inner ℂ (P ψ) (P ψ) = inner ℂ ψ (P.adjoint (P ψ)) :=
          (ContinuousLinearMap.adjoint_inner_right P ψ (P ψ)).symm
      _ = inner ℂ ψ ((P.comp P) ψ) := by rw [hadj]; rfl
      _ = inner ℂ ψ (P ψ) := by rw [hidem]
      _ = 0 := hin
  simpa using inner_self_eq_zero.mp hsq

lemma projection_ne_zero_of_diagonal {H : HilbertSpace} (E : EnergyMomentumMeasure H) (c : ℝ)
    (ψ : H.carrier) (h : (E.diagonal ψ).map time (Ioo 0 c) ≠ 0) :
    E.projection {p | 0 < time p ∧ time p < c} ≠ 0 := by
  intro hP
  apply h
  have hS := energySet_measurable c
  rw [Measure.map_apply time_continuous.measurable measurableSet_Ioo, ← energySet_eq]
  have hid := E.diagonalIdentity hS ψ
  rw [hP] at hid
  simp only [ContinuousLinearMap.zero_apply, inner_zero_right, Complex.ofReal_eq_zero] at hid
  rw [Measure.real] at hid
  exact ((ENNReal.toReal_eq_zero_iff _).mp hid).resolve_right (measure_ne_top _ _)

/-- Owner's H2a: existence, with a nonzero (hence normalisable, nonzero) trace vector. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧
      ∃ f : YangMills.TestFunction,
        (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 ≠ 0

/-- Owner's H2b: uniform smeared clustering in Euclidean time, one rate `m`, constant depending on the vector. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : WilsonFamily g, WilsonRegularity C →
  ∀ order : ℕ → ℕ, StrictMono order → ∀ T : Hierarchy C, T.Properties order →
    ∃ m : ℝ, 0 < m ∧
    ∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag) (f : Points n → ℂ) (h : Points k → ℂ),
      Continuous f → HasCompactSupport f →
      tsupport f ⊆ {x | StrictMono (fun i => time (x i)) ∧ ∀ i, time (x i) < 0} →
      Continuous h → HasCompactSupport h →
      tsupport h ⊆ {y | StrictMono (fun i => time (y i)) ∧ ∀ i, 0 < time (y i)} →
      ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
        ‖(∫ x : Points n, ∫ y : Points k,
            T.correlation (some T.selected) (Fin.append a b)
              (WithLp.toLp 2 (Fin.append x.ofLp
                (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) * f x * h y) -
          (∫ x : Points n, T.correlation (some T.selected) a x * f x) *
          (∫ y : Points k, T.correlation (some T.selected) b y * h y)‖ ≤
          K * Real.exp (-m * r)

/-- Spectral-measure form: smeared clustering at rate `m` empties `(0, m)` in every diagonal measure. -/
def H3 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order → ∀ m : ℝ, 0 < m →
    (∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag) (f : Points n → ℂ) (h : Points k → ℂ),
      Continuous f → HasCompactSupport f →
      tsupport f ⊆ {x | StrictMono (fun i => time (x i)) ∧ ∀ i, time (x i) < 0} →
      Continuous h → HasCompactSupport h →
      tsupport h ⊆ {y | StrictMono (fun i => time (y i)) ∧ ∀ i, 0 < time (y i)} →
      ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r →
        ‖(∫ x : Points n, ∫ y : Points k,
            T.correlation (some T.selected) (Fin.append a b)
              (WithLp.toLp 2 (Fin.append x.ofLp
                (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) * f x * h y) -
          (∫ x : Points n, T.correlation (some T.selected) a x * f x) *
          (∫ y : Points k, T.correlation (some T.selected) b y * h y)‖ ≤
          K * Real.exp (-m * r)) →
    ∀ ψ : T.H.carrier, (T.theory.energyMomentum.diagonal ψ).map time (Ioo 0 m) = 0

/-- Unique vacuum (in `Properties`, via `W0`) and a nonzero trace vector give finite positive energy. -/
def H4 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order → ∀ f : YangMills.TestFunction,
    (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 ≠ 0 →
    ∃ cutoff : ℝ, 0 < cutoff ∧
      (T.theory.energyMomentum.diagonal
        (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1).map time
          (Ioo 0 cutoff) ≠ 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  intro h1 h2 h3 h4 g hg
  obtain ⟨C, hC, order, ho, T, hP, hCur, hS, f, hf⟩ := h1 g hg
  obtain ⟨m, hm, hcl⟩ := h2 g hg C hC order ho T hP
  have hgap := h3 g C order T hP m hm hcl
  obtain ⟨c, hc, hne⟩ := h4 g C order T hP f hf
  exact ⟨C, hC, order, ho, T, hP, hCur, hS, m, c, hm, hc,
    projection_eq_zero_of_diagonal _ m hgap, projection_ne_zero_of_diagonal _ c _ hne⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R2
