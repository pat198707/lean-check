import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-!
# R2.H2.R1 (Q9, Session 36, 6 Dec 2026). SCRATCH, NOT SUBMITTED, never submit.

Target: `H2` of R2-v2 / R12 (~/oma/work/ym/bc3/s35/R12-s35-check25-accepted.lean.txt, lines 205-222),
restated VERBATIM as the conclusion of `main` (it lives in no importable module, and the lint forbids extra defs).

* `H1` (= the queue's `H2extra`): for EVERY hierarchy with `Properties`, every arity `n` and labels `v`,
  (i) `s ↦ T.continuation v z s` is measurable for each complex-time point `z`, and
  (ii) a locally uniform temperate bound near the real boundary: for every radius `R` there are `K, N` with
  `‖continuation v z s‖ ≤ K δ^(-N)` whenever `|z i| ≤ R`, `|s i| ≤ R` and the imaginary times are
  `δ`-separated in increasing order (`0 < δ ≤ 1`). This is the Q8 bound (G), for all n.
  (For n ≤ 1 the separation premise is vacuous, so (ii) says: locally bounded.)
* `H2` := the analytic step: `Properties` + that bound for the same `T` + smeared clustering at rate `m`
  ⇒ the diagonal spectral measures, pushed forward by `time`, give no mass to `(0, m)`.
  This is R12's `H2` with the bound as one extra premise. Proving it needs: boundary-value
  uniqueness for all n (Q7: n = 1 done; Q8: n = 2 modulo rectangle primitives, tensor density in C^k_c,
  Schwarz reflection; n ≥ 3 open), the Wightman continuation via a vector Laplace transform,
  density of Euclidean vectors, and the tensor-test approximation (Session 6 steps 1, 3, 4).
-/

namespace OMA.R_wpc_yang_mills_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set

/-- `H2extra`: measurability in space + locally uniform temperate growth of `continuation`. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order →
    ∀ (n : ℕ) (v : Fin n → T.Tag),
        (∀ z : Fin n → ℂ, Measurable (fun s : OPESpacePoints n => T.continuation v z s)) ∧
        ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
          (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
          ∀ s : OPESpacePoints n, (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N)

/-- The analytic step: R12's `H2` under the extra growth/measurability premise for the same `T`. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order →
    (∀ (n : ℕ) (v : Fin n → T.Tag),
        (∀ z : Fin n → ℂ, Measurable (fun s : OPESpacePoints n => T.continuation v z s)) ∧
        ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
          (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
          ∀ s : OPESpacePoints n, (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) →
    ∀ m : ℝ, 0 < m →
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

theorem main : H1 → H2 →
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
    ∀ ψ : T.H.carrier, (T.theory.energyMomentum.diagonal ψ).map time (Ioo 0 m) = 0 := by
  intro h1 h2 g C order T hP m hm hcl
  exact h2 g C order T hP (h1 g C order T hP) m hm hcl

end OMA.R_wpc_yang_mills_H2_R1
