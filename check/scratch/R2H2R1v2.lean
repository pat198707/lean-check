import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-!
# R2.H2.R1-v2 (Q9b, Session 44, 6 Dec 2026). SCRATCH, NOT SUBMITTED, never submit.
Replaces ~/oma/work/ym/bc3/R2.H2.R1.lean (Q9) as the CANDIDATE; Q9's file stays unchanged.

Target: `H2` of R2-v2 / R12, restated VERBATIM as the conclusion of `main`.

* `H1` = (A), temperate growth of `continuation` near the real edge of the ordered tube, in the WEAKEST form
  that still feeds the standard boundary-value argument: for every hierarchy with `Properties`, every `n`, `v`:
  (i) `s ↦ continuation v z s` measurable for each `z` with strictly increasing imaginary times
      (the Q10 fix: off the tube `Properties` does not constrain `continuation`);
  (ii) for every `R` there are `K, N` such that for `0 < δ ≤ 1`, `|z i| ≤ R`, imaginary times `δ`-separated
      in increasing order, `s ↦ continuation v z s` is integrable on the box `{s | ∀ i, ‖s i‖ ≤ R}` and its L1 norm
      there is `≤ K δ^(-N)`.  (IntegrableOn is explicit, so the junk value 0 of a non-integrable Bochner integral
      cannot satisfy (ii) for free.)
  This is WEAKER than Q9's pointwise bound: lemma `q9b_pointwise_imp_L1` (lint copy, compiled) proves Q9 ⇒ (A).
  Why L1 suffices for (B) on paper: (i) + holomorphy in z (`analytic`) make the integrand Carathéodory, hence
  jointly measurable; smearing in s against a bounded test gives a holomorphic function of z on the tube
  (Morera + Fubini, using the local L1 bound) with temperate growth K‖φ‖∞ δ^(-N), which is exactly what the
  Q7/Q8 one-variable boundary-value uniqueness steps consume.
* Q6b (Session 43): (A) is NOT derivable from Converges / OperatorProductExpansion / Reconstructed, so it stays a
  hypothesis.  It is OPEN: for a genuine Wightman theory it follows from temperedness (paper), but linking
  `continuation` to the Wightman continuation is exactly the boundary-value-uniqueness gap.
* STRONGEST alternative (comment only, not chosen): "(A') for z in orderedTube n, continuation v z s equals the
  Fourier-Laplace (Wightman) continuation of T.theory's n-point vacuumExpectation".  The statement has no def for
  the Wightman continuation and the lint forbids new defs, so (A') would need the Laplace transform spelled out
  inline, and it makes (B) almost trivial while making (A') essentially the whole of H2 (BV-U + continuation).
  Chosen: (A) (weakest, no new objects, and (B) keeps the genuine analytic content).
* `H2` = (B): `Properties` + (A) for the same `T` + smeared clustering at rate m ⇒ no spectral mass in (0, m).
-/

namespace OMA.R_wpc_yang_mills_H2_R1_v2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set

/-- (A): measurability in space on the tube + locally uniform local-L1 temperate growth of `continuation`. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order →
    ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → YangMills.Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N)

/-- (B): the analytic step, R12's `H2` under (A) for the same `T`. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order →
    (∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → YangMills.Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) →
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
    T.Properties order →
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
      ∀ ψ : T.H.carrier, (T.theory.energyMomentum.diagonal ψ).map time (Ioo 0 m) = 0 := by
  intro h1 h2 g C order T hP m hm hcl
  exact h2 g C order T hP (h1 g C order T hP) m hm hcl

end OMA.R_wpc_yang_mills_H2_R1_v2
