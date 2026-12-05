import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-!
# Exploration skeleton (not submitted): Yang–Mills existence and mass gap in four milestones

* `H1` — a simple gauge group is genuinely matrix-valued (`1 ≤ g.n`): 1×1 matrices commute.
* `H2` — the real open mathematics: a Wilson family with asymptotic-freedom scaling, an ordered
  continuum limit, a reconstructed hierarchy with OS/Wightman reconstruction, OPE, non-freeness,
  curvature field content and a translation stress tensor, whose selected phase additionally has
  uniform exponential clustering in Euclidean time (clustering).
* `H3` — general axiomatic QFT: exponential clustering of the selected Euclidean correlations gives a
  hole `(0, gap)` in the energy spectrum.
* `H4` — general axiomatic QFT: any hierarchy with `Properties` has a non-vacuum state of finite
  positive energy (the spectral projection of some `(0, cutoff)` is nonzero).
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

def H1 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → 1 ≤ g.n

def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧
      -- uniform exponential clustering of the selected phase in Euclidean time
      (∃ m : ℝ, 0 < m ∧ ∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag)
        (x : Points n) (y : Points k), ∃ K : ℝ, ∀ r : ℝ, 1 ≤ r →
          ‖T.correlation (some T.selected) (Fin.append a b)
              (WithLp.toLp 2 (Fin.append x.ofLp
                (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) -
            T.correlation (some T.selected) a x * T.correlation (some T.selected) b y‖ ≤
            K * Real.exp (-m * r))

def H3 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order →
    (∃ m : ℝ, 0 < m ∧ ∀ (n k : ℕ) (a : Fin n → T.Tag) (b : Fin k → T.Tag)
        (x : Points n) (y : Points k), ∃ K : ℝ, ∀ r : ℝ, 1 ≤ r →
          ‖T.correlation (some T.selected) (Fin.append a b)
              (WithLp.toLp 2 (Fin.append x.ofLp
                (fun i => y.ofLp i + EuclideanSpace.single timeAxis r))) -
            T.correlation (some T.selected) a x * T.correlation (some T.selected) b y‖ ≤
            K * Real.exp (-m * r)) →
    ∃ gap : ℝ, 0 < gap ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < gap} = 0

def H4 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order →
    ∃ cutoff : ℝ, 0 < cutoff ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < cutoff} ≠ 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  intro h1 h2 h3 h4 g hg
  obtain ⟨C, hC, order, ho, T, hP, hCur, hS, hCl⟩ := h2 g (h1 g hg) hg
  obtain ⟨gap, hgap, hz⟩ := h3 g C order T hP hCl
  obtain ⟨cut, hcut, hne⟩ := h4 g C order T hP
  exact ⟨C, hC, order, ho, T, hP, hCur, hS, gap, cut, hgap, hcut, hz, hne⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R2
