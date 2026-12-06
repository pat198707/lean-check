import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-!
# R2-v2 (not submitted): Yang–Mills existence and mass gap in two hypotheses

The owner's five parts map onto two hypotheses (v1 had four; Q2 fix gave three; Q3 proved old H3):

* old H1 (`IsSimple → 1 ≤ n`): proved inline as the lemma `simple_one_le_n`, so it is not a hypothesis.
* `H1` := owner's H2a ∧ H2b for ONE hierarchy. H2a: every simple gauge group has a regular Wilson family,
  an ordered continuum limit and a hierarchy `T` with `Properties`, curvature field content, a stress tensor
  and a nonzero trace vector `φ_trace(f) Ω`. H2b, for that same `T`: uniform clustering in Euclidean time,
  one common rate `m > 0`, correlations only ever SMEARED against continuous compactly supported tests,
  `f` in strictly time-ordered negative-time configurations, `h` in strictly time-ordered positive-time
  ones, shift `r ≥ 0`, so no coinciding points; `K` may depend on labels, `f`, `h` (the "vector").
  Q2 fix: v1 stated H2b universally over EVERY hierarchy with `Properties`. That is strictly stronger
  than needed and plausibly false, because `Properties` ties only the `none` mixture to the Wilson
  limit, so the `selected` phase is only weakly constrained by the lattice data.
* `H2` := spectral-measure form. Clustering at rate `m` implies that every diagonal spectral measure,
  pushed forward by `time`, gives zero mass to `(0, m)`.
* old `H3` (unique vacuum + nonzero trace vector ⇒ spectral mass at finite positive energy) is now
  PROVED inline (Q3, 5 Dec 2026) as `positive_energy_of_centered`, from W0 (spectral representation,
  positive energy, unique vacuum), W1's normalised vacuum and `TraceTest.centered`. So two hypotheses.

The pure lemmas `projection_eq_zero_of_diagonal` and `projection_ne_zero_of_diagonal` turn the
spectral-measure statements into the projection statements of `PositiveFiniteMassGap`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R12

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

lemma spatial_continuous : Continuous spatial := by
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ _)

lemma forwardCone_measurable : MeasurableSet forwardCone :=
  (isClosed_le spatial_continuous.norm time_continuous).measurableSet

lemma eq_zero_of_cone {p : Spacetime} (hpc : p ∈ forwardCone) (ht : time p ≤ 0) : p = 0 := by
  have hpc' : ‖spatial p‖ ≤ time p := hpc
  have hn : ‖spatial p‖ = 0 := le_antisymm (hpc'.trans ht) (norm_nonneg _)
  have ht0 : time p = 0 := le_antisymm ht (le_trans (norm_nonneg _) hpc')
  have hs0 : spatial p = 0 := norm_eq_zero.mp hn
  have hall : ∀ i : Axis, p i = 0 := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · first
      | exact ht0
      | (simp only [time] at ht0; exact ht0)
      | (simp only [time, timeAxis] at ht0; simpa using ht0)
    · have := congrArg (fun v : Space => v j) hs0
      simpa [spatial] using this
  first
  | (ext i; simpa using hall i)
  | (apply PiLp.ext; intro i; simpa using hall i)

/-- Old H3, proved (Q3): under W0 and a normalised vacuum, a nonzero vector orthogonal to the
vacuum has spectral mass at some finite positive energy. -/
lemma positive_energy_of_centered {H : HilbertSpace} {L : FieldLabels} (θ : WightmanTheory H L)
    (hW : θ.W0) (hΩ : ‖θ.fields.vacuum.1‖ = 1) (ψ : H.carrier)
    (hc : inner ℂ θ.fields.vacuum.1 ψ = 0) (hψ : ψ ≠ 0) :
    ∃ cutoff : ℝ, 0 < cutoff ∧
      (θ.energyMomentum.diagonal ψ).map time (Ioo 0 cutoff) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hpos : ∀ c : ℝ, 0 < c → (θ.energyMomentum.diagonal ψ) (time ⁻¹' Ioo 0 c) = 0 := fun c hc' => by
    rw [← Measure.map_apply time_continuous.measurable measurableSet_Ioo]; exact hcon c hc'
  have hIoi : (θ.energyMomentum.diagonal ψ) (time ⁻¹' Ioi 0) = 0 := by
    have hU : time ⁻¹' Ioi (0:ℝ) = ⋃ n : ℕ, time ⁻¹' Ioo 0 ((n:ℝ) + 1) := by
      ext p
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_Ioo]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_gt (time p)
        exact ⟨n, h, by linarith⟩
      · rintro ⟨n, h, -⟩; exact h
    rw [hU]
    exact measure_iUnion_null fun n => hpos _ (by positivity)
  have hcone : (θ.energyMomentum.diagonal ψ) forwardConeᶜ = 0 := by
    have hid := θ.energyMomentum.diagonalIdentity forwardCone_measurable.compl ψ
    rw [hW.positiveEnergy] at hid
    simp only [ContinuousLinearMap.zero_apply, inner_zero_right, Complex.ofReal_eq_zero] at hid
    rw [Measure.real] at hid
    exact ((ENNReal.toReal_eq_zero_iff _).mp hid).resolve_right (measure_ne_top _ _)
  have hae : ∀ᵐ p ∂(θ.energyMomentum.diagonal ψ), p = 0 := by
    rw [ae_iff]
    refine measure_mono_null ?_ (measure_union_null hcone hIoi)
    intro p hp
    by_contra hq
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_preimage, mem_Ioi, not_lt] at hq
    exact hp (eq_zero_of_cone hq.1 hq.2)
  have hchar : ∀ x, charFun (θ.energyMomentum.diagonal ψ) x = charFun (θ.energyMomentum.diagonal ψ) 0 := by
    intro x
    simp only [charFun_apply]
    apply integral_congr_ae
    filter_upwards [hae] with p hp
    subst hp
    simp
  have hfix : ∀ x, θ.translations.operator x ψ = ψ := by
    intro x
    have hx := hW.spectralRepresentation ψ x
    have h0 := hW.spectralRepresentation ψ 0
    rw [θ.translations.identity] at h0
    have h1 : inner ℂ ψ (θ.translations.operator x ψ) = inner ℂ ψ ψ := by
      rw [← hx, hchar x, h0]; simp
    have h2 : inner ℂ (θ.translations.operator x ψ) (θ.translations.operator x ψ) =
        inner ℂ ψ ψ := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, θ.translations.unitary]
    have h3 : inner ℂ (θ.translations.operator x ψ) ψ = inner ℂ ψ ψ := by
      rw [← inner_conj_symm, h1, inner_conj_symm]
    have h4 : inner ℂ (θ.translations.operator x ψ - ψ) (θ.translations.operator x ψ - ψ) =
        (0 : ℂ) := by
      simp only [inner_sub_left, inner_sub_right]
      rw [h1, h2, h3]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h4)
  obtain ⟨s, hs⟩ := hW.uniqueVacuum ψ hfix
  rw [← hs, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ] at hc
  simp at hc
  exact hψ (by rw [← hs, hc, zero_smul])

/-- Owner's H2a ∧ H2b for ONE hierarchy: existence (with a nonzero trace vector) and, for that same
hierarchy, uniform smeared clustering in Euclidean time with one common rate `m`
(constant `K` may depend on the vector). Existential, not universal: see header (Q2 fix, 5 Dec). -/
def H1 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧
      (∃ f : YangMills.TestFunction,
        (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 ≠ 0) ∧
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
def H2 : Prop :=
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

theorem main : H1 → H2 → type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  intro h1 h2 g hg
  obtain ⟨C, hC, order, ho, T, hP, hCur, hS, ⟨f, hf⟩, m, hm, hcl⟩ := h1 g hg
  have hgap := h2 g C order T hP m hm hcl
  obtain ⟨c, hc, hne⟩ := positive_energy_of_centered T.theory hP.reconstruction.wightman.w0
    hP.reconstruction.wightman.w1.domain.normalizedVacuum _ (hP.nonfree.centered f) hf
  exact ⟨C, hC, order, ho, T, hP, hCur, hS, m, c, hm, hc,
    projection_eq_zero_of_diagonal _ m hgap, projection_ne_zero_of_diagonal _ c _ hne⟩

/-- Session 12 scratch lemma (not part of the reduction): for n = 1 `Reconstructed.boundary` with
height 0 is an exact identity, no limit needed. Fix after check 3: names live in `Hierarchy`. -/
theorem n1_boundary_exact {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 1 → T.Tag) (tests : Fin 1 → TestFunction) :
    (∫ x : Points 1, T.continuation v (fun i => ((time (x.ofLp i) : ℝ) : ℂ))
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) =
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests := by
  have hcs : ∀ (r : ℝ) (x : Points 1), Hierarchy.complexShift r (fun _ => (0 : ℝ)) x =
      fun i => ((time (x.ofLp i) : ℝ) : ℂ) := by
    intro r x
    funext i
    first
    | (unfold Hierarchy.complexShift; simp)
    | (simp [Hierarchy.complexShift])
    | (show _ + _ = _; simp)
  have h := hR.boundary v (fun _ => 0) (Subsingleton.strictMono _) tests
  simp only [hcs] at h
  exact tendsto_const_nhds_iff.mp h

open Filter Topology in
/-- Session 13 scratch lemma (not part of the reduction): if the Wightman value is nonzero, the
smeared continuation integrand in `Reconstructed.boundary` is integrable for all small `r > 0`
(otherwise its Bochner integral is junk `0` frequently, contradicting the nonzero limit). -/
theorem integrable_of_boundary_ne_zero {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ)
    (hh : StrictMono height) (tests : Fin n → TestFunction)
    (hne : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun x : Points n =>
      T.continuation v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) := by
  by_contra hc
  rw [Filter.not_eventually] at hc
  have hb := (hR.boundary v height hh tests).eventually_ne hne
  obtain ⟨r, hr1, hr2⟩ := (hc.and_eventually hb).exists
  exact hr2 (integral_undef hr1)

/-! Session 14 scratch lemmas (not part of the reduction): slot additivity and the slot extension. -/

lemma vector_cons14 {H : HilbertSpace} {L : FieldLabels} (F : FieldSystem H L)
    (a : L.carrier × TestFunction) (w : List (L.carrier × TestFunction)) :
    F.vector (a :: w) = F.field a.1 a.2 (F.vector w) := by
  first
  | rfl
  | simp [FieldSystem.vector]

lemma vector_ofFn_add14 {H : HilbertSpace} {L : FieldLabels} (F : FieldSystem H L) :
    ∀ (n : ℕ) (lab : Fin n → L.carrier) (t1 t2 t3 : Fin n → TestFunction) (j : Fin n),
      (∀ i, i ≠ j → t1 i = t3 i) → (∀ i, i ≠ j → t2 i = t3 i) → t3 j = t1 j + t2 j →
      F.vector (List.ofFn fun i => (lab i, t3 i)) =
        F.vector (List.ofFn fun i => (lab i, t1 i)) + F.vector (List.ofFn fun i => (lab i, t2 i)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ j; exact j.elim0
  | succ n ih =>
    intro lab t1 t2 t3 j h1 h2 h3
    simp only [List.ofFn_succ, vector_cons14]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · have e1 : ∀ i : Fin n, t1 i.succ = t3 i.succ := fun i => h1 _ (Fin.succ_ne_zero i)
      have e2 : ∀ i : Fin n, t2 i.succ = t3 i.succ := fun i => h2 _ (Fin.succ_ne_zero i)
      simp only [e1, e2, h3, map_add, LinearMap.add_apply]
    · have hih : F.vector (List.ofFn fun i : Fin n => (lab i.succ, t3 i.succ)) =
          F.vector (List.ofFn fun i : Fin n => (lab i.succ, t1 i.succ)) +
            F.vector (List.ofFn fun i : Fin n => (lab i.succ, t2 i.succ)) :=
        ih (fun i => lab i.succ) (fun i => t1 i.succ) (fun i => t2 i.succ) (fun i => t3 i.succ) j'
          (fun i hi => h1 _ (fun h => hi (Fin.succ_injective _ h)))
          (fun i hi => h2 _ (fun h => hi (Fin.succ_injective _ h))) h3
      rw [h1 0 (Fin.succ_ne_zero j').symm, h2 0 (Fin.succ_ne_zero j').symm, hih, map_add]

/-- VERIFIED target: `vacuumExpectation` is additive in one test slot. -/
lemma vacuumExpectation_slot_add14 {H : HilbertSpace} {L : FieldLabels} (F : FieldSystem H L)
    {n : ℕ} (lab : Fin n → L.carrier) (t1 t2 t3 : Fin n → TestFunction) (j : Fin n)
    (h1 : ∀ i, i ≠ j → t1 i = t3 i) (h2 : ∀ i, i ≠ j → t2 i = t3 i) (h3 : t3 j = t1 j + t2 j) :
    F.vacuumExpectation lab t3 = F.vacuumExpectation lab t1 + F.vacuumExpectation lab t2 := by
  unfold FieldSystem.vacuumExpectation
  rw [vector_ofFn_add14 F n lab t1 t2 t3 j h1 h2 h3, Submodule.coe_add, inner_add_right]

lemma tensorTest_slot_add14 {n : ℕ} (t1 t2 t3 : Fin n → TestFunction) (j : Fin n)
    (h1 : ∀ i, i ≠ j → t1 i = t3 i) (h2 : ∀ i, i ≠ j → t2 i = t3 i) (h3 : t3 j = t1 j + t2 j)
    (x : Points n) :
    Hierarchy.tensorTest t3 x = Hierarchy.tensorTest t1 x + Hierarchy.tensorTest t2 x := by
  unfold Hierarchy.tensorTest
  have e1 : ∏ i ∈ ({j}ᶜ : Finset (Fin n)), t1 i (x.ofLp i) =
      ∏ i ∈ ({j}ᶜ : Finset (Fin n)), t3 i (x.ofLp i) :=
    Finset.prod_congr rfl fun i hi => by rw [h1 i (by simpa using hi)]
  have e2 : ∏ i ∈ ({j}ᶜ : Finset (Fin n)), t2 i (x.ofLp i) =
      ∏ i ∈ ({j}ᶜ : Finset (Fin n)), t3 i (x.ofLp i) :=
    Finset.prod_congr rfl fun i hi => by rw [h2 i (by simpa using hi)]
  rw [Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j,
    Fintype.prod_eq_mul_prod_compl j, e1, e2, h3]
  first
  | (rw [SchwartzMap.add_apply]; ring)
  | (simp only [SchwartzMap.add_apply]; ring)
  | (simp; ring)

open Filter Topology in
/-- Session 14 slot extension: if ONE test in slot `j` (others fixed) has nonzero Wightman value,
then the smeared continuation integrand is eventually integrable for EVERY test in slot `j`. -/
theorem integrable_slot_extension14 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ)
    (hh : StrictMono height) (tests tg : Fin n → TestFunction) (j : Fin n)
    (hoff : ∀ i, i ≠ j → tg i = tests i)
    (hne : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tg ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun x : Points n =>
      T.continuation v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) := by
  by_cases h0 : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests = 0
  · set s : Fin n → TestFunction := Function.update tests j (tests j + tg j) with hsdef
    have s1 : ∀ i, i ≠ j → tests i = s i := fun i hi => by simp [hsdef, Function.update_apply, hi]
    have s2 : ∀ i, i ≠ j → tg i = s i := fun i hi => by
      rw [hoff i hi]; simp [hsdef, Function.update_apply, hi]
    have s3 : s j = tests j + tg j := by simp [hsdef]
    have hs : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) s ≠ 0 := by
      rw [vacuumExpectation_slot_add14 _ _ tests tg s j s1 s2 s3, h0, zero_add]; exact hne
    filter_upwards [integrable_of_boundary_ne_zero T hR v height hh s hs,
      integrable_of_boundary_ne_zero T hR v height hh tg hne] with r is ig
    refine (is.sub ig).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    rw [tensorTest_slot_add14 tests tg s j s1 s2 s3 x]
    ring
  · exact integrable_of_boundary_ne_zero T hR v height hh tests h0


/-! Session 31 scratch (Q7 step E + F glue, NOT a reduction, never submitted). The lint forbids defs other than
H1..H4, so Session 30's Q7E defs become existence lemmas here. -/

theorem q7_points1_equiv : ∃ Φ : Points 1 ≃ᵐ ℝ × Space, MeasurePreserving Φ ∧
    ∀ x : Points 1, Φ x = (time (x.ofLp 0), spatial (x.ofLp 0)) := by
  let p1Iso : Points 1 ≃ₗᵢ[ℝ] Spacetime :=
    { toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 1 → Spacetime)).trans
        (LinearEquiv.funUnique (Fin 1) ℝ Spacetime)
      norm_map' := by
        intro x
        first
          | simp [PiLp.norm_eq_of_L2, LinearEquiv.funUnique]
          | (rw [PiLp.norm_eq_of_L2]; simp [LinearEquiv.funUnique, Real.sqrt_sq (norm_nonneg _)]) }
  have h0 : MeasurePreserving (p1Iso.toHomeomorph.toMeasurableEquiv) := p1Iso.measurePreserving
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))
  have hsa3 : ∀ i : Fin 3, (3 : Fin 4).succAbove i = i.castSucc := fun i => Fin.succAbove_last_apply i
  refine ⟨(p1Iso.toHomeomorph.toMeasurableEquiv).trans
    (((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3))).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))),
    h3.comp (h2.comp (h1.comp h0)), ?_⟩
  intro x
  refine Prod.ext rfl ?_
  first
    | (simp [spatial, p1Iso, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr]
       first
         | (funext i; simp only [Fin.removeNth]; exact congrArg (x.ofLp 0).ofLp (Fin.succAbove_last_apply i))
         | (funext i; exact congrArg (x.ofLp 0).ofLp (hsa3 i))
         | (ext i; simp [Fin.removeNth, hsa3])
         | (ext i; rfl))
    | (ext i; simp [spatial, p1Iso, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr,
        Fin.removeNth, hsa3])
    | (ext i; exact congrArg (x.ofLp 0).ofLp (hsa3 i))

open scoped ContDiff in
theorem q7_pull_test (g0 : ℝ × Space → ℂ) (hg : ContDiff ℝ ∞ g0) (hc : HasCompactSupport g0) :
    ∃ φ : TestFunction, ∀ y : Spacetime, φ y = g0 (time y, spatial y) := by
  let ψlin : Spacetime ≃ₗ[ℝ] ℝ × Space :=
    { toFun := fun y => (time y, spatial y)
      invFun := fun p => WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => p.2.ofLp i) p.1)
      map_add' := fun a b => Prod.ext (by simp [time]) (by ext i; simp [spatial])
      map_smul' := fun c a => Prod.ext (by simp [time]) (by ext i; simp [spatial])
      left_inv := fun y => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · first
            | (simp only [time, spatial, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
            | (simp [time, spatial, timeAxis, Fin.snoc])
            | (simp [time, spatial, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
        · simp [time, spatial]
      right_inv := fun p => Prod.ext (by
          first
            | (simp only [time, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
            | (simp [time, timeAxis, Fin.snoc])
            | (simp [time, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _))
        (by ext i; simp [spatial]) }
  let ψL : Spacetime ≃L[ℝ] ℝ × Space := ψlin.toContinuousLinearEquiv
  exact ⟨HasCompactSupport.toSchwartzMap (f := g0 ∘ ψL) (hc.comp_homeomorph ψL.toHomeomorph)
    (hg.comp ψL.contDiff), fun y => rfl⟩

open scoped ContDiff in
/-- Q7 step F glue: two reconstructed hierarchies with the same one-point Wightman data have the
same smeared real-time one-point continuation, against every C_c^∞ test on ℝ × Space. This is the
hypothesis `h` of the abstract `Q7.n1_unique` (Session 29) for `F z s := T.continuation v (fun _ => z) (fun _ => s)`. -/
theorem q7_n1_smeared {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) (v : Fin 1 → T.Tag) (v' : Fin 1 → T'.Tag)
    (hW : ∀ tests : Fin 1 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    (g0 : ℝ × Space → ℂ) (hg : ContDiff ℝ ∞ g0) (hc : HasCompactSupport g0) :
    ∫ p : ℝ × Space, T.continuation v (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p =
      ∫ p : ℝ × Space, T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p := by
  obtain ⟨Φ, hΦ, hΦx⟩ := q7_points1_equiv
  obtain ⟨φ, hφ⟩ := q7_pull_test g0 hg hc
  have key : ∀ (S : Hierarchy C) (w : Fin 1 → S.Tag) (x : Points 1),
      S.continuation w (fun i => ((time (x.ofLp i) : ℝ) : ℂ)) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest (fun _ => φ) x =
        (fun p : ℝ × Space => S.continuation w (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p) (Φ x) := by
    intro S w x
    rw [hΦx x]
    have k1 : (fun i : Fin 1 => ((time (x.ofLp i) : ℝ) : ℂ)) = fun _ => ((time (x.ofLp 0) : ℝ) : ℂ) := by
      funext i
      first | rw [Subsingleton.elim i 0] | (fin_cases i; rfl)
    have k2 : Hierarchy.spatialPoints x = fun _ : Fin 1 => spatial (x.ofLp 0) := by
      funext i
      first | (rw [Subsingleton.elim i 0]; rfl) | (fin_cases i; rfl) | (simp [Hierarchy.spatialPoints])
    have k3 : Hierarchy.tensorTest (fun _ : Fin 1 => φ) x = g0 (time (x.ofLp 0), spatial (x.ofLp 0)) := by
      rw [← hφ]
      first | rfl | simp [Hierarchy.tensorTest] | (unfold Hierarchy.tensorTest; simp)
    rw [k1, k2, k3]
  calc ∫ p : ℝ × Space, T.continuation v (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p
      = ∫ x : Points 1, (fun p : ℝ × Space =>
          T.continuation v (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p) (Φ x) :=
        (hΦ.integral_comp' _).symm
    _ = ∫ x : Points 1, T.continuation v (fun i => ((time (x.ofLp i) : ℝ) : ℂ))
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest (fun _ => φ) x := by
        congr 1; funext x; exact (key T v x).symm
    _ = T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) (fun _ => φ) :=
        n1_boundary_exact T hR v (fun _ => φ)
    _ = T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) (fun _ => φ) :=
        hW _
    _ = ∫ x : Points 1, T'.continuation v' (fun i => ((time (x.ofLp i) : ℝ) : ℂ))
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest (fun _ => φ) x :=
        (n1_boundary_exact T' hR' v' (fun _ => φ)).symm
    _ = ∫ x : Points 1, (fun p : ℝ × Space =>
          T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p) (Φ x) := by
        congr 1; funext x; exact key T' v' x
    _ = ∫ p : ℝ × Space, T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p := by
        first
          | exact (hΦ.integral_comp' _).symm.symm
          | exact ((hΦ.integral_comp' (fun p : ℝ × Space =>
              T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p)).symm).symm
          | (refine Eq.symm ?_; exact (hΦ.integral_comp' _).symm)
          | (convert hΦ.integral_comp' (fun p : ℝ × Space =>
              T'.continuation v' (fun _ => (p.1 : ℂ)) (fun _ => p.2) * g0 p) using 0)


/-! Session 32 (Q7 steps (a), (b)): entire real-time slices and smooth Euclidean slices, n = 1. -/

theorem q7_entire_slice {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 1 → T.Tag) (s : Space) :
    Differentiable ℂ (fun z : ℂ => T.continuation v (fun _ => z) (fun _ => s)) := by
  have htube : Hierarchy.orderedTube 1 = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    show StrictMono fun i => (z i).im
    intro i j hij
    exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  have hd : DifferentiableOn ℂ (fun z => T.continuation v z (fun _ => s)) Set.univ := by
    rw [← htube]; exact hR.analytic v (fun _ => s)
  have hd' : Differentiable ℂ (fun z : Fin 1 → ℂ => T.continuation v z (fun _ => s)) :=
    differentiableOn_univ.mp hd
  have hc : Differentiable ℂ (fun z : ℂ => (fun _ : Fin 1 => z)) :=
    differentiable_pi.mpr (fun _ => differentiable_id)
  exact hd'.comp hc

theorem q7_psiL : ∃ ψL : Spacetime ≃L[ℝ] ℝ × Space, ∀ y : Spacetime, ψL y = (time y, spatial y) := by
  let ψlin : Spacetime ≃ₗ[ℝ] ℝ × Space :=
    { toFun := fun y => (time y, spatial y)
      invFun := fun p => WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => p.2.ofLp i) p.1)
      map_add' := fun a b => Prod.ext (by simp [time]) (by ext i; simp [spatial])
      map_smul' := fun c a => Prod.ext (by simp [time]) (by ext i; simp [spatial])
      left_inv := fun y => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · first
            | (simp only [time, spatial, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
            | (simp [time, spatial, timeAxis, Fin.snoc])
            | (simp [time, spatial, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
        · simp [time, spatial]
      right_inv := fun p => Prod.ext (by
          first
            | (simp only [time, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
            | (simp [time, timeAxis, Fin.snoc])
            | (simp [time, timeAxis]; exact Fin.snoc_last (α := fun _ => ℝ) _ _))
        (by ext i; simp [spatial]) }
  exact ⟨ψlin.toContinuousLinearEquiv, fun y => rfl⟩

open scoped ContDiff in
theorem q7_smooth_slice {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 1 → T.Tag) :
    ContDiff ℝ ∞ (fun p : ℝ × Space =>
      T.continuation v (fun _ => (p.1 : ℂ) * Complex.I) (fun _ => p.2)) := by
  obtain ⟨ψL, hψ⟩ := q7_psiL
  let L : ℝ × Space → Points 1 := fun p => WithLp.toLp 2 (fun _ : Fin 1 => ψL.symm p)
  have hL : ContDiff ℝ ∞ L := by
    first
      | exact (contDiff_piLp 2).mpr (fun _ => ψL.symm.contDiff)
      | exact (contDiff_piLp (p := 2)).mpr (fun _ => ψL.symm.contDiff)
      | exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => Spacetime)).symm.contDiff).comp
          (contDiff_pi.mpr (fun _ => ψL.symm.contDiff))
  have hsm : ContDiff ℝ ∞ (T.correlation (some T.selected) v) := by
    refine contDiffOn_univ.mp ((hR.smooth (some T.selected) v).mono (fun x _ => ?_))
    show Function.Injective x.ofLp
    exact Function.injective_of_subsingleton _
  have heq : (fun p : ℝ × Space =>
      T.continuation v (fun _ => (p.1 : ℂ) * Complex.I) (fun _ => p.2)) =
      fun p => T.correlation (some T.selected) v (L p) := by
    funext p
    have hp := hψ (ψL.symm p)
    rw [ψL.apply_symm_apply] at hp
    have ht : time (ψL.symm p) = p.1 := (congrArg Prod.fst hp).symm
    have hs : spatial (ψL.symm p) = p.2 := (congrArg Prod.snd hp).symm
    have e1 : Hierarchy.imaginaryTimes (L p) = fun _ => (p.1 : ℂ) * Complex.I := by
      funext i
      show ((time ((L p).ofLp i) : ℝ) : ℂ) * Complex.I = _
      rw [show (L p).ofLp i = ψL.symm p from rfl, ht]
    have e2 : Hierarchy.spatialPoints (L p) = fun _ => p.2 := by
      funext i
      show spatial ((L p).ofLp i) = _
      rw [show (L p).ofLp i = ψL.symm p from rfl, hs]
    rw [← hR.root v (L p) (by
      intro i j hij
      exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)), e1, e2]
  rw [heq]
  exact hsm.comp hL

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
