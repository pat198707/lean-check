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

/-! Session 32 (Q7 step (c)): the abstract n = 1 uniqueness argument, with helper defs inlined. -/
section Q7N1
open Filter Topology Complex
open scoped Nat ContDiff
theorem q7n1_slice_taylor (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (z : ℂ) (s : Space) :
    ∑' m, (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m = G z s := by
  first
    | exact Complex.taylorSeries_eq_of_entire' 0 z (hG s)
    | exact Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) (hG s)

theorem q7n1_iteratedDeriv_ofReal_entire (f : ℂ → ℂ) (hf : Differentiable ℂ f) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => f t) = fun t : ℝ => iteratedDeriv k f t := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hd : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) (t : ℂ) := by
      rw [iteratedDeriv_succ]
      exact (hf.contDiff.differentiable_iteratedDeriv' k).differentiableAt.hasDerivAt
    exact hd.comp_ofReal.deriv

theorem q7n1_param_iteratedDeriv_contDiff (S : ℝ × Space → ℂ) (hS : ContDiff ℝ ∞ S) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × Space => iteratedDeriv k (fun t : ℝ => S (t, p.2)) p.1) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hS
  | succ k ih =>
    rw [contDiff_infty]
    intro N
    have hu : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × Space) (t : ℝ) =>
        iteratedDeriv k (fun t : ℝ => S (t, p.2)) t) :=
      ih.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hu' : ContDiff ℝ ((N + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry fun (p : ℝ × Space) (t : ℝ) =>
        iteratedDeriv k (fun t : ℝ => S (t, p.2)) t) := contDiff_infty.1 hu (N + 1)
    have h2 := hu'.fderiv (contDiff_fst (n := (N : WithTop ℕ∞)))
      (by first | exact le_of_eq (Nat.cast_succ N).symm | (push_cast; exact le_rfl) | norm_cast)
    have h3 := h2.clm_apply (contDiff_const (c := (1 : ℝ)))
    simp only [iteratedDeriv_succ]
    exact h3

theorem q7n1_coeff_continuous (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2)) (m : ℕ) :
    Continuous ((fun s => iteratedDeriv m (fun z => G z s) 0)) := by
  have hR := q7n1_param_iteratedDeriv_contDiff (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2) hS m
  have hRc : Continuous (fun s : Space => iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0) :=
    hR.continuous.comp (continuous_const.prodMk continuous_id)
  have hkey : ∀ s, iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0 = I ^ m * (iteratedDeriv m (fun z => G z s) 0) := by
    intro s
    have hgI : Differentiable ℂ (fun z => G (z * I) s) := (hG s).comp (differentiable_id.mul_const I)
    have h1 : iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0
        = iteratedDeriv m (fun z => G (z * I) s) ((0 : ℝ) : ℂ) :=
      congrFun (q7n1_iteratedDeriv_ofReal_entire (fun z => G (z * I) s) hgI m) 0
    have h2 : iteratedDeriv m (fun x => G (I * x) s) 0 = I ^ m * iteratedDeriv m (fun z => G z s) (I * 0) :=
      congrFun (iteratedDeriv_comp_const_mul (f := fun z => G z s) ((hG s).contDiff) I) 0
    have hfun : (fun z : ℂ => G (z * I) s) = fun x => G (I * x) s := by
      funext z; rw [mul_comm]
    rw [h1, Complex.ofReal_zero, hfun, h2, mul_zero]
    all_goals rfl
  have hI : (I ^ m : ℂ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have heq : (fun s => iteratedDeriv m (fun z => G z s) 0) = fun s => (I ^ m)⁻¹ * iteratedDeriv m (fun t : ℝ => G ((t : ℂ) * I) s) 0 := by
    funext s
    rw [hkey s, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]
  rw [heq]
  exact continuous_const.mul hRc

theorem q7n1_goodSet_cover (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (ρ : ℝ) (hρ : 0 < ρ) :
    (⋃ N : ℕ, ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m})) = univ := by
  refine eq_univ_of_forall fun s => ?_
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hG s).continuous.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine mem_iUnion.2 ⟨N, fun m => ?_⟩
  have hρm : (0 : ℝ) < ρ ^ m := pow_pos hρ m
  have hf : (0 : ℝ) ≤ (m ! : ℝ) := by positivity
  calc ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ (m ! : ℝ) * C / ρ ^ m :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hρ (hG s).diffContOnCl hC
    _ ≤ (m ! : ℝ) * N / ρ ^ m := by
        apply div_le_div_of_nonneg_right _ hρm.le
        exact mul_le_mul_of_nonneg_left hN hf
    _ = N * (m ! : ℝ) / ρ ^ m := by ring

theorem q7n1_goodSet_closed (G : ℂ → Space → ℂ) (hc : ∀ m, Continuous ((fun s => iteratedDeriv m (fun z => G z s) 0))) (ρ : ℝ) (N : ℕ) :
    IsClosed (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m})) := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun m => isClosed_le (hc m).norm continuous_const

theorem q7n1_good_dense (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2)) (ρ : ℝ) (hρ : 0 < ρ) :
    Dense (⋃ N : ℕ, interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m}))) :=
  dense_iUnion_interior_of_closed (fun N => q7n1_goodSet_closed G (q7n1_coeff_continuous G hG hS) ρ N)
    (q7n1_goodSet_cover G hG ρ hρ)

theorem q7n1_bound_on_good (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s)) (ρ : ℝ) (hρ : 0 < ρ)
    (N : ℕ) (s : Space) (hs : s ∈ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m})) (z : ℂ) (hz : ‖z‖ ≤ ρ / 2) : ‖G z s‖ ≤ 2 * N := by
  have hterm : ∀ m : ℕ, ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖ ≤ (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
    intro m
    rw [sub_zero, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hfp : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hρm : (0 : ℝ) < ρ ^ m := pow_pos hρ m
    have hzm : ‖z‖ ^ m ≤ (ρ / 2) ^ m := pow_le_pow_left₀ (norm_nonneg z) hz m
    have hcm : ‖(iteratedDeriv m (fun z => G z s) 0)‖ ≤ N * (m ! : ℝ) / ρ ^ m := hs m
    have hNn : (0 : ℝ) ≤ N * (m ! : ℝ) / ρ ^ m := by positivity
    calc (m ! : ℝ)⁻¹ * ‖(iteratedDeriv m (fun z => G z s) 0)‖ * ‖z‖ ^ m
        ≤ (m ! : ℝ)⁻¹ * (N * (m ! : ℝ) / ρ ^ m) * (ρ / 2) ^ m := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hcm (by positivity)) hzm (by positivity)
          positivity
      _ = (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
          rw [div_pow, one_div_pow]
          field_simp
  have hsum : Summable (fun m : ℕ => (N : ℝ) * ((1 : ℝ) / 2) ^ m) := summable_geometric_two.mul_left _
  have hsn : Summable (fun m : ℕ => ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  calc ‖G z s‖ = ‖∑' m : ℕ, (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖ := by
        rw [q7n1_slice_taylor G hG z s]
    _ ≤ ∑' m : ℕ, ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' m : ℕ, (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
        first
          | exact hsn.tsum_le_tsum hterm hsum
          | exact tsum_le_tsum hterm hsn hsum
    _ = 2 * N := by rw [tsum_mul_left, tsum_geometric_two]; ring

theorem q7n1_real_slice_measurable (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2)) :
    Measurable (fun p : ℝ × Space => G (p.1 : ℂ) p.2) := by
  have hc := q7n1_coeff_continuous G hG hS
  refine measurable_of_tendsto_metrizable
    (f := fun M (p : ℝ × Space) => ∑ m ∈ Finset.range M, (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m)
    (fun M => ?_) ?_
  · apply Continuous.measurable
    exact continuous_finsetSum _ fun m _ => (continuous_const.mul ((hc m).comp continuous_snd)).mul
      (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).pow m)
  · rw [tendsto_pi_nhds]
    intro p
    have hs : HasSum (fun m : ℕ => (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m) (G (p.1 : ℂ) p.2) := by
      have h0 := Complex.hasSum_taylorSeries_of_entire (hG p.2) 0 (p.1 : ℂ)
      simp only [smul_eq_mul] at h0
      have hterms : (fun m : ℕ => (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m)
          = fun n : ℕ => (n ! : ℂ)⁻¹ * (((p.1 : ℂ) - 0) ^ n * iteratedDeriv n (fun z => G z p.2) 0) := by
        funext m
        ring
      rw [hterms]
      exact h0
    exact hs.tendsto_sum_nat

theorem q7n1_zero_ae_of_tests (f : ℝ × Space → ℂ) (U : Set (ℝ × Space)) (hU : IsOpen U)
    (hf : LocallyIntegrableOn f U volume)
    (h : ∀ g : ℝ × Space → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U → ∫ p, g p • f p = 0) :
    ∀ᵐ p ∂volume, p ∈ U → f p = 0 := by
  first
    | exact hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf h
    | exact IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hU hf h
    | exact ae_eq_zero_of_integral_contDiff_smul_eq_zero hU hf h

theorem q7n1_slice_zero_of_interval (g : ℂ → ℂ) (hg : Differentiable ℂ g) (a b : ℝ) (hab : a < b)
    (h : ∀ t : ℝ, a < t → t < b → g t = 0) : g = 0 := by
  have hA : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  have hmid : ((a + b) / 2 : ℝ) ∈ Ioo a b := ⟨by linarith, by linarith⟩
  set c : ℂ := (((a + b) / 2 : ℝ) : ℂ)
  have hfreq : ∃ᶠ z in 𝓝[≠] c, g z = 0 := by
    have hT : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] ((a + b) / 2)) (𝓝[≠] c) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        first
          | (simp only [mem_compl_iff, mem_singleton_iff] at hx ⊢
             exact fun h' => hx (Complex.ofReal_injective h'))
          | simpa [c] using hx
    apply hT.frequently
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] ((a + b) / 2 : ℝ), g (x : ℂ) = 0 := by
      have hm : Ioo a b ∈ 𝓝[≠] ((a + b) / 2 : ℝ) := nhdsWithin_le_nhds (Ioo_mem_nhds hmid.1 hmid.2)
      filter_upwards [hm] with x hx using h x hx.1 hx.2
    exact hev.frequently
  funext z
  exact hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ c) hfreq
    (mem_univ z)

theorem q7n1_n1_unique_of_dense (F F' : ℂ → Space → ℂ)
    (hF : ∀ s, Differentiable ℂ (fun z => F z s)) (hF' : ∀ s, Differentiable ℂ (fun z => F' z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => F ((p.1 : ℂ) * I) p.2))
    (hS' : ContDiff ℝ ∞ (fun p : ℝ × Space => F' ((p.1 : ℂ) * I) p.2))
    (D : Set Space) (hD : Dense D)
    (h : ∀ s ∈ D, ∃ a b : ℝ, a < b ∧ ∀ t : ℝ, a < t → t < b → F t s = F' t s) : F = F' := by
  have hDz : ∀ s ∈ D, ∀ z, F z s = F' z s := by
    intro s hs z
    obtain ⟨a, b, hab, hz⟩ := h s hs
    have hd : Differentiable ℂ (fun z => F z s - F' z s) := (hF s).sub (hF' s)
    have h0 := q7n1_slice_zero_of_interval (fun z => F z s - F' z s) hd a b hab
      (fun t h1 h2 => by simp only [hz t h1 h2, sub_self])
    have h1 := congrFun h0 z
    simpa [sub_eq_zero] using h1
  have himag : ∀ (t : ℝ) (s : Space), F ((t : ℂ) * I) s = F' ((t : ℂ) * I) s := by
    intro t
    have hc : Continuous (fun s : Space => F ((t : ℂ) * I) s) :=
      hS.continuous.comp (continuous_const.prodMk continuous_id)
    have hc' : Continuous (fun s : Space => F' ((t : ℂ) * I) s) :=
      hS'.continuous.comp (continuous_const.prodMk continuous_id)
    intro s
    exact congrFun (Continuous.ext_on hD hc hc' (fun s hs => hDz s hs _)) s
  funext w s
  have hA : Differentiable ℂ (fun z => F (z * I) s) := (hF s).comp (differentiable_id.mul_const I)
  have hB : Differentiable ℂ (fun z => F' (z * I) s) := (hF' s).comp (differentiable_id.mul_const I)
  have hd : Differentiable ℂ (fun z => F (z * I) s - F' (z * I) s) := hA.sub hB
  have h0 := q7n1_slice_zero_of_interval (fun z => F (z * I) s - F' (z * I) s) hd 0 1 one_pos
    (fun t _ _ => by simp only [himag t s, sub_self])
  have h1 := congrFun h0 (-(w * I))
  have hw : -(w * I) * I = w := by
    first
      | rw [neg_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]
      | (ring_nf; simp [Complex.I_sq])
  simp only [Pi.zero_apply, sub_eq_zero, hw] at h1
  exact h1

theorem q7n1_term_le (G : ℂ → Space → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) (s : Space) (hs : s ∈ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / ρ ^ m}))
    (z : ℂ) (hz : ‖z‖ ≤ ρ / 2) (m : ℕ) :
    ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z s) 0) * (z - 0) ^ m‖ ≤ (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
  rw [sub_zero, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hfp : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hρm : (0 : ℝ) < ρ ^ m := pow_pos hρ m
  have hzm : ‖z‖ ^ m ≤ (ρ / 2) ^ m := pow_le_pow_left₀ (norm_nonneg z) hz m
  have hcm : ‖(iteratedDeriv m (fun z => G z s) 0)‖ ≤ N * (m ! : ℝ) / ρ ^ m := hs m
  have hNn : (0 : ℝ) ≤ N * (m ! : ℝ) / ρ ^ m := by positivity
  calc (m ! : ℝ)⁻¹ * ‖(iteratedDeriv m (fun z => G z s) 0)‖ * ‖z‖ ^ m
      ≤ (m ! : ℝ)⁻¹ * (N * (m ! : ℝ) / ρ ^ m) * (ρ / 2) ^ m := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hcm (by positivity)) hzm (by positivity)
        positivity
    _ = (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
        rw [div_pow, one_div_pow]
        field_simp

theorem q7n1_cont_on_good (G : ℂ → Space → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => G ((p.1 : ℂ) * I) p.2)) (N : ℕ) :
    ContinuousOn (fun p : ℝ × Space => G (p.1 : ℂ) p.2) (Ioo (-1 : ℝ) 1 ×ˢ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) := by
  have hc := q7n1_coeff_continuous G hG hS
  have hu : Summable (fun m : ℕ => (N : ℝ) * ((1 : ℝ) / 2) ^ m) := summable_geometric_two.mul_left _
  have hb : ∀ (m : ℕ) (p : ℝ × Space), p ∈ Ioo (-1 : ℝ) 1 ×ˢ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m}) →
      ‖(m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m‖ ≤ (N : ℝ) * ((1 : ℝ) / 2) ^ m := by
    intro m p hp
    have ha : |p.1| < 1 := abs_lt.2 ⟨hp.1.1, hp.1.2⟩
    have hz : ‖(p.1 : ℂ)‖ ≤ 2 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      first | linarith | (norm_num; linarith)
    exact q7n1_term_le G 2 two_pos N p.2 hp.2 (p.1 : ℂ) hz m
  have hT := tendstoUniformlyOn_tsum_nat
    (f := fun (m : ℕ) (p : ℝ × Space) => (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m) hu hb
  have hpc : ∀ M : ℕ, ContinuousOn
      (fun p : ℝ × Space => ∑ m ∈ Finset.range M, (m ! : ℂ)⁻¹ * (iteratedDeriv m (fun z => G z p.2) 0) * ((p.1 : ℂ) - 0) ^ m)
      (Ioo (-1 : ℝ) 1 ×ˢ ({s : Space | ∀ m, ‖iteratedDeriv m (fun z => G z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) := fun M =>
    (continuous_finsetSum _ fun m _ => (continuous_const.mul ((hc m).comp continuous_snd)).mul
      (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).pow m)).continuousOn
  have hcont := hT.continuousOn (Filter.Eventually.of_forall hpc).frequently
  refine hcont.congr fun p _ => ?_
  exact (q7n1_slice_taylor G hG (p.1 : ℂ) p.2).symm

theorem q7n1_integrable_mul_of_tsupport (f : ℝ × Space → ℂ) (U : Set (ℝ × Space)) (hf : ContinuousOn f U)
    (g : ℝ × Space → ℂ) (hg : Continuous g) (hgc : HasCompactSupport g) (hsub : tsupport g ⊆ U) :
    Integrable (fun p => f p * g p) := by
  have h1 : IntegrableOn (fun p => f p * g p) (tsupport g) :=
    ((hf.mono hsub).mul hg.continuousOn).integrableOn_compact hgc
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  exact fun p hp => subset_tsupport g (fun h0 => hp (by simp only [h0, mul_zero]))

theorem q7n1_n1_dense_agree (F F' : ℂ → Space → ℂ)
    (hF : ∀ s, Differentiable ℂ (fun z => F z s)) (hF' : ∀ s, Differentiable ℂ (fun z => F' z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => F ((p.1 : ℂ) * I) p.2))
    (hS' : ContDiff ℝ ∞ (fun p : ℝ × Space => F' ((p.1 : ℂ) * I) p.2))
    (h : ∀ g : ℝ × Space → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ p, F (p.1 : ℂ) p.2 * g p = ∫ p, F' (p.1 : ℂ) p.2 * g p) :
    ∃ D : Set Space, Dense D ∧ ∀ s ∈ D, ∃ a b : ℝ, a < b ∧ ∀ t : ℝ, a < t → t < b → F t s = F' t s := by
  have hW1o : IsOpen (⋃ N : ℕ, interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m}))) := isOpen_iUnion fun _ => isOpen_interior
  refine ⟨(⋃ N : ℕ, interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m}))) ∩ (⋃ N : ℕ, interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m}))),
    (q7n1_good_dense F hF hS 2 two_pos).inter_of_isOpen_left (q7n1_good_dense F' hF' hS' 2 two_pos) hW1o, ?_⟩
  rintro s ⟨hs1, hs2⟩
  obtain ⟨N, hN⟩ := mem_iUnion.1 hs1
  obtain ⟨N', hN'⟩ := mem_iUnion.1 hs2
  have hUo : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) :=
    isOpen_Ioo.prod (isOpen_interior.inter isOpen_interior)
  have hcF : ContinuousOn (fun p : ℝ × Space => F (p.1 : ℂ) p.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) :=
    (q7n1_cont_on_good F hF hS N).mono (prod_mono subset_rfl (fun x hx => interior_subset hx.1))
  have hcF' : ContinuousOn (fun p : ℝ × Space => F' (p.1 : ℂ) p.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) :=
    (q7n1_cont_on_good F' hF' hS' N').mono (prod_mono subset_rfl (fun x hx => interior_subset hx.2))
  have hcf : ContinuousOn (fun p : ℝ × Space => F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) := hcF.sub hcF'
  have hae := q7n1_zero_ae_of_tests (fun p : ℝ × Space => F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2) _ hUo
    (hcf.locallyIntegrableOn hUo.measurableSet) (by
      intro g hg hgc hsub
      have hgcd : ContDiff ℝ ∞ (fun p => ((g p : ℝ) : ℂ)) := by
        first
          | exact Complex.ofRealCLM.contDiff.comp hg
          | fun_prop
      have hgcc : HasCompactSupport (fun p => ((g p : ℝ) : ℂ)) := hgc.comp_left Complex.ofReal_zero
      have hts : tsupport (fun p => ((g p : ℝ) : ℂ)) ⊆ _ :=
        (tsupport_comp_subset Complex.ofReal_zero g).trans hsub
      have i1 := q7n1_integrable_mul_of_tsupport _ _ hcF _ hgcd.continuous hgcc hts
      have i2 := q7n1_integrable_mul_of_tsupport _ _ hcF' _ hgcd.continuous hgcc hts
      have heq := h _ hgcd hgcc
      have hfun : (fun p : ℝ × Space => g p • (F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2))
          = fun p => F (p.1 : ℂ) p.2 * ((g p : ℝ) : ℂ) - F' (p.1 : ℂ) p.2 * ((g p : ℝ) : ℂ) := by
        funext p
        rw [Complex.real_smul]
        ring
      rw [hfun, integral_sub i1 i2, heq, sub_self])
  have hz : EqOn (fun p : ℝ × Space => F (p.1 : ℂ) p.2 - F' (p.1 : ℂ) p.2) 0
      (Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩ interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m})))) := by
    first
      | exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hUo.measurableSet).2 hae) hUo hcf
          continuousOn_const
  refine ⟨-1, 1, by norm_num, fun t ht1 ht2 => ?_⟩
  have h1 := hz (show ((t, s) : ℝ × Space) ∈ Ioo (-1 : ℝ) 1 ×ˢ (interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F z s) 0‖ ≤ N * (m ! : ℝ) / 2 ^ m})) ∩
    interior (({s : Space | ∀ m, ‖iteratedDeriv m (fun z => F' z s) 0‖ ≤ N' * (m ! : ℝ) / 2 ^ m}))) from ⟨⟨ht1, ht2⟩, hN, hN'⟩)
  simpa [sub_eq_zero] using h1

theorem q7n1_n1_unique (F F' : ℂ → Space → ℂ)
    (hF : ∀ s, Differentiable ℂ (fun z => F z s)) (hF' : ∀ s, Differentiable ℂ (fun z => F' z s))
    (hS : ContDiff ℝ ∞ (fun p : ℝ × Space => F ((p.1 : ℂ) * I) p.2))
    (hS' : ContDiff ℝ ∞ (fun p : ℝ × Space => F' ((p.1 : ℂ) * I) p.2))
    (h : ∀ g : ℝ × Space → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ p, F (p.1 : ℂ) p.2 * g p = ∫ p, F' (p.1 : ℂ) p.2 * g p) :
    F = F' := by
  obtain ⟨D, hD, hDa⟩ := q7n1_n1_dense_agree F F' hF hF' hS hS' h
  exact q7n1_n1_unique_of_dense F F' hF hF' hS hS' D hD hDa

/-- Q7 conclusion for n = 1: two reconstructed hierarchies with the same one-point Wightman data
have the same analytic continuation, as a function of complex time and space. -/
theorem q7_n1_continuation_eq {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) (v : Fin 1 → T.Tag) (v' : Fin 1 → T'.Tag)
    (hW : ∀ tests : Fin 1 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    (fun (z : ℂ) (s : Space) => T.continuation v (fun _ => z) (fun _ => s)) =
      (fun (z : ℂ) (s : Space) => T'.continuation v' (fun _ => z) (fun _ => s)) :=
  q7n1_n1_unique (fun (z : ℂ) (s : Space) => T.continuation v (fun _ => z) (fun _ => s))
    (fun (z : ℂ) (s : Space) => T'.continuation v' (fun _ => z) (fun _ => s))
    (fun s => q7_entire_slice T hR v s) (fun s => q7_entire_slice T' hR' v' s)
    (q7_smooth_slice T hR v) (q7_smooth_slice T' hR' v')
    (fun g0 hg hc => q7_n1_smeared T T' hR hR' v v' hW g0 hg hc)

end Q7N1


/-! ### Q8 (Session 33), step D1 for n = 2: shear coordinates ζ, w with z = (ζ - w, ζ + w).
Scratch lemmas only (not part of the reduction's hypotheses). -/
section Q8D1

theorem q8_shear_im0 (ζ w : ℂ) : (ζ + (![-1, 1] : Fin 2 → ℂ) 0 * w).im = ζ.im - w.im := by
  simp [sub_eq_add_neg]

theorem q8_shear_im1 (ζ w : ℂ) : (ζ + (![-1, 1] : Fin 2 → ℂ) 1 * w).im = ζ.im + w.im := by
  simp

theorem q8_mem_orderedTube2 (ζ w : ℂ) (hw : 0 < w.im) :
    (fun i : Fin 2 => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) ∈ Hierarchy.orderedTube 2 := by
  show StrictMono fun i : Fin 2 => (ζ + (![-1, 1] : Fin 2 → ℂ) i * w).im
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  show (ζ + (![-1, 1] : Fin 2 → ℂ) 0 * w).im < (ζ + (![-1, 1] : Fin 2 → ℂ) 1 * w).im
  rw [q8_shear_im0, q8_shear_im1]
  linarith

theorem q8_shear_differentiable_zeta (w : ℂ) :
    Differentiable ℂ (fun ζ : ℂ => fun i : Fin 2 => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) :=
  differentiable_pi.2 fun i => differentiable_id.add (differentiable_const _)

theorem q8_shear_differentiable_w (ζ : ℂ) :
    Differentiable ℂ (fun w : ℂ => fun i : Fin 2 => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) :=
  differentiable_pi.2 fun i => (differentiable_const _).add
    ((differentiable_const _).mul differentiable_id)

/-- D1(a): for fixed `w` in the upper half plane and fixed spatial points, the n = 2 continuation is
ENTIRE in the centre variable `ζ`. -/
theorem q8_zeta_entire {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 2 → T.Tag) (s : Hierarchy.OPESpacePoints 2) (w : ℂ)
    (hw : 0 < w.im) :
    Differentiable ℂ (fun ζ : ℂ => T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s) := by
  have h : DifferentiableOn ℂ
      (fun ζ : ℂ => T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s) Set.univ :=
    (hR.analytic v s).comp (q8_shear_differentiable_zeta w).differentiableOn
      (fun ζ _ => q8_mem_orderedTube2 ζ w hw)
  exact differentiableOn_univ.mp h

/-- D1(b): for fixed `ζ` and spatial points, the n = 2 continuation is holomorphic in the relative
variable `w` on the upper half plane. -/
theorem q8_w_holomorphic {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 2 → T.Tag) (s : Hierarchy.OPESpacePoints 2) (ζ : ℂ) :
    DifferentiableOn ℂ (fun w : ℂ => T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s)
      {w : ℂ | 0 < w.im} :=
  (hR.analytic v s).comp (q8_shear_differentiable_w ζ).differentiableOn
    (fun w hw => q8_mem_orderedTube2 ζ w hw)

/-- D1(c): the height (-1, 1) used with `Reconstructed.boundary` is admissible. -/
theorem q8_height_strictMono : StrictMono (![-1, 1] : Fin 2 → ℝ) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  norm_num

/-- D1(d): along the height (-1, 1) the centre has zero imaginary part and the relative
variable has imaginary part `2 r` (so `r → 0+` is a pure one-variable boundary value in `w`). -/
theorem q8_complexShift_im (r : ℝ) (x : Hierarchy.OPEPoints 2) :
    (Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x 0 +
      Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x 1).im = 0 ∧
    (Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x 1 -
      Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x 0).im = 2 * r := by
  constructor
  · simp [Hierarchy.complexShift]
  · simp [Hierarchy.complexShift]; ring

end Q8D1

/-! ### Q8 (Session 33), step S5: Euclidean vanishing ⇒ vanishing on the whole n = 2 tube,
via two ONE-variable identity theorems in the shear coordinates (no several-variable identity
theorem needed). -/
section Q8S5
open Filter Topology

theorem q8_freq_vertical (f : ℂ → ℂ) (c : ℂ)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → f (c + (ρ : ℂ) * Complex.I) = 0) :
    ∃ᶠ z in 𝓝[≠] c, f z = 0 := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h3 : Tendsto (fun n : ℕ => c + (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I) atTop
      (𝓝 (c + ((0 : ℝ) : ℂ) * Complex.I)) :=
    (((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const Complex.I).const_add c
  have ht : Tendsto (fun n : ℕ => c + (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I) atTop (𝓝[≠] c) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · convert h3 using 2
      simp
    · refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
      show c + (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I ≠ c
      intro heq
      have h0 : (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I = 0 := by linear_combination heq
      have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hpos : (0 : ℝ) < 1 / n := div_pos one_pos hn'
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (Complex.ofReal_eq_zero.1 h) hpos.ne'
      · exact Complex.I_ne_zero h
  refine ht.frequently (Eventually.frequently (eventually_atTop.2 ⟨2, fun n hn => ?_⟩))
  show f (c + (((1 : ℝ) / n : ℝ) : ℂ) * Complex.I) = 0
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact h _ (div_pos one_pos hn') ((div_lt_one hn').2 (by exact_mod_cast (by omega : 1 < n)))

/-- S5: a function holomorphic on `orderedTube 2` that vanishes at all purely imaginary
(Euclidean) ordered points vanishes on the whole tube (stated in shear coordinates
z = (ζ - w, ζ + w); Euclidean points are exactly ζ, w ∈ iℝ, Im w > 0). -/
theorem q8_tube_zero (H : (Fin 2 → ℂ) → ℂ) (hH : DifferentiableOn ℂ H (Hierarchy.orderedTube 2))
    (h0 : ∀ ζ w : ℂ, ζ.re = 0 → w.re = 0 → 0 < w.im →
      H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) = 0) :
    ∀ ζ w : ℂ, 0 < w.im → H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) = 0 := by
  -- Step A: for imaginary `w`, the entire function of `ζ` vanishes on `iℝ`, hence everywhere.
  have hA : ∀ w : ℂ, w.re = 0 → 0 < w.im → ∀ ζ : ℂ,
      H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) = 0 := by
    intro w hwre hwim
    have hd : DifferentiableOn ℂ
        (fun ζ : ℂ => H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)) Set.univ :=
      hH.comp (q8_shear_differentiable_zeta w).differentiableOn
        (fun ζ _ => q8_mem_orderedTube2 ζ w hwim)
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
        (fun ζ : ℂ => H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)) z = 0 :=
      q8_freq_vertical _ 0 (fun ρ _ _ => h0 _ w (by simp) hwre hwim)
    have hEq := (hd.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ 0) hfreq
    intro ζ
    exact hEq (Set.mem_univ ζ)
  -- Step B: for fixed `ζ`, the function of `w` on the upper half plane vanishes on `i(1, 2)`.
  intro ζ w hw
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ
      (fun w : ℂ => H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)) {w : ℂ | 0 < w.im} :=
    hH.comp (q8_shear_differentiable_w ζ).differentiableOn
      (fun w hw => q8_mem_orderedTube2 ζ w hw)
  have hfreq : ∃ᶠ z in 𝓝[≠] Complex.I,
      (fun w : ℂ => H (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w)) z = 0 := by
    refine q8_freq_vertical _ Complex.I (fun ρ hρ _ => hA _ ?_ ?_ ζ)
    · simp
    · simp <;> linarith
  have hconv : Convex ℝ {w : ℂ | 0 < w.im} := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.im := hx
    have hy' : 0 < y.im := hy
    show 0 < (a • x + b • y).im
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]
      linarith
    · have h1 := mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hx'
      nlinarith [mul_nonneg hb hy'.le]
  have hEq := (hd.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconv.isPreconnected (by simp) hfreq
  exact hEq hw

end Q8S5

/-! ### Q8 (Session 34), step S5′: at Euclidean ordered times the continuation is continuous in the
spatial points (via `root` + `smooth`), so an a.e.-in-space identity holds for every spatial point. -/
section Q8S5p
open Filter Topology MeasureTheory

theorem q8_euclid_continuous {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (t : Fin n → ℝ) (ht : StrictMono t) :
    Continuous (fun s : Fin n → Space =>
      T.continuation v (fun i => (t i : ℂ) * Complex.I) s) := by
  obtain ⟨ψL, hψ⟩ := q7_psiL
  let L : (Fin n → Space) → Points n :=
    fun s => WithLp.toLp 2 (fun i => ψL.symm (t i, s i))
  have hin : Continuous (fun s : Fin n → Space => fun i => ψL.symm (t i, s i)) :=
    continuous_pi (fun i => ψL.symm.continuous.comp
      (continuous_const.prodMk (continuous_apply i)))
  have hL : Continuous L := by
    first
      | exact (PiLp.continuous_toLp 2 (fun _ : Fin n => Spacetime)).comp hin
      | exact PiLp.continuous_toLp.comp hin
      | exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Spacetime)).symm.continuous.comp hin
  have hts : ∀ s i, time ((L s).ofLp i) = t i ∧ spatial ((L s).ofLp i) = s i := by
    intro s i
    have hp := hψ (ψL.symm (t i, s i))
    rw [ψL.apply_symm_apply] at hp
    exact ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
  have hsep : ∀ s, L s ∈ (WilsonFamily.separated n : Set (Points n)) := by
    intro s
    show Function.Injective (L s).ofLp
    intro i j hij
    apply ht.injective
    rw [← (hts s i).1, ← (hts s j).1]
    exact congrArg time hij
  have heq : (fun s : Fin n → Space =>
      T.continuation v (fun i => (t i : ℂ) * Complex.I) s) =
      fun s => T.correlation (some T.selected) v (L s) := by
    funext s
    have e1 : Hierarchy.imaginaryTimes (L s) = fun i => (t i : ℂ) * Complex.I := by
      funext i
      show ((time ((L s).ofLp i) : ℝ) : ℂ) * Complex.I = _
      rw [(hts s i).1]
    have e2 : Hierarchy.spatialPoints (L s) = s := by
      funext i
      show spatial ((L s).ofLp i) = _
      rw [(hts s i).2]
    rw [← hR.root v (L s) (by
      intro i j hij
      show time ((L s).ofLp i) < time ((L s).ofLp j)
      rw [(hts s i).1, (hts s j).1]
      exact ht hij), e1, e2]
  rw [heq]
  exact (hR.smooth (some T.selected) v).continuousOn.comp_continuous hL hsep

/-- S5′: if two reconstructed hierarchies' continuations agree at Euclidean ordered times for
almost every spatial configuration, they agree for every spatial configuration. -/
theorem q8_euclid_ae_to_all {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (t : Fin n → ℝ) (ht : StrictMono t)
    (h : ∀ᵐ s : Fin n → Space, T.continuation v (fun i => (t i : ℂ) * Complex.I) s =
      T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s) :
    ∀ s : Fin n → Space, T.continuation v (fun i => (t i : ℂ) * Complex.I) s =
      T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s := by
  have hE := ((q8_euclid_continuous T hR v t ht).ae_eq_iff_eq volume
    (q8_euclid_continuous T' hR' v' t ht)).1 h
  exact fun s => congrFun hE s

end Q8S5p

/-! ### Q8 (Session 34), step S2: two reconstructed hierarchies with equal Wightman data have
smeared boundary values of their continuations whose difference tends to 0 (any n, any admissible
height, any tests); with integrability of both integrands this is the integral of the difference. -/
section Q8S2
open Filter Topology MeasureTheory

theorem q8_boundary_diff {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (height : Fin n → ℝ) (hh : StrictMono height) (tests : Fin n → TestFunction)
    (hW : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
      T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    Tendsto (fun r =>
      (∫ x : Points n, T.continuation v (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) -
      ∫ x : Points n, T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 0) := by
  have h := (hR.boundary v height hh tests).sub (hR'.boundary v' height hh tests)
  rw [hW, sub_self] at h
  exact h

theorem q8_boundary_diff_integrand {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (height : Fin n → ℝ) (hh : StrictMono height) (tests : Fin n → TestFunction)
    (hW : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
      T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    (hI : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Integrable (fun x : Points n => T.continuation v (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) ∧
      Integrable (fun x : Points n => T'.continuation v' (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x)) :
    Tendsto (fun r => ∫ x : Points n,
      (T.continuation v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest tests x -
        T'.continuation v' (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest tests x)) (𝓝[>] 0) (𝓝 0) := by
  refine (q8_boundary_diff T hR T' hR' v v' height hh tests hW).congr' ?_
  filter_upwards [hI] with r hr
  exact (integral_sub hr.1 hr.2).symm

end Q8S2

/-! Session 35: S4′ core. An entire function vanishing at almost every real point vanishes
everywhere; and the Fubini glue: a.e. (s, a) ⇒ a.e. s, all z. -/
section Q8S4p
open Filter Topology MeasureTheory

theorem q8_entire_zero_of_ae_real (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (h : ∀ᵐ a : ℝ, f a = 0) : ∀ z, f z = 0 := by
  have hc : Continuous (fun a : ℝ => f a) := hf.continuous.comp Complex.continuous_ofReal
  have hE := (hc.ae_eq_iff_eq volume continuous_const).1 h
  have hreal : ∀ a : ℝ, f a = 0 := fun a => congrFun hE a
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hne : ∀ k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) ≠ 0 := by
      intro k
      have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      exact one_div_ne_zero this
    have ht : Tendsto (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall fun k => hne k⟩
    refine ht.frequently (Frequently.of_forall fun k => ?_)
    have hk : (1 : ℂ) / ((k : ℂ) + 1) = (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) := by first | (push_cast; done) | (push_cast; ring) | simp
    rw [hk]
    exact hreal _
  have hEq := (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ 0) hfreq
  exact fun z => hEq (Set.mem_univ z)

theorem q8_entire_zero_ae_param {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (G : ℂ → S → ℂ) (hG : ∀ s, Differentiable ℂ (fun z => G z s))
    (h : ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)), G (p.2 : ℂ) p.1 = 0) :
    ∀ᵐ s ∂μ, ∀ z, G z s = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with s hs
  exact q8_entire_zero_of_ae_real (fun z => G z s) (hG s) hs

end Q8S4p


/-! ## Q9 (Session 36): R2.H2.R1 as lint-compliant theorems (the standalone file
~/oma/work/ym/bc3/R2.H2.R1.lean is rejected by the lint only because "R2.H2" is not a known target).
`hx` = H2extra (measurability in space + locally uniform temperate growth of `continuation`),
`hs` = the analytic step. Conclusion: this file's `H2`. -/
section Q9
theorem q9_R1_main
    (hx : ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
      T.Properties order →
    ∀ (n : ℕ) (v : Fin n → T.Tag),
          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            ∀ s : (Fin n → YangMills.Space), (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hs : ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
      T.Properties order →
      (∀ (n : ℕ) (v : Fin n → T.Tag),
          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            ∀ s : (Fin n → YangMills.Space), (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) →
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
      ∀ ψ : T.H.carrier, (T.theory.energyMomentum.diagonal ψ).map time (Ioo 0 m) = 0) :
    H2 := by
  intro g C order T hP m hm hcl
  exact hs g C order T hP (hx g C order T hP) m hm hcl

/-- Non-vacuity at n = 0: H2extra's clause holds for every hierarchy. -/
theorem q9_growth_n0 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 0 → T.Tag) :
    (∀ z : Fin 0 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin 0 → YangMills.Space) => T.continuation v z s)) ∧
    ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 0 → ℂ, (∀ i, ‖z i‖ ≤ R) →
      (∀ i j : Fin 0, i < j → δ ≤ (z j).im - (z i).im) →
      ∀ s : (Fin 0 → YangMills.Space), (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N) := by
  refine ⟨fun z _ => ?_, ?_⟩
  · first
    | exact Subsingleton.measurable
    | exact measurable_of_countable _
  · intro R
    refine ⟨‖T.continuation v Fin.elim0 Fin.elim0‖, 0, ?_⟩
    intro δ _ _ z _ _ s _
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    have hs : s = Fin.elim0 := Subsingleton.elim _ _
    subst hz; subst hs
    first
    | simp
    | (rw [neg_zero, Real.rpow_zero, mul_one])
end Q9


/-! ## Session 41: Euclidean (`root`) uniqueness of `continuation` at n = 1.
Scratch theorem only (not a hypothesis): the selected Euclidean 1-point correlation determines
`continuation` on all of `orderedTube 1 = ℂ`, via the identity theorem on the imaginary axis. -/
section Q41

theorem q41_imag_zero (h : ℂ → ℂ) (hh : Differentiable ℂ h)
    (hz : ∀ t : ℝ, h ((t : ℂ) * Complex.I) = 0) : ∀ z, h z = 0 := by
  have hk : Differentiable ℂ (fun w : ℂ => h (w * Complex.I)) :=
    hh.comp (differentiable_id.mul_const _)
  have h0 := q8_entire_zero_of_ae_real (fun w => h (w * Complex.I)) hk (Filter.Eventually.of_forall hz)
  intro z
  have e : z = -z * Complex.I * Complex.I := by linear_combination z * Complex.I_sq
  have h1 : h (-z * Complex.I * Complex.I) = 0 := h0 (-z * Complex.I)
  rwa [← e] at h1

theorem q41_n1_euclid_unique {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) (v : Fin 1 → T.Tag) (v' : Fin 1 → T'.Tag)
    (hE : ∀ x : Points 1, T.correlation (some T.selected) v x = T'.correlation (some T'.selected) v' x) :
    (fun (z : ℂ) (s : Space) => T.continuation v (fun _ => z) (fun _ => s)) =
      (fun (z : ℂ) (s : Space) => T'.continuation v' (fun _ => z) (fun _ => s)) := by
  obtain ⟨Φ, -, hΦ⟩ := q7_points1_equiv
  funext z s
  show T.continuation v (fun _ => z) (fun _ => s) = T'.continuation v' (fun _ => z) (fun _ => s)
  have key : ∀ t : ℝ, T.continuation v (fun _ => (t : ℂ) * Complex.I) (fun _ => s) =
      T'.continuation v' (fun _ => (t : ℂ) * Complex.I) (fun _ => s) := by
    intro t
    obtain ⟨x, hx2⟩ : ∃ x : Points 1, Φ x = (t, s) := ⟨Φ.symm (t, s), Φ.apply_symm_apply _⟩
    rw [hΦ] at hx2
    have ht : time (x.ofLp 0) = t := (Prod.ext_iff.mp hx2).1
    have hs : spatial (x.ofLp 0) = s := (Prod.ext_iff.mp hx2).2
    have hI : Hierarchy.imaginaryTimes x = fun _ => (t : ℂ) * Complex.I := by
      funext i
      rw [Subsingleton.elim i 0]
      first
        | (simp only [Hierarchy.imaginaryTimes, ht])
        | (show ((time (x.ofLp 0) : ℝ) : ℂ) * Complex.I = _; rw [ht])
    have hS : Hierarchy.spatialPoints x = fun _ => s := by
      funext i
      rw [Subsingleton.elim i 0]
      first
        | (simp only [Hierarchy.spatialPoints, hs])
        | (show spatial (x.ofLp 0) = _; rw [hs])
    have r1 := hR.root v x (fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _))
    have r2 := hR'.root v' x (fun i j hij => absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _))
    rw [hI, hS] at r1 r2
    rw [r1, r2]
    exact hE x
  have hdiff : Differentiable ℂ (fun w : ℂ => T.continuation v (fun _ => w) (fun _ => s) -
      T'.continuation v' (fun _ => w) (fun _ => s)) :=
    (q7_entire_slice T hR v s).sub (q7_entire_slice T' hR' v' s)
  have h0 := q41_imag_zero _ hdiff (fun t => sub_eq_zero.mpr (key t)) z
  exact sub_eq_zero.mp h0

/-- Any n: equal selected Euclidean correlations (at time-ordered points) give equal
continuations at every Euclidean point (purely imaginary ordered times, any spatial config). -/
theorem q41_euclid_eq {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (hE : ∀ x : Points n, StrictMono (fun i => time (x.ofLp i)) →
      T.correlation (some T.selected) v x = T'.correlation (some T'.selected) v' x)
    (t : Fin n → ℝ) (ht : StrictMono t) (s : Fin n → Space) :
    T.continuation v (fun i => (t i : ℂ) * Complex.I) s =
      T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s := by
  obtain ⟨ψL, hψ⟩ := q7_psiL
  let x : Points n := WithLp.toLp 2 (fun i => ψL.symm (t i, s i))
  have hts : ∀ i, time (x.ofLp i) = t i ∧ spatial (x.ofLp i) = s i := by
    intro i
    have hp := hψ (ψL.symm (t i, s i))
    rw [ψL.apply_symm_apply] at hp
    exact ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
  have hmono : StrictMono (fun i => time (x.ofLp i)) := by
    intro i j hij
    show time (x.ofLp i) < time (x.ofLp j)
    rw [(hts i).1, (hts j).1]
    exact ht hij
  have e1 : Hierarchy.imaginaryTimes x = fun i => (t i : ℂ) * Complex.I := by
    funext i
    show ((time (x.ofLp i) : ℝ) : ℂ) * Complex.I = _
    rw [(hts i).1]
  have e2 : Hierarchy.spatialPoints x = s := by
    funext i
    show spatial (x.ofLp i) = _
    rw [(hts i).2]
  rw [← e1, ← e2, hR.root v x (by
      intro i j hij
      show time (x.ofLp i) < time (x.ofLp j)
      exact hmono hij),
    hR'.root v' x (by
      intro i j hij
      show time (x.ofLp i) < time (x.ofLp j)
      exact hmono hij)]
  exact hE x hmono

/-- n = 2: equal selected Euclidean 2-point correlations force equal continuations on the whole
ordered tube (identity theorem in shear coordinates, via `q8_tube_zero`). -/
theorem q41_n2_euclid_unique {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (hE : ∀ x : Points 2, StrictMono (fun i => time (x.ofLp i)) →
      T.correlation (some T.selected) v x = T'.correlation (some T'.selected) v' x)
    (s : Fin 2 → Space) :
    ∀ z ∈ Hierarchy.orderedTube 2, T.continuation v z s = T'.continuation v' z s := by
  have hH : DifferentiableOn ℂ (fun z => T.continuation v z s - T'.continuation v' z s)
      (Hierarchy.orderedTube 2) := (hR.analytic v s).sub (hR'.analytic v' s)
  have h0 := q8_tube_zero _ hH (by
    intro ζ w hζ hw hwim
    have hpt : (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) =
        fun i => (((![ζ.im - w.im, ζ.im + w.im] : Fin 2 → ℝ) i : ℝ) : ℂ) * Complex.I := by
      funext i
      fin_cases i <;> apply Complex.ext <;> simp [hζ, hw] <;> ring
    have hm : StrictMono (![ζ.im - w.im, ζ.im + w.im] : Fin 2 → ℝ) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      first
        | (simp; linarith)
        | (show ζ.im - w.im < ζ.im + w.im; linarith)
    show T.continuation v (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s -
      T'.continuation v' (fun i => ζ + (![-1, 1] : Fin 2 → ℂ) i * w) s = 0
    rw [hpt, sub_eq_zero]
    exact q41_euclid_eq T T' hR hR' v v' hE _ hm s)
  intro z hz
  have h01 : (z 0).im < (z 1).im := hz (show (0 : Fin 2) < 1 by decide)
  have hz' : z = fun i => (z 0 + z 1) / 2 + (![-1, 1] : Fin 2 → ℂ) i * ((z 1 - z 0) / 2) := by
    funext i
    fin_cases i
    · first
        | (simp; ring)
        | ring
        | (show z 0 = (z 0 + z 1) / 2 + (-1) * ((z 1 - z 0) / 2); ring)
    · first
        | (simp; ring)
        | ring
        | (show z 1 = (z 0 + z 1) / 2 + 1 * ((z 1 - z 0) / 2); ring)
  have hw : 0 < ((z 1 - z 0) / 2).im := by
    first
      | (simp; linarith)
      | (rw [Complex.div_ofNat_im, Complex.sub_im]; linarith)
      | (norm_num; linarith)
  have h1 := h0 ((z 0 + z 1) / 2) ((z 1 - z 0) / 2) hw
  rw [← hz'] at h1
  exact sub_eq_zero.mp h1

end Q41

/-! ### Session 42: Euclidean uniqueness of `continuation` for EVERY n.
Induction over coordinates: free coordinate k while the later ones stay purely imaginary; in the
freed variable use the 1-D identity theorem on the connected component (inside the open slice of
the tube) of the horizontal line through the point. No several-variable identity theorem needed. -/
section Q42
open Filter Topology

theorem q42_tube_open (n : ℕ) : IsOpen (Hierarchy.orderedTube n) := by
  have he : Hierarchy.orderedTube n =
      ⋂ i : Fin n, ⋂ j : Fin n, {z : Fin n → ℂ | i < j → (z i).im < (z j).im} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
  rw [he]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · simp only [hij, true_implies, forall_const]
    exact isOpen_lt (Complex.continuous_im.comp (continuous_apply i))
      (Complex.continuous_im.comp (continuous_apply j))
  · first
      | (simp only [hij, false_implies, Set.setOf_true]; exact isOpen_univ)
      | (simp [hij])

theorem q42_update_differentiable {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    Differentiable ℂ (fun w : ℂ => Function.update z k w) := by
  refine differentiable_pi.2 fun i => ?_
  by_cases h : i = k
  · subst h
    first
      | (simp only [Function.update_self]; exact differentiable_id)
      | (simp only [Function.update_same]; exact differentiable_id)
      | (simp; exact differentiable_id')
      | fun_prop
  · simp only [Function.update_of_ne h]
    exact differentiable_const (z i)

theorem q42_update_im {n : ℕ} (z : Fin n → ℂ) (k : Fin n) (w : ℂ) (hw : w.im = (z k).im) (i : Fin n) :
    (Function.update z k w i).im = (z i).im := by
  by_cases h : i = k
  · subst h
    first
      | (simp only [Function.update_self]; exact hw)
      | (simp only [Function.update_same]; exact hw)
      | simpa using hw
  · simp only [Function.update_of_ne h]

/-- A function holomorphic on `orderedTube n` vanishing at all Euclidean (purely imaginary,
time-ordered) points vanishes on the whole tube. -/
theorem q42_tube_zero {n : ℕ} (H : (Fin n → ℂ) → ℂ)
    (hH : DifferentiableOn ℂ H (Hierarchy.orderedTube n))
    (h0 : ∀ t : Fin n → ℝ, StrictMono t → H (fun i => (t i : ℂ) * Complex.I) = 0) :
    ∀ z ∈ Hierarchy.orderedTube n, H z = 0 := by
  have key : ∀ k : ℕ, ∀ z ∈ Hierarchy.orderedTube n,
      (∀ i : Fin n, k ≤ i.val → (z i).re = 0) → H z = 0 := by
    intro k
    induction k with
    | zero =>
      intro z hz hre
      have hzE : z = fun i => (((z i).im : ℝ) : ℂ) * Complex.I := by
        funext i
        apply Complex.ext <;> simp [hre i (Nat.zero_le _)]
      rw [hzE]
      exact h0 (fun i => (z i).im) hz
    | succ k ih =>
      intro z hz hre
      by_cases hk : k < n
      · let kk : Fin n := ⟨k, hk⟩
        let S : Set ℂ := (fun w : ℂ => Function.update z kk w) ⁻¹' Hierarchy.orderedTube n
        have hSopen : IsOpen S :=
          (q42_tube_open n).preimage (q42_update_differentiable z kk).continuous
        have hline : ∀ w : ℂ, w.im = (z kk).im → w ∈ S := by
          intro w hw
          show StrictMono (fun i => (Function.update z kk w i).im)
          intro i j hij
          show (Function.update z kk w i).im < (Function.update z kk w j).im
          rw [q42_update_im z kk w hw i, q42_update_im z kk w hw j]
          exact hz hij
        let c : ℂ := (((z kk).im : ℝ) : ℂ) * Complex.I
        have hcim : c.im = (z kk).im := by simp [c]
        have hcre : c.re = 0 := by simp [c]
        let L : Set ℂ := (fun t : ℝ => (t : ℂ) + c) '' Set.univ
        have hLpre : IsPreconnected L :=
          isPreconnected_univ.image _ (Complex.continuous_ofReal.add continuous_const).continuousOn
        have hLS : L ⊆ S := by
          rintro _ ⟨t, -, rfl⟩
          exact hline _ (by simp [hcim])
        have hcL : c ∈ L := ⟨0, Set.mem_univ _, by simp⟩
        have hzL : z kk ∈ L := ⟨(z kk).re, Set.mem_univ _, by
          apply Complex.ext <;> simp [c]⟩
        let U : Set ℂ := connectedComponentIn S c
        have hUopen : IsOpen U := hSopen.connectedComponentIn
        have hUpre : IsPreconnected U := isPreconnected_connectedComponentIn
        have hcU : c ∈ U := mem_connectedComponentIn (hLS hcL)
        have hzU : z kk ∈ U := hLpre.subset_connectedComponentIn hcL hLS hzL
        have hUS : U ⊆ S := connectedComponentIn_subset S c
        have hdS : DifferentiableOn ℂ (fun w : ℂ => H (Function.update z kk w)) S :=
          hH.comp (q42_update_differentiable z kk).differentiableOn (fun w hw => hw)
        have hd : DifferentiableOn ℂ (fun w : ℂ => H (Function.update z kk w)) U := hdS.mono hUS
        have hfreqRe : ∃ᶠ w in 𝓝[≠] c, ((w.re : ℝ) : ℂ) = 0 :=
          q8_freq_vertical (fun w => ((w.re : ℝ) : ℂ)) c (fun ρ _ _ => by simp [hcre])
        have hevS : ∀ᶠ w in 𝓝[≠] c, w ∈ S :=
          eventually_nhdsWithin_of_eventually_nhds (hSopen.mem_nhds (hLS hcL))
        have hfreq : ∃ᶠ w in 𝓝[≠] c, (fun w : ℂ => H (Function.update z kk w)) w = 0 := by
          refine (hfreqRe.and_eventually hevS).mono ?_
          rintro w ⟨hw0, hwS⟩
          have hwre : w.re = 0 := by exact_mod_cast hw0
          refine ih _ hwS ?_
          intro i hi
          by_cases h : i = kk
          · rw [h]
            first
              | (simp only [Function.update_self]; exact hwre)
              | (simp only [Function.update_same]; exact hwre)
              | simpa using hwre
          · rw [Function.update_of_ne h]
            refine hre i ?_
            have hne : i.val ≠ k := fun he => h (Fin.ext he)
            omega
        have hEq := (hd.analyticOnNhd hUopen).eqOn_zero_of_preconnected_of_frequently_eq_zero
          hUpre hcU hfreq
        have h1 := hEq hzU
        first
          | (simp only [Function.update_eq_self, Pi.zero_apply] at h1; exact h1)
          | simpa using h1
      · refine ih z hz fun i hi => hre i ?_
        exact absurd (lt_of_le_of_lt hi i.isLt) hk
  intro z hz
  exact key n z hz fun i hi => absurd i.isLt (not_lt.2 hi)

/-- Every n: equal selected Euclidean n-point correlations (at time-ordered points) force equal
continuations on the whole ordered tube, for every spatial configuration. -/
theorem q42_euclid_unique {g : GaugeGroup} {C : WilsonFamily g} (T T' : Hierarchy C)
    (hR : T.Reconstructed) (hR' : T'.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (v' : Fin n → T'.Tag)
    (hE : ∀ x : Points n, StrictMono (fun i => time (x.ofLp i)) →
      T.correlation (some T.selected) v x = T'.correlation (some T'.selected) v' x)
    (s : Fin n → Space) :
    ∀ z ∈ Hierarchy.orderedTube n, T.continuation v z s = T'.continuation v' z s := by
  have hH : DifferentiableOn ℂ (fun z => T.continuation v z s - T'.continuation v' z s)
      (Hierarchy.orderedTube n) := (hR.analytic v s).sub (hR'.analytic v' s)
  intro z hz
  have h := q42_tube_zero _ hH (fun t ht => by
    show T.continuation v (fun i => (t i : ℂ) * Complex.I) s -
      T'.continuation v' (fun i => (t i : ℂ) * Complex.I) s = 0
    rw [sub_eq_zero]
    exact q41_euclid_eq T T' hR hR' v v' hE t ht s) z hz
  exact sub_eq_zero.mp h

end Q42


/-! ## Q9b (Session 44): revised candidate R2.H2.R1-v2 as lint-compliant theorems.
(A) = WEAKER growth hypothesis than Q9's: measurability in space on the tube (as Q9 after the Q10 fix) plus a
locally uniform LOCAL-L1-in-space bound, polynomial in the inverse imaginary separation δ (Q9 asked a pointwise bound).
`q9b_pointwise_imp_L1` proves Q9's clause ⇒ (A), so (A) is implied by Q9's H2extra.
(B) = the analytic step "(A) ⇒ this file's H2". Conclusion of `q9b_R1v2_main`: this file's `H2`. -/
section Q9b
open MeasureTheory

theorem q9b_R1v2_main
    (hA : ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
      T.Properties order →
    ∀ (n : ℕ) (v : Fin n → T.Tag),
          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            IntegrableOn (fun s : (Fin n → YangMills.Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
            ∫ s in {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hB : ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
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
      ∀ ψ : T.H.carrier, (T.theory.energyMomentum.diagonal ψ).map time (Ioo 0 m) = 0) :
    H2 := by
  intro g C order T hP m hm hcl
  exact hB g C order T hP (hA g C order T hP) m hm hcl

/-- (A) is WEAKER than Q9's pointwise clause (same T, n, v). -/
theorem q9b_pointwise_imp_L1 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (n : ℕ) (v : Fin n → T.Tag) :
    (          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            ∀ s : (Fin n → YangMills.Space), (∀ i, ‖s i‖ ≤ R) → ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) →
    (          (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin n → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
            IntegrableOn (fun s : (Fin n → YangMills.Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
            ∫ s in {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) := by
  rintro ⟨hmeas, hb⟩
  refine ⟨hmeas, fun R => ?_⟩
  obtain ⟨K, N, hK⟩ := hb R
  have hBm : MeasurableSet {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R} := by
    have hc : IsClosed {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    exact hc.measurableSet
  have hBf : volume {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R} < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (s := {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R})
      (t := Metric.closedBall (0 : Fin n → YangMills.Space) |R|) ?_) measure_closedBall_lt_top
    intro s hs
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun i => (hs i).trans (le_abs_self R)
  refine ⟨max K 0 * volume.real {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, N, ?_⟩
  intro δ hδ hδ1 z hz hsep
  have hmono : StrictMono (fun i => (z i).im) := fun i j hij => by
    have := hsep i j hij
    show (z i).im < (z j).im
    linarith
  have hbd : ∀ s ∈ {s : Fin n → YangMills.Space | ∀ i, ‖s i‖ ≤ R},
      ‖T.continuation v z s‖ ≤ max K 0 * δ ^ (-N) := fun s hs =>
    (hK δ hδ hδ1 z hz hsep s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _))
  have hint : IntegrableOn (fun s : (Fin n → YangMills.Space) => T.continuation v z s)
      {s | ∀ i, ‖s i‖ ≤ R} :=
    Measure.integrableOn_of_bounded hBf.ne (hmeas z hmono).aestronglyMeasurable
      (ae_restrict_of_forall_mem hBm hbd)
  refine ⟨hint, ?_⟩
  have hconst : IntegrableOn (fun _ : (Fin n → YangMills.Space) => max K 0 * δ ^ (-N))
      {s | ∀ i, ‖s i‖ ≤ R} := integrableOn_const hBf.ne
  refine (setIntegral_mono_on hint.norm hconst hBm hbd).trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul]
  ring

/-- Non-vacuity at n = 0: (A) holds for every hierarchy (from Q9's `q9_growth_n0`). -/
theorem q9b_A_n0 {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 0 → T.Tag) :
    (          (∀ z : Fin 0 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : (Fin 0 → YangMills.Space) => T.continuation v z s)) ∧
          ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 0 → ℂ, (∀ i, ‖z i‖ ≤ R) →
            (∀ i j : Fin 0, i < j → δ ≤ (z j).im - (z i).im) →
            IntegrableOn (fun s : (Fin 0 → YangMills.Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
            ∫ s in {s : Fin 0 → YangMills.Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N)) :=
  q9b_pointwise_imp_L1 T 0 v (q9_growth_n0 T v)
end Q9b


/-! ## B2 (Session 47, 6 Dec 2026): bounded spectral projections.
Axioms of `EnergyMomentumMeasure` used: `intersection` (with left = right, gives idempotence),
`selfAdjoint`, and for the diagonal form `diagonalIdentity`. All three are stated only for
MEASURABLE sets, so the norm bound is proved for measurable sets; `b2_nonmeasurable_free` shows
that the axioms put NO constraint on `projection s` for non-measurable `s`. -/
section B2

theorem b2_projection_idem {H : HilbertSpace} (E : EnergyMomentumMeasure H) {s : Set Spacetime}
    (hs : MeasurableSet s) : (E.projection s).comp (E.projection s) = E.projection s := by
  rw [E.intersection hs hs, Set.inter_self]

theorem b2_norm_projection_apply_sq {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {s : Set Spacetime} (hs : MeasurableSet s) (x : H.carrier) :
    ‖E.projection s x‖ ^ 2 = RCLike.re (inner ℂ x (E.projection s x)) := by
  have h1 : inner ℂ (E.projection s x) (E.projection s x) = inner ℂ x (E.projection s x) := by
    calc inner ℂ (E.projection s x) (E.projection s x)
        = inner ℂ ((E.projection s).adjoint x) (E.projection s x) := by rw [E.selfAdjoint hs]
      _ = inner ℂ x (E.projection s (E.projection s x)) :=
          ContinuousLinearMap.adjoint_inner_left (E.projection s) (E.projection s x) x
      _ = inner ℂ x (E.projection s x) := by
          rw [← ContinuousLinearMap.comp_apply, b2_projection_idem E hs]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), h1]

/-- B2: every spectral projection of a measurable set is a contraction. -/
theorem b2_norm_projection_le_one {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {s : Set Spacetime} (hs : MeasurableSet s) : ‖E.projection s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  have h := b2_norm_projection_apply_sq E hs x
  have h2 := re_inner_le_norm (𝕜 := ℂ) x (E.projection s x)
  have h3 := norm_nonneg (E.projection s x)
  have h4 := norm_nonneg x
  rw [one_mul]
  nlinarith

/-- B2, diagonal form: ‖P(s) x‖² = μ_x(s). -/
theorem b2_norm_sq_eq_diagonal {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {s : Set Spacetime} (hs : MeasurableSet s) (x : H.carrier) :
    ‖E.projection s x‖ ^ 2 = (E.diagonal x).real s := by
  rw [b2_norm_projection_apply_sq E hs x, ← E.diagonalIdentity hs x]
  exact Complex.ofReal_re _

open Classical in
/-- B2 finding: the axioms do not constrain `projection` on non-measurable sets. Any
`EnergyMomentumMeasure` can be changed to an arbitrary operator `c` there (e.g. `2 • id`),
keeping all axioms and the same `diagonal`. So `‖projection s‖ ≤ 1` for ALL `s` is not derivable. -/
theorem b2_nonmeasurable_free {H : HilbertSpace} (E : EnergyMomentumMeasure H) (c : H.Operator) :
    ∃ E' : EnergyMomentumMeasure H,
      (∀ s, MeasurableSet s → E'.projection s = E.projection s) ∧
      (∀ s, ¬ MeasurableSet s → E'.projection s = c) ∧ E'.diagonal = E.diagonal := by
  refine ⟨{ projection := fun s => if MeasurableSet s then E.projection s else c
            empty := by simpa only [MeasurableSet.empty, ↓reduceIte] using E.empty
            univ := by simpa only [MeasurableSet.univ, ↓reduceIte] using E.univ
            intersection := fun hl hr => by
              simpa only [hl, hr, hl.inter hr, ↓reduceIte] using E.intersection hl hr
            selfAdjoint := fun hr => by simpa only [hr, ↓reduceIte] using E.selfAdjoint hr
            countablyAdditive := fun regions hm hd x => by
              simpa only [hm, MeasurableSet.iUnion hm, ↓reduceIte] using
                E.countablyAdditive regions hm hd x
            diagonal := E.diagonal
            finite := E.finite
            diagonalIdentity := fun hr x => by
              simpa only [hr, ↓reduceIte] using E.diagonalIdentity hr x }, ?_, ?_, rfl⟩
  · intro s hs
    exact if_pos hs
  · intro s hs
    exact if_neg hs

end B2

section FiniteCutoff
open Filter Topology

/-- The running clause forces the bare coupling past every bound: eventually in the cutoff,
uniformly in the volume, `β0 < beta N p`. So a strong-coupling regime `beta < β0` can hold at
only finitely many cutoffs of a regular Wilson family. -/
theorem cutoff_beta_eventually_gt {g : GaugeGroup} (C : WilsonFamily g) (h : WilsonRegularity C)
    (β0 : ℝ) : ∀ᶠ N in atTop, ∀ p, β0 < C.beta N p := by
  obtain ⟨s, hs, hr⟩ := h.running
  have hrun := hr (s / 2) (by linarith)
  have h1 : Tendsto (fun N => ((C.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have hL : Tendsto (fun N => Real.log ((C.mesh N)⁻¹)) atTop atTop :=
    Filter.Tendsto.congr (fun N => by simp [WilsonFamily.mesh]) (Real.tendsto_log_atTop.comp h1)
  filter_upwards [hrun, hL.eventually_gt_atTop (max 0 (2 * β0 / s))] with N hN hLN p
  have hpos : 0 < Real.log ((C.mesh N)⁻¹) := lt_of_le_of_lt (le_max_left _ _) hLN
  have h4 : 2 * β0 / s < Real.log ((C.mesh N)⁻¹) := lt_of_le_of_lt (le_max_right _ _) hLN
  rw [div_lt_iff₀ hs] at h4
  have h2 := hN p
  rw [abs_lt] at h2
  have h3 : s / 2 < C.beta N p / Real.log ((C.mesh N)⁻¹) := by linarith [h2.1]
  rw [lt_div_iff₀ hpos] at h3
  linarith

/-- Changing the bare couplings at finitely many cutoffs does not change `Converges`:
the lattice enters the continuum statement only through limits in the cutoff. -/
theorem cutoff_converges_iff {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p) (order : ℕ → ℕ)
    (u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) :
    C.Converges order u ↔ ({ C with beta := β' } : WilsonFamily g).Converges order u := by
  have hsm : ∀ N, N0 ≤ N → ∀ p n (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n),
      ({ C with beta := β' } : WilsonFamily g).smear N p v t = C.smear N p v t := by
    intro N hN p n v t
    simp only [WilsonFamily.smear, WilsonFamily.finiteMoment, hβ N p hN]
    rfl
  constructor
  · intro h n v t
    obtain ⟨hs, row, hrow, hlim⟩ := h n v t
    refine ⟨hs, row, fun p hp => ?_, hlim⟩
    exact (hrow p hp).congr' (eventually_atTop.2 ⟨N0, fun N hN => (hsm N hN p n v t).symm⟩)
  · intro h n v t
    obtain ⟨hs, row, hrow, hlim⟩ := h n v t
    refine ⟨hs, row, fun p hp => ?_, hlim⟩
    exact (hrow p hp).congr' (eventually_atTop.2 ⟨N0, fun N hN => hsm N hN p n v t⟩)

end FiniteCutoff

section FiniteCutoffTarget
open Filter Topology

/-- Changing the bare couplings at finitely many cutoffs does not change `WilsonRegularity`:
`running` is an eventual statement in the cutoff, and the other clauses do not mention `beta`. -/
theorem cutoff_regularity_iff {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p) :
    WilsonRegularity C ↔ WilsonRegularity ({ C with beta := β' } : WilsonFamily g) := by
  have hrun : ∀ s ε : ℝ,
      (∀ᶠ N : ℕ in atTop, ∀ p, |C.beta N p / Real.log (C.mesh N)⁻¹ - s| < ε) ↔
      (∀ᶠ N : ℕ in atTop, ∀ p, |β' N p / Real.log (C.mesh N)⁻¹ - s| < ε) := by
    intro s ε
    apply eventually_congr
    filter_upwards [eventually_ge_atTop N0] with N hN
    exact forall_congr' fun p => by rw [hβ N p hN]
  constructor
  · intro h
    obtain ⟨s, hs, hr⟩ := h.running
    exact ⟨⟨s, hs, fun ε hε => (hrun s ε).1 (hr ε hε)⟩, h.continuous, h.invariant, h.localSupport⟩
  · intro h
    obtain ⟨s, hs, hr⟩ := h.running
    exact ⟨⟨s, hs, fun ε hε => (hrun s ε).2 (hr ε hε)⟩, h.continuous, h.invariant, h.localSupport⟩

/-- One direction of finite-cutoff invariance of the target body: a regular family with an
ordered hierarchy having `Properties`, curvature content, a stress tensor and a positive mass gap
stays such after the bare couplings are changed at finitely many cutoffs. -/
theorem cutoff_target_of {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p) :
    (WilsonRegularity C ∧ ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory) →
    (WilsonRegularity ({ C with beta := β' } : WilsonFamily g) ∧ ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy ({ C with beta := β' } : WilsonFamily g), T.Properties order ∧
        HasCurvatureFieldContent T ∧ HasTranslationStressTensor T ∧
        PositiveFiniteMassGap T.theory) := by
  rintro ⟨hreg, order, hord, T, hP, hcurv, hstress, hgap⟩
  refine ⟨(cutoff_regularity_iff C β' N0 hβ).1 hreg, order, hord, { T with }, ?_, hcurv, hstress, hgap⟩
  refine ⟨(cutoff_converges_iff C β' N0 hβ order _).1 hP.wilson, ?_, ?_, ?_⟩
  · exact { hP.reconstruction with }
  · exact { hP.ope with }
  · exact { hP.nonfree with }

/-- Finite-cutoff invariance of the target body: for a fixed family `C`, the conclusion of the
mass-gap target holds for `C` iff it holds for `C` with the bare couplings changed at finitely many
cutoffs. So no statement about finitely many lattice cutoffs can decide the target. -/
theorem cutoff_target_iff {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p) :
    (WilsonRegularity C ∧ ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory) ↔
    (WilsonRegularity ({ C with beta := β' } : WilsonFamily g) ∧ ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy ({ C with beta := β' } : WilsonFamily g), T.Properties order ∧
        HasCurvatureFieldContent T ∧ HasTranslationStressTensor T ∧
        PositiveFiniteMassGap T.theory) :=
  ⟨cutoff_target_of C β' N0 hβ,
    cutoff_target_of ({ C with beta := β' } : WilsonFamily g) C.beta N0
      (fun N p h => (hβ N p h).symm)⟩

end FiniteCutoffTarget

section FiniteCutoffInsertion
open Filter Topology

/-- Changing the bare couplings AND the lattice insertions at finitely many cutoffs does not change
`Converges`. -/
theorem cutoff2_converges_iff {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ)
    (ins' : (N p : ℕ) → C.Token → Site (C.period p * C.denominator N) →
      Configuration g (C.period p * C.denominator N) → ℂ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p)
    (hins : ∀ N p, N0 ≤ N → ∀ v x U, ins' N p v x U = C.insertion N p v x U)
    (order : ℕ → ℕ) (u : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) :
    C.Converges order u ↔
      ({ C with beta := β', insertion := ins' } : WilsonFamily g).Converges order u := by
  have hsm : ∀ N, N0 ≤ N → ∀ p n (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n),
      ({ C with beta := β', insertion := ins' } : WilsonFamily g).smear N p v t =
        C.smear N p v t := by
    intro N hN p n v t
    simp only [WilsonFamily.smear, WilsonFamily.finiteMoment, hβ N p hN, hins N p hN]
    try rfl
  constructor
  · intro h n v t
    obtain ⟨hs, row, hrow, hlim⟩ := h n v t
    refine ⟨hs, row, fun p hp => ?_, hlim⟩
    exact (hrow p hp).congr' (eventually_atTop.2 ⟨N0, fun N hN => (hsm N hN p n v t).symm⟩)
  · intro h n v t
    obtain ⟨hs, row, hrow, hlim⟩ := h n v t
    refine ⟨hs, row, fun p hp => ?_, hlim⟩
    exact (hrow p hp).congr' (eventually_atTop.2 ⟨N0, fun N hN => hsm N hN p n v t⟩)

/-- Regularity survives a change of couplings and insertions at finitely many cutoffs, provided
the new insertions at the changed cutoffs `N < N0` are continuous, gauge invariant and local
(with their own stencil; the new stencil is the union of the two). -/
theorem cutoff2_regularity {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ)
    (ins' : (N p : ℕ) → C.Token → Site (C.period p * C.denominator N) →
      Configuration g (C.period p * C.denominator N) → ℂ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p)
    (hins : ∀ N p, N0 ≤ N → ∀ v x U, ins' N p v x U = C.insertion N p v x U)
    (hcont : ∀ N p v x, N < N0 → Continuous (ins' N p v x))
    (hinv : ∀ N p v x (t : Site (C.period p * C.denominator N) → g.image) U, N < N0 →
      ins' N p v x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) = ins' N p v x U)
    (hloc : ∀ v : C.Token, ∃ stencil : Finset (Axis → ℤ), ∀ N p
      (x : Site (C.period p * C.denominator N)), N < N0 →
      ∀ U V, (∀ e, e.1 ∈ stencil.image (fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) →
        e.1 + Pi.single e.2 1 ∈ stencil.image (fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) →
          U e = V e) → ins' N p v x U = ins' N p v x V)
    (h : WilsonRegularity C) :
    WilsonRegularity ({ C with beta := β', insertion := ins' } : WilsonFamily g) := by
  obtain ⟨s, hs, hr⟩ := h.running
  refine ⟨⟨s, hs, fun ε hε => ?_⟩, fun N p v x => ?_, fun N p v x t U => ?_, fun v => ?_⟩
  · filter_upwards [hr ε hε, eventually_ge_atTop N0] with N h1 hN p
    have h2 := h1 p
    rw [← hβ N p hN] at h2
    exact h2
  · by_cases hN : N0 ≤ N
    · have he : ins' N p v x = C.insertion N p v x := funext fun U => hins N p hN v x U
      show Continuous (ins' N p v x)
      rw [he]
      exact h.continuous N p v x
    · exact hcont N p v x (not_le.1 hN)
  · show ins' N p v x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) = ins' N p v x U
    by_cases hN : N0 ≤ N
    · rw [hins N p hN v x, hins N p hN v x]
      exact h.invariant N p v x t U
    · exact hinv N p v x t U (not_le.1 hN)
  · obtain ⟨S, hS⟩ := h.localSupport v
    obtain ⟨S', hS'⟩ := hloc v
    refine ⟨S ∪ S', fun N p x U V hUV => ?_⟩
    show ins' N p v x U = ins' N p v x V
    by_cases hN : N0 ≤ N
    · rw [hins N p hN v x, hins N p hN v x]
      exact hS N p x U V (fun e h1 h2 =>
        hUV e (Finset.image_subset_image Finset.subset_union_left h1)
          (Finset.image_subset_image Finset.subset_union_left h2))
    · exact hS' N p x (not_le.1 hN) U V (fun e h1 h2 =>
        hUV e (Finset.image_subset_image Finset.subset_union_right h1)
          (Finset.image_subset_image Finset.subset_union_right h2))

/-- Finite-cutoff invariance of the target body under changes of couplings and insertions: the
conclusion of the mass-gap target for `C` passes to the family whose couplings and insertions are
changed at the cutoffs `N < N0`, as long as the new insertions there are continuous, gauge invariant
and local. (The converse is the same theorem with the roles of the two families swapped.) -/
theorem cutoff2_target_of {g : GaugeGroup} (C : WilsonFamily g) (β' : ℕ → ℕ → ℝ)
    (ins' : (N p : ℕ) → C.Token → Site (C.period p * C.denominator N) →
      Configuration g (C.period p * C.denominator N) → ℂ) (N0 : ℕ)
    (hβ : ∀ N p, N0 ≤ N → β' N p = C.beta N p)
    (hins : ∀ N p, N0 ≤ N → ∀ v x U, ins' N p v x U = C.insertion N p v x U)
    (hcont : ∀ N p v x, N < N0 → Continuous (ins' N p v x))
    (hinv : ∀ N p v x (t : Site (C.period p * C.denominator N) → g.image) U, N < N0 →
      ins' N p v x (fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹) = ins' N p v x U)
    (hloc : ∀ v : C.Token, ∃ stencil : Finset (Axis → ℤ), ∀ N p
      (x : Site (C.period p * C.denominator N)), N < N0 →
      ∀ U V, (∀ e, e.1 ∈ stencil.image (fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) →
        e.1 + Pi.single e.2 1 ∈ stencil.image (fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) →
          U e = V e) → ins' N p v x U = ins' N p v x V) :
    (WilsonRegularity C ∧ ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory) →
    (WilsonRegularity ({ C with beta := β', insertion := ins' } : WilsonFamily g) ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy ({ C with beta := β', insertion := ins' } : WilsonFamily g),
        T.Properties order ∧ HasCurvatureFieldContent T ∧ HasTranslationStressTensor T ∧
        PositiveFiniteMassGap T.theory) := by
  rintro ⟨hreg, order, hord, T, hP, hcurv, hstress, hgap⟩
  refine ⟨cutoff2_regularity C β' ins' N0 hβ hins hcont hinv hloc hreg, order, hord, { T with }, ?_,
    hcurv, hstress, hgap⟩
  refine ⟨(cutoff2_converges_iff C β' ins' N0 hβ hins order _).1 hP.wilson, ?_, ?_, ?_⟩
  · exact { hP.reconstruction with }
  · exact { hP.ope with }
  · exact { hP.nonfree with }

end FiniteCutoffInsertion


/-! ## Camp 3 C4sh: statement-side `hm`/`hΦ` for the n = 2 local-bound transfer (C4zb, C4zm, C4sh). -/

open MeasureTheory

namespace C4zb

variable {S : Type*} [MeasurableSpace S]

/-- **Transfer of a local L¹ bound from `Fin 2 → S` to `S × S`.** -/
theorem bound_prod (μ : Measure S) [SigmaFinite μ] (Ψ : (Fin 2 → S) → ℂ) (P : Set (Fin 2 → S)) {C : ℝ}
    (h : IntegrableOn Ψ P (Measure.pi fun _ => μ) ∧ ∫ s in P, ‖Ψ s‖ ∂(Measure.pi fun _ => μ) ≤ C) :
    IntegrableOn (fun p : S × S => Ψ (MeasurableEquiv.finTwoArrow.symm p))
        (MeasurableEquiv.finTwoArrow.symm ⁻¹' P) (μ.prod μ) ∧
      ∫ p in MeasurableEquiv.finTwoArrow.symm ⁻¹' P, ‖Ψ (MeasurableEquiv.finTwoArrow.symm p)‖ ∂(μ.prod μ) ≤ C := by
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → S) ≃ᵐ S × S).symm
      (μ.prod μ) (Measure.pi fun _ => μ) :=
    (measurePreserving_finTwoArrow μ).symm _
  have he := MeasurableEquiv.measurableEmbedding (MeasurableEquiv.finTwoArrow : (Fin 2 → S) ≃ᵐ S × S).symm
  refine ⟨(hmp.integrableOn_comp_preimage he).2 h.1, ?_⟩
  calc ∫ p in MeasurableEquiv.finTwoArrow.symm ⁻¹' P, ‖Ψ (MeasurableEquiv.finTwoArrow.symm p)‖ ∂(μ.prod μ)
      = ∫ s in P, ‖Ψ s‖ ∂(Measure.pi fun _ => μ) := hmp.setIntegral_preimage_emb he (fun s => ‖Ψ s‖) P
    _ ≤ C := h.2

/-- The preimage of the box `{s | ∀ i, ‖s i‖ ≤ R}` under `finTwoArrow.symm`. -/
lemma preimage_box [Norm S] (R : ℝ) :
    (MeasurableEquiv.finTwoArrow : (Fin 2 → S) ≃ᵐ S × S).symm ⁻¹' {s | ∀ i, ‖s i‖ ≤ R}
      = {p : S × S | ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R} := by
  ext p
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Fin.forall_fin_two]
  first
    | rfl
    | simp [MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo, piFinTwoEquiv]

end C4zb

namespace C4zm

/-- **Carathéodory measurability of the product integrand.** -/
theorem aestronglyMeasurable_integrand {Y : Type*} [MeasurableSpace Y] (Φ : ℝ × ℝ → Y → ℂ)
    (hc : ∀ s, Continuous fun τ => Φ τ s) (hmeas : ∀ τ, Measurable (Φ τ))
    {t : ℝ × ℝ → ℂ} {g : Y → ℂ} (ht : Measurable t) (hg : Measurable g)
    (μ : Measure (ℝ × ℝ)) (ν : Measure Y) :
    AEStronglyMeasurable (fun p : (ℝ × ℝ) × Y => Φ p.1 p.2 * (t p.1 * g p.2)) (μ.prod ν) := by
  have hu : Measurable (Function.uncurry Φ) :=
    measurable_uncurry_of_continuous_of_measurable hc hmeas
  have h : Measurable (fun p : (ℝ × ℝ) × Y => Function.uncurry Φ p * (t p.1 * g p.2)) :=
    hu.mul ((ht.comp measurable_fst).mul (hg.comp measurable_snd))
  exact h.aestronglyMeasurable

end C4zm

/-! ## C4sh: statement-side hypotheses `hm` and `hΦ` of `C4zh.hG_of_local_bound` (n = 2)

`F z0 z1 s0 s1 := T.continuation v ![z0, z1] (finTwoArrow.symm (s0, s1))`. Continuity in the real times comes from
`analytic` on `orderedTube 2` (the shift `∓ r I`, `r > 0`, stays in the tube); measurability in space from (A)(a);
the local L¹ bound from (A)(b) at radius `R0 + r` and gap `δ = min (2 r) 1`, moved to `Space × Space` by `C4zb`. -/

namespace C4sh

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex

/-- The shifted pair `(τ0 − r I, τ1 + r I)` lies in `orderedTube 2` for `r > 0`. -/
theorem shift_mem_tube {r : ℝ} (hr : 0 < r) (τ : ℝ × ℝ) :
    (![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] : Fin 2 → ℂ) ∈ Hierarchy.orderedTube 2 := by
  show StrictMono fun i : Fin 2 => ((![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] : Fin 2 → ℂ) i).im
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  show ((τ.1 : ℂ) - (r : ℂ) * I).im < ((τ.2 : ℂ) + (r : ℂ) * I).im
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
  linarith

theorem shift_continuous (r : ℝ) :
    Continuous fun τ : ℝ × ℝ => (![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] : Fin 2 → ℂ) := by
  refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simpa using (by fun_prop : Continuous fun τ : ℝ × ℝ => (τ.1 : ℂ) - (r : ℂ) * I)
  · simpa using (by fun_prop : Continuous fun τ : ℝ × ℝ => (τ.2 : ℂ) + (r : ℂ) * I)

/-- `hm` of `C4zh.hG_of_local_bound` for the continuation, from `analytic` and (A)(a). -/
theorem hm_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    {r : ℝ} (hr : 0 < r) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) (ht0 : Measurable t0) (ht1 : Measurable t1)
    (hg0 : Measurable g0) (hg1 : Measurable g1) :
    AEStronglyMeasurable (fun p : (ℝ × ℝ) × (Space × Space) =>
        T.continuation v ![(p.1.1 : ℂ) - (r : ℂ) * I, (p.1.2 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (p.2.1, p.2.2)) *
          ((t0 p.1.1 * t1 p.1.2) * (g0 p.2.1 * g1 p.2.2)))
      ((volume : Measure (ℝ × ℝ)).prod ((volume : Measure Space).prod (volume : Measure Space))) := by
  have hc : ∀ s : Space × Space, Continuous fun τ : ℝ × ℝ =>
      T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] (MeasurableEquiv.finTwoArrow.symm s) :=
    fun s => (hana _).continuousOn.comp_continuous (shift_continuous r) (shift_mem_tube hr)
  have hmeas : ∀ τ : ℝ × ℝ, Measurable fun s : Space × Space =>
      T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] (MeasurableEquiv.finTwoArrow.symm s) :=
    fun τ => (hAa _ (shift_mem_tube hr τ)).comp MeasurableEquiv.finTwoArrow.symm.measurable
  exact C4zm.aestronglyMeasurable_integrand
    (fun τ s => T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
      (MeasurableEquiv.finTwoArrow.symm s)) hc hmeas
    (t := fun τ : ℝ × ℝ => t0 τ.1 * t1 τ.2) (g := fun s : Space × Space => g0 s.1 * g1 s.2)
    ((ht0.comp measurable_fst).mul (ht1.comp measurable_snd))
    ((hg0.comp measurable_fst).mul (hg1.comp measurable_snd)) _ _

theorem norm_shift_le (a r : ℝ) (s : ℝ) (hs : s = r ∨ s = -r) : ‖(a : ℂ) + (s : ℂ) * I‖ ≤ |a| + |r| := by
  calc ‖(a : ℂ) + (s : ℂ) * I‖ ≤ ‖(a : ℂ)‖ + ‖(s : ℂ) * I‖ := norm_add_le _ _
    _ = |a| + |r| := by
      rcases hs with rfl | rfl <;> simp [Complex.norm_real, Real.norm_eq_abs, abs_neg, norm_mul, Complex.norm_I]

/-- `hΦ` of `C4zh.hG_of_local_bound` from (A)(b): for `τ ∈ [-R0,R0]²`, radius `R0 + r`, gap `min (2 r) 1`. -/
theorem hPhi_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hAb : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    {r : ℝ} (hr : 0 < r) (R0 : ℝ) :
    ∃ Cb : ℝ, ∀ τ ∈ Icc (-R0) R0 ×ˢ Icc (-R0) R0,
      IntegrableOn (fun s : Space × Space =>
          T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)))
        (MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r})
        ((volume : Measure Space).prod volume) ∧
      ∫ s in MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r},
          ‖T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (s.1, s.2))‖ ∂((volume : Measure Space).prod volume) ≤ Cb := by
  obtain ⟨K, N, hKN⟩ := hAb (R0 + r)
  refine ⟨K * (min (2 * r) 1) ^ (-N), fun τ hτ => ?_⟩
  have hδ : 0 < min (2 * r) 1 := lt_min (by linarith) one_pos
  have hz : ∀ i, ‖(![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] : Fin 2 → ℂ) i‖ ≤ R0 + r := by
    have h1 : |τ.1| ≤ R0 := abs_le.2 ⟨hτ.1.1, hτ.1.2⟩
    have h2 : |τ.2| ≤ R0 := abs_le.2 ⟨hτ.2.1, hτ.2.2⟩
    have hra : |r| = r := abs_of_pos hr
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have := norm_shift_le τ.1 r (-r) (Or.inr rfl)
      show ‖(τ.1 : ℂ) - (r : ℂ) * I‖ ≤ R0 + r
      have e : (τ.1 : ℂ) - (r : ℂ) * I = (τ.1 : ℂ) + ((-r : ℝ) : ℂ) * I := by push_cast; ring
      rw [e]; linarith
    · have := norm_shift_le τ.2 r r (Or.inl rfl)
      show ‖(τ.2 : ℂ) + (r : ℂ) * I‖ ≤ R0 + r
      linarith
  have hgap : ∀ i j : Fin 2, i < j →
      min (2 * r) 1 ≤ ((![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] : Fin 2 → ℂ) j).im -
        ((![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I] : Fin 2 → ℂ) i).im := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | (show min (2 * r) 1 ≤ ((τ.2 : ℂ) + (r : ℂ) * I).im - ((τ.1 : ℂ) - (r : ℂ) * I).im
           simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
             Complex.I_re, Complex.I_im]
           linarith [min_le_left (2 * r) 1])
  have hA := hKN _ hδ (min_le_right _ _) _ hz hgap
  -- `volume` on `Fin 2 → Space` is `Measure.pi fun _ => volume` by `rfl` (`volume_pi`, Constructions/Pi.lean l. 660)
  exact C4zb.bound_prod (volume : Measure Space) (fun s => T.continuation v _ s) _ hA

end C4sh


/-! # C4zr: the shuffle `((a, b), (c, d)) ↦ ((a, c), (b, d))` is measure preserving (camp 3, pure Mathlib) -/

namespace C4zr

variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]

/-- **The shuffle is measure preserving.** -/
theorem measurePreserving_shuffle (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun q : (A × B) × (C × D) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 : MeasurePreserving
      (Prod.map (id : A → A) (MeasurableEquiv.prodAssoc (α := B) (β := C) (γ := D)).symm)
      (μa.prod (μb.prod (μc.prod μd))) (μa.prod ((μb.prod μc).prod μd)) :=
    (MeasurePreserving.id μa).prod ((measurePreserving_prodAssoc μb μc μd).symm _)
  have h3 : MeasurePreserving
      (Prod.map (id : A → A) (Prod.map (Prod.swap : B × C → C × B) (id : D → D)))
      (μa.prod ((μb.prod μc).prod μd)) (μa.prod ((μc.prod μb).prod μd)) :=
    (MeasurePreserving.id μa).prod (Measure.measurePreserving_swap.prod (MeasurePreserving.id μd))
  have h4 : MeasurePreserving
      (Prod.map (id : A → A) (MeasurableEquiv.prodAssoc (α := C) (β := B) (γ := D)))
      (μa.prod ((μc.prod μb).prod μd)) (μa.prod (μc.prod (μb.prod μd))) :=
    (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h5 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := A) (β := C) (γ := B × D)).symm
      (μa.prod (μc.prod (μb.prod μd))) ((μa.prod μc).prod (μb.prod μd)) :=
    (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm _
  have h := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  first
    | exact h
    | (convert h using 1; funext q; rfl)

end C4zr



section C4zgpart
open MeasureTheory Set

namespace C4zg

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- Pointwise domination of the inner integrand by the cut-off kernel norm. -/
lemma norm_le_indicator {Φ : X → Y → ℂ} {t : X → ℂ} {g : Y → ℂ} {B : Set Y} {Ct Cg : ℝ}
    (hCt : 0 ≤ Ct) (ht : ∀ x, ‖t x‖ ≤ Ct) (hg : ∀ y, ‖g y‖ ≤ Cg)
    (hgB : ∀ y, y ∉ B → g y = 0) (x : X) (y : Y) :
    ‖Φ x y * (t x * g y)‖ ≤ B.indicator (fun y => Ct * Cg * ‖Φ x y‖) y := by
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy, norm_mul, norm_mul]
    have h1 : ‖t x‖ * ‖g y‖ ≤ Ct * Cg := mul_le_mul (ht x) (hg y) (norm_nonneg _) hCt
    calc ‖Φ x y‖ * (‖t x‖ * ‖g y‖) ≤ ‖Φ x y‖ * (Ct * Cg) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = Ct * Cg * ‖Φ x y‖ := by ring
  · rw [Set.indicator_of_notMem hy, hgB y hy]
    simp

/-- **Integrability of `Φ x y · (t x · g y)` from a uniform local L¹ bound on `Φ`.** -/
theorem integrable_prod_of_local_bound [SFinite ν] {Φ : X → Y → ℂ} {t : X → ℂ} {g : Y → ℂ}
    {K : Set X} {B : Set Y} {Ct Cg C : ℝ} (hK : μ K ≠ ⊤) (hKm : MeasurableSet K) (hB : MeasurableSet B)
    (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ x, ‖t x‖ ≤ Ct) (htK : ∀ x, x ∉ K → t x = 0)
    (hg : ∀ y, ‖g y‖ ≤ Cg) (hgB : ∀ y, y ∉ B → g y = 0)
    (hΦ : ∀ x ∈ K, IntegrableOn (Φ x) B ν ∧ ∫ y in B, ‖Φ x y‖ ∂ν ≤ C)
    (hm : AEStronglyMeasurable (fun p : X × Y => Φ p.1 p.2 * (t p.1 * g p.2)) (μ.prod ν)) :
    Integrable (fun p : X × Y => Φ p.1 p.2 * (t p.1 * g p.2)) (μ.prod ν) := by
  have hdom : ∀ x ∈ K, Integrable (B.indicator (fun y => Ct * Cg * ‖Φ x y‖)) ν := fun x hx =>
    (integrable_indicator_iff hB).2 (Integrable.const_mul (Integrable.norm (hΦ x hx).1) (Ct * Cg))
  have hzero : ∀ x, x ∉ K → (fun y => Φ x y * (t x * g y)) = fun _ => (0 : ℂ) := fun x hx => by
    funext y
    simp [htK x hx]
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [hm.prodMk_left] with x hx
    by_cases hxK : x ∈ K
    · exact (hdom x hxK).mono' hx (ae_of_all _ fun y => norm_le_indicator hCt ht hg hgB x y)
    · have h0 : Integrable (fun y => Φ x y * (t x * g y)) ν := by
        rw [hzero x hxK]
        exact integrable_zero _ _ _
      exact h0
  · refine Integrable.mono' (g := K.indicator (fun _ => Ct * Cg * C)) ?_ hm.norm.integral_prod_right' ?_
    · exact (integrable_indicator_iff hKm).2 (integrableOn_const hK)
    · refine ae_of_all _ fun x => ?_
      show ‖∫ y, ‖Φ x y * (t x * g y)‖ ∂ν‖ ≤ K.indicator (fun _ => Ct * Cg * C) x
      rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
        calc ∫ y, ‖Φ x y * (t x * g y)‖ ∂ν
            ≤ ∫ y, B.indicator (fun y => Ct * Cg * ‖Φ x y‖) y ∂ν :=
              integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) (hdom x hxK)
                (ae_of_all _ fun y => norm_le_indicator hCt ht hg hgB x y)
          _ = Ct * Cg * ∫ y in B, ‖Φ x y‖ ∂ν := by
              rw [integral_indicator hB, integral_const_mul]
          _ ≤ Ct * Cg * C := mul_le_mul_of_nonneg_left (hΦ x hxK).2 (mul_nonneg hCt hCg)
      · rw [Set.indicator_of_notMem hxK]
        simp [htK x hxK]

end C4zg
end C4zgpart

section C4zhpart
/-! ## C4zh: the hypothesis `hG` of C4zf from a uniform local L¹ bound

Apply C4zg on `(ℝ × ℝ) × (S × S)` (times, then spatial points) and move the result to `(ℝ × S) × (ℝ × S)` with the
measure-preserving shuffle of C4zr. -/
namespace C4zh

open MeasureTheory Set Complex

variable {S : Type*} [MeasurableSpace S]

/-- **`hG` of C4zf** (integrability of the two-point integrand at a fixed shift `r`) from: a uniform bound
`∫_B ‖F(τ0 − r i, τ1 + r i)(s0, s1)‖ ≤ C` for all times `τ ∈ K`, bounded tests vanishing off `K` (times) and off
`B` (spatial pairs), and joint a.e.-strong measurability of the regrouped integrand. -/
theorem hG_of_local_bound (μs : Measure S) [SFinite μs] (F : ℂ → ℂ → S → S → ℂ)
    (t0 t1 : ℝ → ℂ) (g0 g1 : S → ℂ) (r : ℝ) {K : Set (ℝ × ℝ)} {B : Set (S × S)} {Ct Cg C : ℝ}
    (hK : (volume : Measure (ℝ × ℝ)) K ≠ ⊤) (hKm : MeasurableSet K) (hB : MeasurableSet B)
    (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct) (htK : ∀ τ, τ ∉ K → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : S × S, ‖g0 s.1 * g1 s.2‖ ≤ Cg) (hgB : ∀ s, s ∉ B → g0 s.1 * g1 s.2 = 0)
    (hΦ : ∀ τ ∈ K, IntegrableOn (fun s : S × S => F ((τ.1 : ℂ) - (r : ℂ) * I) ((τ.2 : ℂ) + (r : ℂ) * I) s.1 s.2)
        B (μs.prod μs) ∧
      ∫ s in B, ‖F ((τ.1 : ℂ) - (r : ℂ) * I) ((τ.2 : ℂ) + (r : ℂ) * I) s.1 s.2‖ ∂(μs.prod μs) ≤ C)
    (hm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (S × S) =>
        F ((p.1.1 : ℂ) - (r : ℂ) * I) ((p.1.2 : ℂ) + (r : ℂ) * I) p.2.1 p.2.2 *
          ((t0 p.1.1 * t1 p.1.2) * (g0 p.2.1 * g1 p.2.2)))
      ((volume : Measure (ℝ × ℝ)).prod (μs.prod μs))) :
    Integrable (fun q : (ℝ × S) × (ℝ × S) =>
        F ((q.1.1 : ℂ) - (r : ℂ) * I) ((q.2.1 : ℂ) + (r : ℂ) * I) q.1.2 q.2.2 *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2)))
      (((volume : Measure ℝ).prod μs).prod ((volume : Measure ℝ).prod μs)) := by
  have hreg := C4zg.integrable_prod_of_local_bound
    (Φ := fun (τ : ℝ × ℝ) (s : S × S) => F ((τ.1 : ℂ) - (r : ℂ) * I) ((τ.2 : ℂ) + (r : ℂ) * I) s.1 s.2)
    (t := fun τ : ℝ × ℝ => t0 τ.1 * t1 τ.2) (g := fun s : S × S => g0 s.1 * g1 s.2)
    hK hKm hB hCt hCg ht htK hg hgB hΦ hm
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
  rw [hvol] at hreg
  have hmp := C4zr.measurePreserving_shuffle (volume : Measure ℝ) μs (volume : Measure ℝ) μs
  have h2 := (hmp.integrable_comp hreg.aestronglyMeasurable).2 hreg
  refine h2.congr (ae_of_all _ fun q => ?_)
  simp only [Function.comp_apply]
  ring

end C4zh
end C4zhpart


/-! ## C4si: integrability of the shifted smeared two-point continuation:
the full `hG`-type integrability for the continuation, from `analytic`, (A)(a), (A)(b). -/

namespace C4si

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex

theorem box_closed (R : ℝ) : IsClosed {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R} := by
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_le (continuous_apply i).norm continuous_const

theorem integrable_of_A {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (v : Fin 2 → T.Tag)
    (hana : ∀ s : Fin 2 → Space, DifferentiableOn ℂ (fun z => T.continuation v z s) (Hierarchy.orderedTube 2))
    (hAa : ∀ z : Fin 2 → ℂ, StrictMono (fun i => (z i).im) → Measurable (fun s : Fin 2 → Space => T.continuation v z s))
    (hAb : ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin 2, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin 2 → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    {r : ℝ} (hr : 0 < r) (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Icc (-R0) R0 ×ˢ Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    Integrable (fun q : (ℝ × Space) × (ℝ × Space) =>
        T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2)))
      (((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume)) := by
  obtain ⟨Cb, hCb⟩ := C4sh.hPhi_of_A T v hAb hr R0
  have hK : (volume : Measure (ℝ × ℝ)) (Icc (-R0) R0 ×ˢ Icc (-R0) R0) ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hKm : MeasurableSet (Icc (-R0) R0 ×ˢ Icc (-R0) R0) := measurableSet_Icc.prod measurableSet_Icc
  have hB : MeasurableSet (MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r}) :=
    (box_closed _).measurableSet.preimage MeasurableEquiv.finTwoArrow.symm.measurable
  exact C4zh.hG_of_local_bound (volume : Measure Space)
    (fun z0 z1 s0 s1 => T.continuation v ![z0, z1] (MeasurableEquiv.finTwoArrow.symm (s0, s1)))
    t0 t1 g0 g1 r hK hKm hB hCt hCg ht htK hg hgB hCb
    (C4sh.hm_of_A T v hana hAa hr t0 t1 g0 g1 ht0 ht1 hg0 hg1)

end C4si

/-! ## C4pl: the hypotheses of `C4si.integrable_of_A`
come from `Properties` (field `reconstruction.analytic`) and from (A) for the same `T`, specialised to `n = 2`.
(A) = measurability in space on the tube + locally uniform local L¹ growth, in per-`T` form. -/

namespace C4pl

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex

/-- **Integrability of the shifted, smeared two-point continuation from `Properties` and (A).** -/
theorem integrable_of_properties {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ} (T : Hierarchy C)
    (hP : T.Properties order)
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag)
    {r : ℝ} (hr : 0 < r) (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Icc (-R0) R0 ×ˢ Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    Integrable (fun q : (ℝ × Space) × (ℝ × Space) =>
        T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2)))
      (((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume)) :=
  C4si.integrable_of_A T v (fun s => hP.reconstruction.analytic v s) (hA 2 v).1 (hA 2 v).2 hr R0
    t0 t1 g0 g1 hCt hCg ht htK hg hgB ht0 ht1 hg0 hg1

end C4pl


/-! ## C4pm: the shifted, smeared two-point continuation integral is the time integral of the spatially smeared
continuation (C4zr regrouping applied to `F z0 z1 s0 s1 := T.continuation v ![z0, z1] (finTwoArrow.symm (s0, s1))`,
integrability from `Properties` and (A) through C4pl). -/

namespace C4pm

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex

/-- **Regrouping:** a two-point integral over `(A × B) × (C × D)` is the `A × C` integral of the `B × D`
integral (through the measure-preserving shuffle of C4zr, no new definitions). -/
theorem integral_regroup {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd]
    (G : (A × B) × (C × D) → E) (hG : Integrable G ((μa.prod μb).prod (μc.prod μd))) :
    ∫ q, G q ∂((μa.prod μb).prod (μc.prod μd))
      = ∫ τ, ∫ s, G ((τ.1, s.1), (τ.2, s.2)) ∂(μb.prod μd) ∂(μa.prod μc) := by
  have hmp := C4zr.measurePreserving_shuffle μa μc μb μd
  have hint := (hmp.integrable_comp hG.aestronglyMeasurable).2 hG
  have e := integral_map (f := G) hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hG.aestronglyMeasurable)
  rw [hmp.map_eq] at e
  rw [e]
  exact integral_prod _ hint

/-- **Regrouping of the shifted two-point continuation integral into the smeared pairing.** -/
theorem integral_eq_smeared_pairing_of_properties {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag)
    {r : ℝ} (hr : 0 < r) (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Icc (-R0) R0 ×ˢ Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    ∫ q : (ℝ × Space) × (ℝ × Space),
        T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))
        ∂(((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume))
      = ∫ τ : ℝ × ℝ, (∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) *
          (t0 τ.1 * t1 τ.2) ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [integral_regroup (volume : Measure ℝ) (volume : Measure Space) (volume : Measure ℝ) (volume : Measure Space) _
    (C4pl.integrable_of_properties T hP hA v hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB ht0 ht1 hg0 hg1)]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  ring

end C4pm


/-! ### C4pt: two-point configurations as pairs of (time, space) points

`Points 2` (two spacetime points with the `L²` norm) is measure-preservingly equivalent to
`(ℝ × Space) × (ℝ × Space)` via (time, spatial part) of each point. Together with the explicit form of
the shifted complex times for the height `![-1, 1]`, of `spatialPoints` and of a two-slot tensor test,
this rewrites the statement's `boundary` integral in the coordinates used by the smeared-pairing
regrouping above. No new definitions. -/
section C4pt
open MeasureTheory Complex

/-- `Points 2` is measure-preservingly equivalent to two copies of `ℝ × Space`, point by point
(time coordinate, spatial part). -/
theorem c4pt_points2_equiv : ∃ Φ : Points 2 ≃ᵐ (ℝ × Space) × (ℝ × Space), MeasurePreserving Φ ∧
    ∀ x : Points 2, Φ x = ((time (x.ofLp 0), spatial (x.ofLp 0)), (time (x.ofLp 1), spatial (x.ofLp 1))) := by
  let ι : Points 2 ≃ₗᵢ[ℝ] WithLp 2 (Spacetime × Spacetime) :=
    { toLinearEquiv := ((WithLp.linearEquiv 2 ℝ (Fin 2 → Spacetime)).trans
          (LinearEquiv.finTwoArrow ℝ Spacetime)).trans (WithLp.linearEquiv 2 ℝ (Spacetime × Spacetime)).symm
      norm_map' := by
        intro x
        rw [WithLp.prod_norm_eq_of_L2, PiLp.norm_eq_of_L2 x, Fin.sum_univ_two]
        all_goals first | rfl | simp [LinearEquiv.finTwoArrow] }
  have h0 : MeasurePreserving (ι.toHomeomorph.toMeasurableEquiv) := ι.measurePreserving
  have hP := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Spacetime Spacetime
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))
  let ψ : Spacetime ≃ᵐ ℝ × Space :=
    ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3))).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
  have hψ : MeasurePreserving ψ volume volume := h3.comp (h2.comp h1)
  have hsa3 : ∀ i : Fin 3, (3 : Fin 4).succAbove i = i.castSucc := fun i => Fin.succAbove_last_apply i
  have hψx : ∀ y : Spacetime, ψ y = (time y, spatial y) := by
    intro y
    refine Prod.ext rfl ?_
    first
      | (simp [ψ, spatial, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr]
         first
           | (funext i; simp only [Fin.removeNth]; exact congrArg y.ofLp (Fin.succAbove_last_apply i))
           | (funext i; exact congrArg y.ofLp (hsa3 i))
           | (ext i; simp [Fin.removeNth, hsa3])
           | (ext i; rfl))
      | (ext i; simp [ψ, spatial, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr,
          Fin.removeNth, hsa3])
      | (ext i; exact congrArg y.ofLp (hsa3 i))
  refine ⟨(ι.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Spacetime × Spacetime)).symm).trans
      (MeasurableEquiv.prodCongr ψ ψ), (hψ.prod hψ).comp (hP.comp h0), ?_⟩
  intro x
  show (ψ (x.ofLp 0), ψ (x.ofLp 1)) = _
  rw [hψx, hψx]

/-- The shifted complex times of the `boundary` clause for the height `![-1, 1]`. -/
theorem c4pt_complexShift (r : ℝ) (x : Points 2) :
    Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x
      = ![(time (x.ofLp 0) : ℂ) - (r : ℂ) * I, (time (x.ofLp 1) : ℂ) + (r : ℂ) * I] := by
  funext i
  fin_cases i <;> simp [Hierarchy.complexShift] <;> ring

/-- `spatialPoints` of a two-point configuration, in the `finTwoArrow` form of the regrouping. -/
theorem c4pt_spatialPoints (x : Points 2) :
    Hierarchy.spatialPoints x
      = MeasurableEquiv.finTwoArrow.symm (spatial (x.ofLp 0), spatial (x.ofLp 1)) := by
  funext i
  fin_cases i <;> rfl

/-- A two-slot tensor test is the product of its slots. -/
theorem c4pt_tensorTest (φ0 φ1 : TestFunction) (x : Points 2) :
    Hierarchy.tensorTest ![φ0, φ1] x = φ0 (x.ofLp 0) * φ1 (x.ofLp 1) := by
  simp [Hierarchy.tensorTest, Fin.prod_univ_two]

end C4pt


/-! ### C4pu: the `boundary` integral for product tests in (time, space) coordinates

For two Schwartz tests that factor as (time factor) × (spatial factor), the two-point integral of the
`boundary` clause at height `![-1, 1]` equals the integral over `(ℝ × Space) × (ℝ × Space)` used by the
smeared-pairing regrouping (C4pm). No new definitions. -/
section C4pu
open MeasureTheory Complex

/-- The `boundary` integral at height `![-1, 1]` against product tests, rewritten over
`(ℝ × Space) × (ℝ × Space)`. -/
theorem c4pu_boundary_integral_eq {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (v : Fin 2 → T.Tag) (r : ℝ) (φ0 φ1 : TestFunction) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ)
    (hφ0 : ∀ y : Spacetime, φ0 y = t0 (time y) * g0 (spatial y))
    (hφ1 : ∀ y : Spacetime, φ1 y = t1 (time y) * g1 (spatial y)) :
    ∫ x : Points 2, T.continuation v (Hierarchy.complexShift r (![-1, 1] : Fin 2 → ℝ) x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest ![φ0, φ1] x
      = ∫ q : (ℝ × Space) × (ℝ × Space),
        T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))
        ∂(((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume)) := by
  obtain ⟨Φ, hΦ, hΦx⟩ := c4pt_points2_equiv
  refine Eq.trans ?_ (hΦ.integral_comp' (fun q : (ℝ × Space) × (ℝ × Space) =>
    T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
        (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
      ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))))
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [hΦx x]
  dsimp only
  rw [c4pt_complexShift r x, c4pt_spatialPoints x, c4pt_tensorTest, hφ0, hφ1]
  all_goals first | rfl | ring

end C4pu


/-! ### C4pv: boundary values of the shifted two-point integrals for product tests

Two reconstructed hierarchies with the same two-point Wightman data: the difference of their shifted
two-point continuation integrals over `(ℝ × Space) × (ℝ × Space)` against a product test
`(t0 ⊗ g0) ⊗ (t1 ⊗ g1)` (each factor pair smooth with compact support on `ℝ × Space`) tends to `0` as the
shift `r → 0+`. Uses the `boundary` clause through `q8_boundary_diff` and the coordinate change C4pu.
No new definitions. -/
section C4pv
open MeasureTheory Complex Filter Topology

open scoped ContDiff in
/-- The shifted two-point integrals of two hierarchies with equal two-point Wightman data have the same
limit as `r → 0+`, against product tests in (time, space) coordinates. -/
theorem c4pv_product_boundary_diff {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {g' : GaugeGroup} {C' : WilsonFamily g'} (T' : Hierarchy C')
    (hR' : T'.Reconstructed) (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ)
    (h0 : ContDiff ℝ ∞ (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (hc0 : HasCompactSupport (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (h1 : ContDiff ℝ ∞ (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hc1 : HasCompactSupport (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    Tendsto (fun r : ℝ =>
      (∫ q : (ℝ × Space) × (ℝ × Space),
        T.continuation v ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))
        ∂(((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume))) -
      ∫ q : (ℝ × Space) × (ℝ × Space),
        T'.continuation v' ![(q.1.1 : ℂ) - (r : ℂ) * I, (q.2.1 : ℂ) + (r : ℂ) * I]
            (MeasurableEquiv.finTwoArrow.symm (q.1.2, q.2.2)) *
          ((t0 q.1.1 * g0 q.1.2) * (t1 q.2.1 * g1 q.2.2))
        ∂(((volume : Measure ℝ).prod (volume : Measure Space)).prod ((volume : Measure ℝ).prod volume)))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨φ0, hφ0⟩ := q7_pull_test (fun p : ℝ × Space => t0 p.1 * g0 p.2) h0 hc0
  obtain ⟨φ1, hφ1⟩ := q7_pull_test (fun p : ℝ × Space => t1 p.1 * g1 p.2) h1 hc1
  have key := q8_boundary_diff T hR T' hR' v v' (![-1, 1] : Fin 2 → ℝ) q8_height_strictMono ![φ0, φ1]
    (hW ![φ0, φ1])
  refine key.congr (fun r => ?_)
  beta_reduce
  rw [c4pu_boundary_integral_eq T v r φ0 φ1 t0 t1 g0 g1 (fun y => hφ0 y) (fun y => hφ1 y),
    c4pu_boundary_integral_eq T' v' r φ0 φ1 t0 t1 g0 g1 (fun y => hφ0 y) (fun y => hφ1 y)]

end C4pv


/-! ### C4pw: the smeared-difference pairing tends to zero

For two hierarchies with the properties, the (A) bound and equal two-point Wightman data, the time
pairing of the difference of the spatially smeared shifted continuations tends to `0` as the shift
`r → 0+`. C4pv rewritten with the regrouping C4pm for each hierarchy. No new definitions. -/
section C4pw
open MeasureTheory Complex Filter Topology

open scoped ContDiff in
/-- Time pairing of the difference of the spatially smeared shifted two-point continuations → 0. -/
theorem c4pw_smeared_diff_tendsto {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} {order' : ℕ → ℕ} (T' : Hierarchy C') (hP' : T'.Properties order')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Set.Icc (-R0) R0 ×ˢ Set.Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1)
    (h0 : ContDiff ℝ ∞ (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (hc0 : HasCompactSupport (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (h1 : ContDiff ℝ ∞ (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hc1 : HasCompactSupport (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests)
    (hI : ∀ r : ℝ, 0 < r → Integrable (fun τ : ℝ × ℝ => (∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2))
          ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    (hI' : ∀ r : ℝ, 0 < r → Integrable (fun τ : ℝ × ℝ => (∫ s : Space × Space,
            T'.continuation v' ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2))
          ((volume : Measure ℝ).prod (volume : Measure ℝ))) :
    Tendsto (fun r : ℝ => ∫ τ : ℝ × ℝ,
        ((∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) -
          ∫ s : Space × Space,
            T'.continuation v' ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) (𝓝[>] 0) (𝓝 0) := by
  refine (c4pv_product_boundary_diff T hP.reconstruction T' hP'.reconstruction v v' t0 t1 g0 g1
    h0 hc0 h1 hc1 hW).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr0
  have hr : (0 : ℝ) < r := hr0
  have hgB' : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0 := by
    intro s hs
    refine hgB s (fun hm => hs ?_)
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hm ⊢
    intro i
    linarith [hm i]
  try beta_reduce
  rw [C4pm.integral_eq_smeared_pairing_of_properties T hP hA v hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB'
      ht0 ht1 hg0 hg1,
    C4pm.integral_eq_smeared_pairing_of_properties T' hP' hA' v' hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB'
      ht0 ht1 hg0 hg1,
    ← integral_sub (hI r hr) (hI' r hr)]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  try beta_reduce
  ring

end C4pw


/-! ### C4px: integrability of the time pairing, and C4pw without integrability hypotheses

The time-pairing integrand of the spatially smeared shifted continuation is integrable (C4pl through
the shuffle of C4zr and `Integrable.integral_prod_left`), so the integrability hypotheses of C4pw
can be dropped. No new definitions. -/
section C4px
open MeasureTheory Complex Filter Topology

/-- The time-pairing integrand of the smeared shifted two-point continuation is integrable. -/
theorem c4px_integrable_tau {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) {r : ℝ} (hr : 0 < r)
    (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Set.Icc (-R0) R0 ×ˢ Set.Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    Integrable (fun τ : ℝ × ℝ => (∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2))
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hgB' : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0 + r} →
      g0 s.1 * g1 s.2 = 0 := by
    intro s hs
    refine hgB s (fun hm => hs ?_)
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hm ⊢
    intro i
    linarith [hm i]
  have hG := C4pl.integrable_of_properties T hP hA v hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB'
    ht0 ht1 hg0 hg1
  have hmp := C4zr.measurePreserving_shuffle (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure Space) (volume : Measure Space)
  have hint := (hmp.integrable_comp hG.aestronglyMeasurable).2 hG
  refine hint.integral_prod_left.congr (ae_of_all _ fun τ => ?_)
  try beta_reduce
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  try beta_reduce
  try simp only [Function.comp_apply]
  ring

open scoped ContDiff in
/-- C4pw without the integrability hypotheses. -/
theorem c4px_smeared_diff_tendsto {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (hP : T.Properties order)
    {g' : GaugeGroup} {C' : WilsonFamily g'} {order' : ℕ → ℕ} (T' : Hierarchy C') (hP' : T'.Properties order')
    (hA : ∀ (n : ℕ) (v : Fin n → T.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T.continuation v z s‖ ≤ K * δ ^ (-N))
    (hA' : ∀ (n : ℕ) (v : Fin n → T'.Tag),
      (∀ z : Fin n → ℂ, StrictMono (fun i => (z i).im) →
          Measurable (fun s : (Fin n → Space) => T'.continuation v z s)) ∧
      ∀ R : ℝ, ∃ K N : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ R) →
        (∀ i j : Fin n, i < j → δ ≤ (z j).im - (z i).im) →
        IntegrableOn (fun s : (Fin n → Space) => T'.continuation v z s) {s | ∀ i, ‖s i‖ ≤ R} ∧
        ∫ s in {s : Fin n → Space | ∀ i, ‖s i‖ ≤ R}, ‖T'.continuation v z s‖ ≤ K * δ ^ (-N))
    (v : Fin 2 → T.Tag) (v' : Fin 2 → T'.Tag)
    (R0 : ℝ) (t0 t1 : ℝ → ℂ) (g0 g1 : Space → ℂ) {Ct Cg : ℝ} (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (ht : ∀ τ : ℝ × ℝ, ‖t0 τ.1 * t1 τ.2‖ ≤ Ct)
    (htK : ∀ τ, τ ∉ Set.Icc (-R0) R0 ×ˢ Set.Icc (-R0) R0 → t0 τ.1 * t1 τ.2 = 0)
    (hg : ∀ s : Space × Space, ‖g0 s.1 * g1 s.2‖ ≤ Cg)
    (hgB : ∀ s, s ∉ MeasurableEquiv.finTwoArrow.symm ⁻¹' {s : Fin 2 → Space | ∀ i, ‖s i‖ ≤ R0} →
      g0 s.1 * g1 s.2 = 0)
    (ht0 : Measurable t0) (ht1 : Measurable t1) (hg0 : Measurable g0) (hg1 : Measurable g1)
    (h0 : ContDiff ℝ ∞ (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (hc0 : HasCompactSupport (fun p : ℝ × Space => t0 p.1 * g0 p.2))
    (h1 : ContDiff ℝ ∞ (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hc1 : HasCompactSupport (fun p : ℝ × Space => t1 p.1 * g1 p.2))
    (hW : ∀ tests : Fin 2 → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests =
        T'.theory.fields.vacuumExpectation (fun i => T'.toLabel (v' i).1 (v' i).2) tests) :
    Tendsto (fun r : ℝ => ∫ τ : ℝ × ℝ,
        ((∫ s : Space × Space,
            T.continuation v ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) -
          ∫ s : Space × Space,
            T'.continuation v' ![(τ.1 : ℂ) - (r : ℂ) * I, (τ.2 : ℂ) + (r : ℂ) * I]
                (MeasurableEquiv.finTwoArrow.symm (s.1, s.2)) * (g0 s.1 * g1 s.2)
              ∂((volume : Measure Space).prod volume)) * (t0 τ.1 * t1 τ.2)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) (𝓝[>] 0) (𝓝 0) := by
  exact c4pw_smeared_diff_tendsto T hP T' hP' hA hA' v v' R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB
    ht0 ht1 hg0 hg1 h0 hc0 h1 hc1 hW
    (fun r hr => c4px_integrable_tau T hP hA v hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB ht0 ht1 hg0 hg1)
    (fun r hr => c4px_integrable_tau T' hP' hA' v' hr R0 t0 t1 g0 g1 hCt hCg ht htK hg hgB ht0 ht1 hg0 hg1)

end C4px


/-! ### C4py: sheared coordinates of the C4sg integrand

With centre `a = (τ0 + τ1)/2` and relative time `w = (τ1 - τ0)/2 + y i`, the two complex times
`a - w`, `a + w` used by the smeared continuation are `τ0 - y i` and `τ1 + y i`, the shifted times of C4pm. -/
section C4py
open Complex

/-- The sheared coordinates of C4sg give the shifted times of C4pm. -/
theorem c4py_shear (τ0 τ1 y : ℝ) :
    ((((τ0 + τ1) / 2 : ℝ) : ℂ) - ((((τ1 - τ0) / 2 : ℝ) : ℂ) + y * I) = (τ0 : ℂ) - (y : ℂ) * I) ∧
    ((((τ0 + τ1) / 2 : ℝ) : ℂ) + ((((τ1 - τ0) / 2 : ℝ) : ℂ) + y * I) = (τ1 : ℂ) + (y : ℂ) * I) := by
  constructor <;> push_cast <;> ring

end C4py

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R12
