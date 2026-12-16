import OMAStatements.S_mo_358777
import Mathlib.Tactic

-- Problem: mo-358777: Newton groupoid for generically etale lci morphisms (Drinfeld, Grinberg-Kazhdan)
-- Upstream: formal-conjectures statements/mo-358777.lean:0 (declaration OMA.S_mo_358777.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: X = Spec Z[x]/(x^2, 2x) -> Y = Spec Z is separated, etale on the dense open D(2) (= Spec Z[1/2]),
-- a closed subscheme of the affine line, and Y is smooth; but the 1-jet x -> t over F_2 has no
-- 3-jet lift (b = t + t^2 q gives b^2 = t^2 (1 + t q)^2, not 0 mod t^4), so newton_lift fails.

open AlgebraicGeometry CategoryTheory Polynomial OMA.S_mo_358777

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

/-- The ideal `(x ^ 2, 2 x)` of `ℤ[x]`. -/
abbrev cuspI : Ideal ℤ[X] := Ideal.span {X ^ 2, C 2 * X}

/-- The ring `ℤ[x] / (x ^ 2, 2 x)`: `ℤ` with an embedded `𝔽₂`-nilpotent at `2`. -/
abbrev Rr : Type := ℤ[X] ⧸ cuspI

lemma cuspI_le : cuspI ≤ Ideal.span {(X : ℤ[X])} := by
  rw [Ideal.span_le]
  rintro p (rfl | rfl)
  · exact Ideal.mem_span_singleton.mpr (dvd_pow_self X two_ne_zero)
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_left X _)

lemma two_mul_x : (2 : Rr) * Ideal.Quotient.mk cuspI X = 0 := by
  rw [← map_ofNat (Ideal.Quotient.mk cuspI) 2, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.subset_span
  simp

lemma loc_x : algebraMap Rr (Localization.Away (2 : Rr)) (Ideal.Quotient.mk cuspI X) = 0 := by
  have hu : IsUnit (algebraMap Rr (Localization.Away (2 : Rr)) 2) :=
    IsLocalization.Away.algebraMap_isUnit 2
  have h := congrArg (algebraMap Rr (Localization.Away (2 : Rr))) two_mul_x
  rw [map_mul, map_zero] at h
  exact hu.mul_right_eq_zero.mp h

lemma loc_const (r : Rr) :
    ∃ n : ℤ, algebraMap Rr (Localization.Away (2 : Rr)) r = (n : Localization.Away (2 : Rr)) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨p.coeff 0, ?_⟩
  conv_lhs => rw [← X_mul_divX_add p]
  simp only [map_add, map_mul, loc_x, zero_mul, zero_add, eq_intCast, map_intCast]

instance isLoc2 : IsLocalization.Away (2 : ℤ) (Localization.Away (2 : Rr)) where
  map_units := by
    rintro ⟨_, k, rfl⟩
    have e : algebraMap ℤ (Localization.Away (2 : Rr)) =
        (algebraMap Rr (Localization.Away (2 : Rr))).comp (algebraMap ℤ Rr) := RingHom.ext_int _ _
    have e2 : algebraMap ℤ Rr (2 ^ k) = (2 : Rr) ^ k := by
      first
      | rw [eq_intCast (algebraMap ℤ Rr), Int.cast_pow, Int.cast_ofNat]
      | (rw [eq_intCast (algebraMap ℤ Rr)]; push_cast; rfl)
      | simp [eq_intCast]
    change IsUnit (algebraMap ℤ (Localization.Away (2 : Rr)) (2 ^ k))
    rw [e, RingHom.comp_apply, e2]
    exact IsLocalization.map_units (Localization.Away (2 : Rr))
      (⟨(2 : Rr) ^ k, k, rfl⟩ : Submonoid.powers (2 : Rr))
  surj z := by
    obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers (2 : Rr)) z
    obtain ⟨n, hn⟩ := loc_const r
    refine ⟨⟨n, ⟨2 ^ k, k, rfl⟩⟩, ?_⟩
    change z * algebraMap Rr _ (2 ^ k) = algebraMap Rr _ r at hr
    change z * algebraMap ℤ _ (2 ^ k) = algebraMap ℤ _ n
    simp only [map_pow, map_ofNat, eq_intCast] at hr ⊢
    rw [hr, hn]
  exists_of_eq {a b} h := by
    have h' : algebraMap Rr (Localization.Away (2 : Rr)) (a : Rr) =
        algebraMap Rr (Localization.Away (2 : Rr)) (b : Rr) := by
      simpa [eq_intCast, map_intCast] using h
    obtain ⟨⟨_, k, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (2 : Rr)) _).mp h'
    have h0 : ((2 ^ k * (a - b) : ℤ) : Rr) = 0 := by
      push_cast
      rw [mul_sub, sub_eq_zero]
      exact hc
    have h1 : (C (2 ^ k * (a - b)) : ℤ[X]) ∈ cuspI := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, eq_intCast C, map_intCast]
      exact h0
    have h2 := Ideal.mem_span_singleton.mp (cuspI_le h1)
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_C_zero] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ two_ne_zero)
    have hab : a = b := by linarith
    exact ⟨1, by rw [hab]⟩

lemma genEtale_f : GenEtale (Spec.map (CommRingCat.ofHom (algebraMap ℤ Rr))) := by
  refine ⟨Spec (CommRingCat.of (Localization.Away (2 : Rr))),
    Spec.map (CommRingCat.ofHom (algebraMap Rr (Localization.Away (2 : Rr)))), inferInstance, ?_, ?_⟩
  · intro p
    let ψ : Rr →+* ℚ := Ideal.Quotient.lift cuspI (Polynomial.eval₂RingHom (Int.castRingHom ℚ) 0)
      (by
        intro a ha
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp (cuspI_le ha)
        simp)
    let η : PrimeSpectrum Rr := PrimeSpectrum.comap ψ ⟨⊥, Ideal.bot_prime⟩
    have h2η : (2 : Rr) ∉ η.asIdeal := by
      intro h2
      have h3 : ψ 2 ∈ (⊥ : Ideal ℚ) := h2
      rw [Ideal.mem_bot, map_ofNat] at h3
      norm_num at h3
    have hη' : (show ↥(Spec (CommRingCat.of Rr)) from η) ∈ (Spec.map (CommRingCat.ofHom
        (algebraMap Rr (Localization.Away (2 : Rr))))).opensRange := by
      rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of Rr) (2 : Rr)]
      exact h2η
    have hη : (show ↥(Spec (CommRingCat.of Rr)) from η) ∈ Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap Rr (Localization.Away (2 : Rr))))) := hη'
    let p' : PrimeSpectrum Rr := p
    have hle : η ≤ p' := by
      rw [← PrimeSpectrum.asIdeal_le_asIdeal]
      intro r hr
      have hr' : ψ r = 0 := hr
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
      have hc : q.coeff 0 = 0 := by
        have : ψ (Ideal.Quotient.mk cuspI q) = (q.coeff 0 : ℚ) := by
          simp [ψ, Polynomial.eval₂_at_zero]
        rw [this] at hr'
        exact_mod_cast hr'
      have hsq : (Ideal.Quotient.mk cuspI q) ^ 2 = 0 := by
        rw [← X_mul_divX_add q, hc, map_zero, add_zero, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
          mul_pow]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
      exact p'.isPrime.mem_of_pow_mem 2 (by rw [hsq]; exact Ideal.zero_mem _)
    have hcl : p' ∈ closure ({η} : Set (PrimeSpectrum Rr)) :=
      (PrimeSpectrum.le_iff_mem_closure η p').mp hle
    exact closure_mono (Set.singleton_subset_iff.mpr hη) hcl
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have e : (algebraMap Rr (Localization.Away (2 : Rr))).comp (algebraMap ℤ Rr) =
        algebraMap ℤ (Localization.Away (2 : Rr)) := RingHom.ext_int _ _
    rw [e]
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (algebraMap ℤ (Localization.Away (2 : Rr))))) := IsOpenImmersion.of_isLocalization (2 : ℤ)
    infer_instance

lemma lci_f : LCIOver (Spec.map (CommRingCat.ofHom (algebraMap ℤ Rr))) := by
  let σ : MvPolynomial PUnit ℤ →+* Rr :=
    (Ideal.Quotient.mk cuspI).comp (MvPolynomial.uniqueAlgEquiv ℤ PUnit).toRingEquiv.toRingHom
  have hσ : Function.Surjective σ :=
    Ideal.Quotient.mk_surjective.comp (MvPolynomial.uniqueAlgEquiv ℤ PUnit).surjective
  refine ⟨Spec (CommRingCat.of (MvPolynomial PUnit ℤ)),
    Spec.map (CommRingCat.ofHom (algebraMap ℤ (MvPolynomial PUnit ℤ))), ?_,
    Spec.map (CommRingCat.ofHom σ), IsClosedImmersion.spec_of_surjective _ hσ, ?_⟩
  · have : Algebra.Smooth ℤ (MvPolynomial PUnit ℤ) :=
      { finitePresentation := Algebra.FinitePresentation.mvPolynomial_of_finitePresentation PUnit }
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr this)
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.ext_int (σ.comp _) (algebraMap ℤ Rr)]

lemma smooth_Z : Smooth (Limits.terminal.from (Spec (CommRingCat.of ℤ))) := by
  have : IsIso (Limits.terminal.from (Spec (CommRingCat.of ℤ))) :=
    ⟨⟨specZIsTerminal.from _, specZIsTerminal.hom_ext _ _, Limits.terminalIsTerminal.hom_ext _ _⟩⟩
  infer_instance

lemma two_B1 : (2 : jetRing (ZMod 2) 1) = 0 := by
  have h : (2 : ZMod 2) = 0 := rfl
  rw [← map_ofNat (algebraMap (ZMod 2) (jetRing (ZMod 2) 1)) 2, h, map_zero]

/-- The `1`-jet `x ↦ t` over `𝔽₂`. -/
def jet1 : Rr →+* jetRing (ZMod 2) 1 :=
  Ideal.Quotient.lift cuspI
    (Polynomial.eval₂RingHom (Int.castRingHom _) (Ideal.Quotient.mk _ X)) (by
      intro a ha
      have hle : cuspI ≤ RingHom.ker (Polynomial.eval₂RingHom
          (Int.castRingHom (jetRing (ZMod 2) 1)) (Ideal.Quotient.mk _ X)) := by
        rw [Ideal.span_le]
        rintro p (rfl | rfl)
        · rw [SetLike.mem_coe, RingHom.mem_ker, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow,
            ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (Set.mem_singleton_iff.mpr (by norm_num))
        · rw [SetLike.mem_coe, RingHom.mem_ker, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
            Polynomial.eval₂_C, Polynomial.eval₂_X]
          simp [two_B1]
      exact (RingHom.mem_ker).mp (hle ha))

lemma no_lift (p q : (ZMod 2)[X]) (hq : p - X = X ^ (1 + 1) * q)
    (hb : X ^ (2 * 1 + 1 + 1) ∣ p ^ 2) : False := by
  have hp : p = X * (1 + X * q) := by linear_combination hq
  rw [hp, show (X : (ZMod 2)[X]) ^ (2 * 1 + 1 + 1) = X ^ 2 * X ^ 2 by ring,
    show (X * (1 + X * q)) ^ 2 = (X : (ZMod 2)[X]) ^ 2 * (1 + X * q) ^ 2 by ring] at hb
  have h1 := (mul_dvd_mul_iff_left (pow_ne_zero 2 Polynomial.X_ne_zero)).mp hb
  have h2 : (X : (ZMod 2)[X]) ∣ (1 + X * q) ^ 2 := dvd_trans (dvd_pow_self X two_ne_zero) h1
  have h3 := Polynomial.prime_X.dvd_of_dvd_pow h2
  have h4 := (dvd_add_left (dvd_mul_right X q)).mp h3
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_one_zero] at h4
  exact one_ne_zero h4

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358777.main) := by
  intro h
  obtain ⟨D⟩ := h (Spec (CommRingCat.of Rr)) (Spec (CommRingCat.of ℤ))
    (Spec.map (CommRingCat.ofHom (algebraMap ℤ Rr)))
    (by unfold SchemeSeparated; infer_instance) (by unfold SchemeSeparated; infer_instance)
    genEtale_f lci_f smooth_Z
  obtain ⟨x', y', -, hx', -⟩ := D.newton_lift 1 (ZMod 2) _ (Spec.map (CommRingCat.ofHom jet1)) rfl
  rw [← Spec.map_preimage x', jetTruncMor, ← Spec.map_comp] at hx'
  have hφ := congrArg (fun g => g.hom (Ideal.Quotient.mk cuspI X)) (Spec.map_injective hx')
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hφ
  have hx2 : (Ideal.Quotient.mk cuspI X) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hb2 : ((Spec.preimage x').hom (Ideal.Quotient.mk cuspI X)) ^ 2 = 0 := by
    rw [← map_pow, hx2, map_zero]
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective ((Spec.preimage x').hom (Ideal.Quotient.mk cuspI X))
  rw [← hp] at hφ hb2
  simp only [truncHom, Ideal.Quotient.lift_mk, jet1, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X] at hφ
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hφ
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hb2
  obtain ⟨q, hq⟩ := hφ
  exact no_lift p q hq hb2

end

