import Mathlib

/-!
# An explicit modular parametrization at level 11

Source: https://mathoverflow.net/questions/155439

We treat the small-level case `N = 11` of the question, using its option of
an algebraic model with a known expression for the modular `j`-function.
The source model is `w^2 - w = z^3 - z^2 - 10*z - 20`, with its `j`-map as in
Nadir Hajouji, *Supersingular Isogeny Graphs from Algebraic Modular Curves*,
Appendix A.1 (https://arxiv.org/abs/2303.09096). We use this published model
and `j`-formula as algebraic input.

The target is Cremona 11a2 (LMFDB 11.a1), of conductor 11, with equation
`y^2 + y = x^3 - x^2 - 7820*x - 263580` (https://www.lmfdb.org/EllipticCurve/Q/11/a/).
The exact claim is that the explicit rational functions given below define a
pullback `ℚ(E) → ℚ(X₀(11))`. This realizes
the subfield requested in the question. We also check that the denominator
of the supplied `j`-map is nonzero in the source function field.
-/

namespace OMA.S_mo_155439

open WeierstrassCurve

def model : Affine ℚ := ⟨0, -1, -1, -10, -20⟩

def target : Affine ℚ := ⟨0, -1, 1, -7820, -263580⟩

/-- The equation of an affine Weierstrass curve over the rational x-line. -/
noncomputable def equation (W : Affine ℚ) : Polynomial (RatFunc ℚ) :=
  W.polynomial.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))

instance (W : Affine ℚ) : Fact (Irreducible (equation W)) :=
  ⟨(W.monic_polynomial.irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc ℚ)).mp W.irreducible_polynomial⟩

/-- The function field of the affine equation, adjoining y to the rational x-line. -/
abbrev CurveField (W : Affine ℚ) := AdjoinRoot (equation W)

noncomputable def xCoord (W : Affine ℚ) : CurveField W :=
  algebraMap (RatFunc ℚ) (CurveField W) RatFunc.X

noncomputable def yCoord (W : Affine ℚ) : CurveField W :=
  AdjoinRoot.root (equation W)

noncomputable def jNumerator (z w : CurveField model) : CurveField model :=
  (z^4 + 12*z^3 - 8*z^2*w - 114*z^2 + 40*z*w + 140*z - 32*w + 217)^3

noncomputable def jDenominator (z w : CurveField model) : CurveField model :=
  (-5*z + w + 19) * (4*z^2 - z*w - 29*z + 4*w + 51)^2

noncomputable def modularJ : CurveField model :=
  jNumerator (xCoord model) (yCoord model) / jDenominator (xCoord model) (yCoord model)

noncomputable def mapX {K : Type} [Field K] (z : K) : K :=
  z + 110/(z-5) + 121/(z-5)^2 + 1452/(z-16) + 14641/(z-16)^2

noncomputable def mapXDerivative {K : Type} [Field K] (z : K) : K :=
  1 - 110/(z-5)^2 - 242/(z-5)^3 - 1452/(z-16)^2 - 29282/(z-16)^3

noncomputable def mapY (z w : CurveField model) : CurveField model :=
  ((2*w-1) * mapXDerivative z - 1)/2

theorem core {F : Type} [Field F] [CharZero F] (z w u v : F) (hu : u * (z - 5) = 1)
    (hv : v * (z - 16) = 1) (hw : w ^ 2 - w = z ^ 3 - z ^ 2 - 10 * z - 20) :
    (((2*w-1) * (1 - 110*u^2 - 242*u^3 - 1452*v^2 - 29282*v^3) - 1)/2) ^ 2 +
      ((2*w-1) * (1 - 110*u^2 - 242*u^3 - 1452*v^2 - 29282*v^3) - 1)/2 =
    (z + 110*u + 121*u^2 + 1452*v + 14641*v^2) ^ 3 - (z + 110*u + 121*u^2 + 1452*v + 14641*v^2) ^ 2
      - 7820 * (z + 110*u + 121*u^2 + 1452*v + 14641*v^2) - 263580 := by
  linear_combination (58564*u^5*z^2 + 234256*u^5*z + 585640*u^5 + 53240*u^4*z^2 + 271524*u^4*z + 1059476*u^4 - 58461513*u^3*v^2 - 483153*u^3*v + 12100*u^3*z^2 + 101640*u^3*z + 614801*u^3 + 14172488*u^2*v^3*z^2 + 56689952*u^2*v^3*z + 180699222*u^2*v^3 + 702768*u^2*v^2*z^2 + 2811072*u^2*v^2*z - 106191173*u^2*v^2 - 292820*u^2*v - 484*u^2*z^2 + 10164*u^2*z + 77440*u^2 - 7073843073*u*v^4 + 6442040*u*v^3*z^2 + 39940648*u*v^3*z - 475905705*u*v^3 + 319440*u*v^2*z^2 + 1980528*u*v^2*z - 68692910*u*v^2 - 175692*u*v - 220*u*z^2 - 1727*u*z - 32329*u - 7073843073*v^4 + 6442040*v^3*z - 570764744*v^3 + 319440*v^2*z - 19605630*v^2 - 151734*v - 550*z - 4257) * hu + (58461513*u^4*v + 483153*u^4 - 38974342*u^3*v^2 + 113218853*u^3*v + 292820*u^3 + 7073843073*u^2*v^3 + 667878497*u^2*v^2 + 67582856*u^2*v - 878460*u^2 + 7073843073*u*v^3 + 642915592*u*v^2 + 13520298*u*v - 806586*u + 857435524*v^5*z^2 + 12861532860*v^5*z + 197210170520*v^5 + 85034928*v^4*z^2 + 2132959444*v^4*z + 46138534684*v^4 + 2108304*v^3*z^2 + 116659488*v^3*z + 3335351569*v^3 - 58564*v^2*z^2 + 1229844*v^2*z + 15812280*v^2 - 2904*v*z^2 - 146047*v*z - 7054058*v - 7260*z - 259303) * hv + ((-242*u^3 - 110*u^2 - 29282*v^3 - 1452*v^2 + 1)^2) * hw

theorem mapX_eq {F : Type} [Field F] (z : F) : mapX z =
    z + 110*(z-5)⁻¹ + 121*((z-5)⁻¹)^2 + 1452*(z-16)⁻¹ + 14641*((z-16)⁻¹)^2 := by
  simp only [mapX, div_eq_mul_inv, ← inv_pow] <;> ring

theorem mapXD_eq {F : Type} [Field F] (z : F) : mapXDerivative z =
    1 - 110*((z-5)⁻¹)^2 - 242*((z-5)⁻¹)^3 - 1452*((z-16)⁻¹)^2 - 29282*((z-16)⁻¹)^3 := by
  simp only [mapXDerivative, div_eq_mul_inv, ← inv_pow] <;> ring

theorem X_sub_ne (c : ℚ) : (RatFunc.X : RatFunc ℚ) - algebraMap ℚ (RatFunc ℚ) c ≠ 0 := by
  intro h
  apply RatFunc.transcendental_X (K := ℚ)
  rw [sub_eq_zero.mp h]
  exact isAlgebraic_algebraMap c

theorem X_sub_ne' (n : ℕ) [n.AtLeastTwo] :
    (RatFunc.X : RatFunc ℚ) - (OfNat.ofNat n : RatFunc ℚ) ≠ 0 := by
  have := X_sub_ne (OfNat.ofNat n)
  rwa [map_ofNat] at this

noncomputable def tX : RatFunc ℚ := mapX (RatFunc.X : RatFunc ℚ)

open Polynomial in
theorem tX_ne_C : ¬ ∃ c, tX = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have h5 : (RatFunc.X : RatFunc ℚ) - 5 ≠ 0 := X_sub_ne' 5
  have h16 : (RatFunc.X : RatFunc ℚ) - 16 ≠ 0 := X_sub_ne' 16
  have hu := inv_mul_cancel₀ h5
  have hv := inv_mul_cancel₀ h16
  have hN : algebraMap ℚ[X] (RatFunc ℚ) (X*(X-5)^2*(X-16)^2 + 110*(X-5)*(X-16)^2 + 121*(X-16)^2
      + 1452*(X-16)*(X-5)^2 + 14641*(X-5)^2) =
      tX * algebraMap ℚ[X] (RatFunc ℚ) ((X-5)^2*(X-16)^2) := by
    simp only [tX, mapX_eq, map_add, map_mul, map_sub, map_pow, RatFunc.algebraMap_X, map_ofNat]
    linear_combination (-(110*((RatFunc.X : RatFunc ℚ)-16)^2*((RatFunc.X : RatFunc ℚ)-5)
      + 121*((RatFunc.X : RatFunc ℚ)-16)^2*((RatFunc.X - 5)⁻¹*((RatFunc.X : RatFunc ℚ)-5)+1))) * hu
      - (1452*((RatFunc.X : RatFunc ℚ)-5)^2*((RatFunc.X : RatFunc ℚ)-16)
      + 14641*((RatFunc.X : RatFunc ℚ)-5)^2*((RatFunc.X - 16)⁻¹*((RatFunc.X : RatFunc ℚ)-16)+1)) * hv
  rw [hc, ← RatFunc.algebraMap_C, ← map_mul] at hN
  have := congrArg (Polynomial.eval 5) (RatFunc.algebraMap_injective ℚ hN)
  norm_num at this

noncomputable def sig : RatFunc ℚ →ₐ[ℚ] RatFunc ℚ :=
  RatFunc.liftAlgHom (Polynomial.aeval tX)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp (RatFunc.transcendental_of_ne_C tX tX_ne_C)))

theorem sig_X : sig RatFunc.X = tX := by
  rw [sig, RatFunc.liftAlgHom_apply, RatFunc.num_X, RatFunc.denom_X, Polynomial.aeval_X, map_one,
    div_one]

theorem eval_eq (W : Affine ℚ) {F : Type} [Field F] (g : RatFunc ℚ →+* F) (x y : F)
    (hg : g RatFunc.X = x) :
    (equation W).eval₂ g y = y ^ 2 + algebraMap ℚ F W.a₁ * x * y + algebraMap ℚ F W.a₃ * y -
      (x ^ 3 + algebraMap ℚ F W.a₂ * x ^ 2 + algebraMap ℚ F W.a₄ * x + algebraMap ℚ F W.a₆) := by
  have hcomp : g.comp (algebraMap (Polynomial ℚ) (RatFunc ℚ)) =
      Polynomial.eval₂RingHom (algebraMap ℚ F) x := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_rat _ _
    · simp [RatFunc.algebraMap_X, hg]
  rw [equation, Polynomial.eval₂_map, hcomp]
  simp only [WeierstrassCurve.Affine.polynomial, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.coe_eval₂RingHom]
  ring

theorem lin_ne (a b : RatFunc ℚ) (hb : b ≠ 0) :
    algebraMap (RatFunc ℚ) (CurveField model) a +
      algebraMap (RatFunc ℚ) (CurveField model) b * yCoord model ≠ 0 := by
  intro h
  have hm : AdjoinRoot.mk (equation model) (Polynomial.C a + Polynomial.C b * Polynomial.X) = 0 := by
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    simpa [yCoord, AdjoinRoot.algebraMap_eq] using h
  rw [AdjoinRoot.mk_eq_zero] at hm
  have hne : Polynomial.C a + Polynomial.C b * Polynomial.X ≠ 0 := by
    intro h0
    apply hb
    simpa using congrArg (fun p => Polynomial.coeff p 1) h0
  have h1 := Polynomial.natDegree_le_of_dvd hm hne
  have h2 : (equation model).natDegree = 2 := by
    rw [equation, Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℚ),
      WeierstrassCurve.Affine.natDegree_polynomial]
  have h3 : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by compute_degree
  omega

theorem main :
    jDenominator (xCoord model) (yCoord model) ≠ 0 ∧
    ∃ pullback : CurveField target →ₐ[ℚ] CurveField model,
      pullback (xCoord target) = mapX (xCoord model) ∧
      pullback (yCoord target) = mapY (xCoord model) (yCoord model) := by
  haveI : CharZero (CurveField model) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (CurveField model)).injective
  have h5R : (RatFunc.X : RatFunc ℚ) - 5 ≠ 0 := X_sub_ne' 5
  have h16R : (RatFunc.X : RatFunc ℚ) - 16 ≠ 0 := X_sub_ne' 16
  have h5 : xCoord model - 5 ≠ 0 := by
    intro h; apply h5R; apply (algebraMap (RatFunc ℚ) (CurveField model)).injective
    rw [map_sub, map_ofNat, map_zero]; exact h
  have h16 : xCoord model - 16 ≠ 0 := by
    intro h; apply h16R; apply (algebraMap (RatFunc ℚ) (CurveField model)).injective
    rw [map_sub, map_ofNat, map_zero]; exact h
  have hw0 := AdjoinRoot.eval₂_root (equation model)
  rw [← AdjoinRoot.algebraMap_eq,
    eval_eq model (algebraMap (RatFunc ℚ) (CurveField model)) (xCoord model) _ rfl] at hw0
  have hw : yCoord model ^ 2 - yCoord model =
      xCoord model ^ 3 - xCoord model ^ 2 - 10 * xCoord model - 20 := by
    simp only [model, map_zero, map_one, map_neg, map_ofNat] at hw0
    linear_combination hw0
  constructor
  · have h4 : (4 : RatFunc ℚ) - RatFunc.X ≠ 0 := by
      intro h; apply X_sub_ne' 4; linear_combination -h
    have e1 : algebraMap (RatFunc ℚ) (CurveField model) (19 - 5 * RatFunc.X) +
        algebraMap (RatFunc ℚ) (CurveField model) 1 * yCoord model =
        -5 * xCoord model + yCoord model + 19 := by
      simp only [xCoord, map_sub, map_mul, map_ofNat, map_one]; ring
    have e2 : algebraMap (RatFunc ℚ) (CurveField model) (4 * RatFunc.X ^ 2 - 29 * RatFunc.X + 51) +
        algebraMap (RatFunc ℚ) (CurveField model) (4 - RatFunc.X) * yCoord model =
        4 * xCoord model ^ 2 - xCoord model * yCoord model - 29 * xCoord model +
          4 * yCoord model + 51 := by
      simp only [xCoord, map_sub, map_mul, map_add, map_pow, map_ofNat]; ring
    have n1 : -5 * xCoord model + yCoord model + 19 ≠ 0 := by
      rw [← e1]; exact lin_ne _ _ one_ne_zero
    have n2 : 4 * xCoord model ^ 2 - xCoord model * yCoord model - 29 * xCoord model +
        4 * yCoord model + 51 ≠ 0 := by
      rw [← e2]; exact lin_ne _ _ h4
    exact mul_ne_zero n1 (pow_ne_zero 2 n2)
  · let ψ : RatFunc ℚ →+* CurveField model :=
      (algebraMap (RatFunc ℚ) (CurveField model)).comp sig.toRingHom
    have hψ : ψ RatFunc.X = mapX (xCoord model) := by
      simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, sig_X, tX,
        xCoord, mapX, map_add, map_div₀, map_pow, map_sub, map_ofNat]
    have hroot : (equation target).eval₂ ψ (mapY (xCoord model) (yCoord model)) = 0 := by
      rw [eval_eq target ψ _ _ hψ]
      simp only [target, map_zero, map_one, map_neg, map_ofNat]
      have key := core (xCoord model) (yCoord model) (xCoord model - 5)⁻¹ (xCoord model - 16)⁻¹
        (inv_mul_cancel₀ h5) (inv_mul_cancel₀ h16) hw
      rw [mapX_eq]
      simp only [mapY, mapXD_eq]
      linear_combination key
    refine ⟨(AdjoinRoot.lift ψ _ hroot).toRatAlgHom, ?_, ?_⟩
    · change AdjoinRoot.lift ψ _ hroot (xCoord target) = _
      rw [xCoord, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, hψ]
    · change AdjoinRoot.lift ψ _ hroot (yCoord target) = _
      rw [yCoord, AdjoinRoot.lift_root]

end OMA.S_mo_155439

#print axioms OMA.S_mo_155439.main
