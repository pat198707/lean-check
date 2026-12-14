import Mathlib

/-!
The zero-section square in Fulton's Intersection Theory, Corollary 6.5.

Source: https://mathoverflow.net/questions/511854

The question asks which Cartesian square has the section `s : X → E` along
the bottom and its zero scheme `Z(s)` at the upper left. The answer uses the
zero section `z : X → E` on the right. The upper right is `X`, and both
maps from `Z(s)` to `X` are the zero-scheme inclusion. The left arrow is
proper, as the base change of the closed immersion `z`. The square holds
for any two sections of a common projection, including any vector bundle rank.

Fulton's Theorem 6.2(a) in this square compares `i_*s^!_z(β)` with
`s^*(z_*β)`, for `β ∈ A_k(X)`. Thus the upper refined pullback has source
`A_k(X)`. The printed claim that every `α ∈ A_k(E)` has a class on `Z(s)`
pushing to `(π^*)⁻¹(α)` fails. Take the trivial line over `Spec ℚ`, the
constant section `1`, and `k = d = 1`. The zero scheme is empty. Its
degree-zero Chow group is free abelian on its empty set of points. The
degree-zero Chow group of the base point is `ℤ` by degree. In both cases
there are no one-dimensional integral subschemes to give relations. By the
flat pullback isomorphism in the first part of the corollary, the image of
`1` has inverse image `1`, and no class on the empty zero scheme can push
forward to `1`. The statement uses only this given flat pullback isomorphism
and the two explicit degree-zero Chow groups for the counterexample.
-/

namespace OMA.S_mo_511854

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable def zeroScheme {X E : Scheme} (s z : X ⟶ E) : Scheme :=
  equalizer s z

noncomputable def zeroInclusion {X E : Scheme} (s z : X ⟶ E) :
    zeroScheme s z ⟶ X :=
  equalizer.ι s z

noncomputable def point : Scheme :=
  Spec (CommRingCat.of ℚ)

noncomputable def line : Scheme :=
  Spec (CommRingCat.of (Polynomial ℚ))

noncomputable def lineProjection : line ⟶ point :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

noncomputable def constantSection (a : ℚ) : point ⟶ line :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

theorem main :
    (∀ (X E : Scheme) (π : E ⟶ X) (s z : X ⟶ E),
      s ≫ π = 𝟙 X → z ≫ π = 𝟙 X →
      IsPullback (zeroInclusion s z) (zeroInclusion s z) z s ∧
        (IsClosedImmersion z → IsProper (zeroInclusion s z))) ∧
    ((∀ a : ℚ, constantSection a ≫ lineProjection = 𝟙 point) ∧
      IsEmpty (zeroScheme (constantSection 1) (constantSection 0)) ∧
      ∀ (A : Type) [AddCommGroup A] (flatPull : ℤ ≃+ A)
        (push : (zeroScheme (constantSection 1) (constantSection 0) →₀ ℤ) →+ ℤ),
        ¬ ∃ β, push β = flatPull.symm (flatPull 1)) := by
  sorry

end OMA.S_mo_511854


-- Problem: mo-511854: The zero-section square in Fulton, Corollary 6.5
-- Upstream: formal-conjectures statements/mo-511854.lean:0 (declaration OMA.S_mo_511854.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: two sections of a common projection have an equal pair of maps from any test scheme (compose with
-- the projection), so the equalizer gives the pullback square, and properness is base change. The sections 1 and 0
-- of the affine line are disjoint (X lies in one prime and not the other), so the zero scheme is empty,
-- its free abelian group is zero, and no class can push forward to 1.

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_511854

namespace OMA.Sol_S_mo_511854

theorem isPullback_zero {X E : Scheme} (π : E ⟶ X) (s z : X ⟶ E)
    (hs : s ≫ π = 𝟙 X) (hz : z ≫ π = 𝟙 X) :
    IsPullback (zeroInclusion s z) (zeroInclusion s z) z s := by
  have key : ∀ {W : Scheme} (f g : W ⟶ X), f ≫ z = g ≫ s → f = g := by
    intro W f g h
    have h' := congrArg (fun q => q ≫ π) h
    simpa [Category.assoc, hs, hz] using h'
  refine ⟨⟨(equalizer.condition s z).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun t => equalizer.lift t.fst (by
      have h := key t.fst t.snd t.condition
      rw [t.condition, ← h])) ?_ ?_ ?_⟩⟩
  · intro t
    exact equalizer.lift_ι _ _
  · intro t
    exact (equalizer.lift_ι _ _).trans (key t.fst t.snd t.condition)
  · intro t m h1 _
    apply equalizer.hom_ext
    rw [equalizer.lift_ι]
    exact h1

theorem section_eq (a : ℚ) : constantSection a ≫ lineProjection = 𝟙 point := by
  unfold constantSection lineProjection point
  have h : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id ℚ :=
    RingHom.ext fun q => by simp
  have e : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* Polynomial ℚ)) =
        𝟙 (Spec (CommRingCat.of ℚ)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
    exact Spec.map_id _
  exact e

theorem sections_disjoint (p : PrimeSpectrum ℚ)
    (h3 : PrimeSpectrum.comap (Polynomial.evalRingHom (1 : ℚ)) p =
      PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℚ)) p) : False := by
  have h0 : (Polynomial.X : Polynomial ℚ) ∈
      (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℚ)) p).asIdeal := by
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    simp
  rw [← h3, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at h0
  apply p.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  simpa using h0

theorem zero_empty : IsEmpty (zeroScheme (constantSection 1) (constantSection 0)) := by
  refine ⟨fun x => ?_⟩
  have key : ∀ x : ↥(equalizer (constantSection 1) (constantSection 0)), False := by
    intro x
    have h := equalizer.condition (constantSection 1) (constantSection 0)
    have h2 : (equalizer.ι (constantSection 1) (constantSection 0) ≫ constantSection 1) x =
        (equalizer.ι (constantSection 1) (constantSection 0) ≫ constantSection 0) x := by
      rw [h]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2
    exact sections_disjoint _ h2
  exact key x

theorem main_aux :
    (∀ (X E : Scheme) (π : E ⟶ X) (s z : X ⟶ E),
      s ≫ π = 𝟙 X → z ≫ π = 𝟙 X →
      IsPullback (zeroInclusion s z) (zeroInclusion s z) z s ∧
        (IsClosedImmersion z → IsProper (zeroInclusion s z))) ∧
    ((∀ a : ℚ, constantSection a ≫ lineProjection = 𝟙 point) ∧
      IsEmpty (zeroScheme (constantSection 1) (constantSection 0)) ∧
      ∀ (A : Type) [AddCommGroup A] (flatPull : ℤ ≃+ A)
        (push : (zeroScheme (constantSection 1) (constantSection 0) →₀ ℤ) →+ ℤ),
        ¬ ∃ β, push β = flatPull.symm (flatPull 1)) := by
  refine ⟨fun X E π s z hs hz => ⟨isPullback_zero π s z hs hz, fun h => ?_⟩,
    section_eq, zero_empty, ?_⟩
  · have hp : IsProper z := inferInstance
    exact MorphismProperty.of_isPullback (P := @IsProper) (isPullback_zero π s z hs hz) hp
  · rintro A _ flatPull push ⟨β, hβ⟩
    haveI := zero_empty
    have h0 : β = 0 := Finsupp.ext fun x => (zero_empty.false x).elim
    rw [h0, map_zero, AddEquiv.symm_apply_apply] at hβ
    exact zero_ne_one hβ

end OMA.Sol_S_mo_511854

theorem OMA.solution : type_of% @OMA.S_mo_511854.main := OMA.Sol_S_mo_511854.main_aux

#print axioms OMA.solution
