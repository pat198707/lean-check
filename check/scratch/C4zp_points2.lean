import Mathlib
/-! # C4zp: two-point configuration space splits measure-preservingly into two factors (camp 3, pure Mathlib)

For a finite-dimensional real inner product space `E` (for example spacetime), the `L²` product
`PiLp 2 (fun _ : Fin 2 => E)` (the type of two-point configurations) is linearly isometric to `WithLp 2 (E × E)`,
hence the map `x ↦ (x 0, x 1)` is measure preserving onto `E × E` with the product measure. Consequence:
an integral over two-point configurations is an iterated integral over the two points. The pinned Mathlib has
the `EuclideanSpace` and `WithLp 2 (U × V)` versions, but not this `PiLp` one. -/

open MeasureTheory

namespace C4zp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `PiLp 2 (Fin 2 → E)` is linearly isometric to `WithLp 2 (E × E)`. -/
noncomputable def finTwoIso : PiLp 2 (fun _ : Fin 2 => E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) :=
  LinearEquiv.isometryOfInner
    { toFun := fun x => WithLp.toLp 2 (x 0, x 1)
      invFun := fun q => WithLp.toLp 2 ![(WithLp.ofLp q).1, (WithLp.ofLp q).2]
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      left_inv := fun x => by
        apply WithLp.ofLp_injective 2
        funext i
        fin_cases i <;> rfl
      right_inv := fun q => rfl }
    (fun x y => by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_inner_apply,
        PiLp.inner_apply, Fin.sum_univ_two] <;> rfl)

lemma finTwoIso_apply (x : PiLp 2 (fun _ : Fin 2 => E)) :
    WithLp.ofLp (finTwoIso x) = (x 0, x 1) := rfl

/-- The two-point split `x ↦ (x 0, x 1)` is measure preserving. -/
theorem measurePreserving_split :
    MeasurePreserving (fun x : PiLp 2 (fun _ : Fin 2 => E) => (x 0, x 1))
      (volume : Measure (PiLp 2 (fun _ : Fin 2 => E))) (volume : Measure (E × E)) := by
  have h1 := (finTwoIso (E := E)).measurePreserving
  have h2 := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E E
  exact h2.comp h1

/-- The two-point split as a measurable equivalence. -/
noncomputable def splitEquiv : PiLp 2 (fun _ : Fin 2 => E) ≃ᵐ E × E :=
  (finTwoIso (E := E)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (E × E)).symm

lemma splitEquiv_apply (x : PiLp 2 (fun _ : Fin 2 => E)) : splitEquiv x = (x 0, x 1) := rfl

/-- **Integral over two-point configurations = iterated integral over the two points.** -/
theorem integral_points_two {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (H : PiLp 2 (fun _ : Fin 2 => E) → G) :
    ∫ x, H x = ∫ p : E × E, H (splitEquiv.symm p) := by
  have hmp : MeasurePreserving (splitEquiv (E := E)) := by
    have : (splitEquiv (E := E) : PiLp 2 (fun _ : Fin 2 => E) → E × E) = fun x => (x 0, x 1) := rfl
    rw [this]
    exact measurePreserving_split
  rw [← hmp.integral_comp']
  simp only [MeasurableEquiv.symm_apply_apply]

end C4zp

#print axioms C4zp.measurePreserving_split
#print axioms C4zp.integral_points_two
