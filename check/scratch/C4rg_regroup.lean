import Mathlib

/-! # C4rg: regrouping a product of two (time × space) factors (camp 3, pure Mathlib)

The map `((a₀, b₀), (a₁, b₁)) ↦ ((a₀, a₁), (b₀, b₁))` is a measurable equivalence that carries
`(μ ⊗ ν) ⊗ (μ ⊗ ν)` to `(μ ⊗ μ) ⊗ (ν ⊗ ν)`. Hence an integral over two spacetime points, each split
as (time, space), can be written as an integral over the two times and the two spatial points
separately — the Fubini regrouping used to smear a two-point function in space. -/

open MeasureTheory

namespace C4rg

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- The regrouping equivalence `((a₀, b₀), (a₁, b₁)) ↦ ((a₀, a₁), (b₀, b₁))`. -/
def regroup : (A × B) × (A × B) ≃ᵐ (A × A) × (B × B) :=
  (MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl A)
      (MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl B)).trans
          MeasurableEquiv.prodAssoc)))).trans
    MeasurableEquiv.prodAssoc.symm

@[simp] lemma regroup_apply (a₀ a₁ : A) (b₀ b₁ : B) :
    regroup ((a₀, b₀), (a₁, b₁)) = ((a₀, a₁), (b₀, b₁)) := rfl

/-- `regroup` is measure preserving for product measures of s-finite factors. -/
theorem measurePreserving_regroup (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] :
    MeasurePreserving (regroup : (A × B) × (A × B) ≃ᵐ (A × A) × (B × B))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  have h1 := measurePreserving_prodAssoc μ ν (μ.prod ν)
  have hi1 := MeasurePreserving.symm _ (measurePreserving_prodAssoc ν μ ν)
  have hi2 := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id ν)
  have hi3 := measurePreserving_prodAssoc μ ν ν
  have h2 := (MeasurePreserving.id μ).prod (hi3.comp (hi2.comp hi1))
  have h3 := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ μ (ν.prod ν))
  exact h3.comp (h2.comp h1)

/-- **Regrouped integral.** -/
theorem integral_regroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] (g : (A × A) × (B × B) → E) :
    ∫ x, g (regroup x) ∂((μ.prod ν).prod (μ.prod ν)) = ∫ y, g y ∂((μ.prod μ).prod (ν.prod ν)) :=
  (measurePreserving_regroup μ ν).integral_comp' g

end C4rg

#print axioms C4rg.measurePreserving_regroup
#print axioms C4rg.integral_regroup
