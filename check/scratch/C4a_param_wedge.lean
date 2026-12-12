import Mathlib
/-! # C4a: measurability of parametric wedge integrals (camp 3, pure Mathlib)

First piece of the parametric primitive needed for the two-variable boundary-value glue.
The primitives produced earlier by `exists_iterated_primitive` were chosen non-constructively, so
nothing was known about how they depend on extra parameters. Here we work with the explicit
wedge integral of Mathlib (`wedgeIntegral z w f`, the integral along the horizontal-then-vertical
path from `z` to `w`) and show: if `f a z` is jointly strongly measurable in the parameter `a` and
the point `z`, then for fixed end points the wedge integral is strongly measurable in `a`.
The basic tool is the measurability of parametric interval integrals, a direct consequence of
`MeasureTheory.StronglyMeasurable.integral_prod_right`. -/
open Complex MeasureTheory Function

namespace C4a

variable {X : Type*} [MeasurableSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A parametric interval integral `a ↦ ∫ t in u..v, g a t` is strongly measurable in the
parameter when the integrand is jointly strongly measurable. -/
theorem stronglyMeasurable_intervalIntegral_param {g : X → ℝ → E}
    (hg : StronglyMeasurable (uncurry g)) (u v : ℝ) :
    StronglyMeasurable fun a => ∫ t in u..v, g a t := by
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact (hg.integral_prod_right (ν := volume.restrict (Set.uIoc u v))).const_smul _

/-- **Parametric wedge integral.** If `f : X → ℂ → E` is jointly strongly measurable, then for
fixed end points `z w` the wedge integral `wedgeIntegral z w (f a)` is strongly measurable in `a`. -/
theorem stronglyMeasurable_wedgeIntegral_param {f : X → ℂ → E}
    (hf : StronglyMeasurable (uncurry f)) (z w : ℂ) :
    StronglyMeasurable fun a => wedgeIntegral z w (f a) := by
  unfold wedgeIntegral
  have h1 : StronglyMeasurable (uncurry fun a (x : ℝ) => f a (x + z.im * I)) := by
    have hm : Measurable fun p : X × ℝ => (p.1, ((p.2 : ℂ) + z.im * I)) := by fun_prop
    exact hf.comp_measurable hm
  have h2 : StronglyMeasurable (uncurry fun a (y : ℝ) => f a (w.re + y * I)) := by
    have hm : Measurable fun p : X × ℝ => (p.1, ((w.re : ℂ) + (p.2 : ℂ) * I)) := by fun_prop
    exact hf.comp_measurable hm
  exact (stronglyMeasurable_intervalIntegral_param h1 _ _).add
    ((stronglyMeasurable_intervalIntegral_param h2 _ _).const_smul I)

/-- Measurable-function form (for `E` with its Borel structure), as used for `ℂ`-valued
integrands. -/
theorem measurable_wedgeIntegral_param {f : X → ℂ → ℂ}
    (hf : Measurable (uncurry f)) (z w : ℂ) :
    Measurable fun a => wedgeIntegral z w (f a) :=
  (stronglyMeasurable_wedgeIntegral_param hf.stronglyMeasurable z w).measurable

end C4a

#print axioms C4a.stronglyMeasurable_intervalIntegral_param
#print axioms C4a.stronglyMeasurable_wedgeIntegral_param
#print axioms C4a.measurable_wedgeIntegral_param
