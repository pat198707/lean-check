import Mathlib

/-! # C4hm: joint measurability of a parametric family that is continuous on an open set (camp 3, pure Mathlib)

Let `f : S → ℂ → ℂ`. If `w ↦ f p w` is continuous on a measurable set `U ⊆ ℂ` for every parameter `p`, and
`p ↦ f p w` is measurable for every `w ∈ U`, then the function `(p, w) ↦ f p w` cut off to `0` outside `U`
is strongly measurable on `S × ℂ` (a Carathéodory-type statement). It supplies the joint measurability
hypothesis of the boundary-value chain for a spatially smeared continuation, with `U` the upper half-plane. -/

open MeasureTheory Set

namespace C4hm

variable {S : Type*} [MeasurableSpace S]

/-- **Carathéodory on a subset.** Continuity in `w` on `U` and measurability in `p` give joint
measurability of the cut-off family. -/
theorem measurable_uncurry_cut {f : S → ℂ → ℂ} {U : Set ℂ} (hU : MeasurableSet U)
    (hc : ∀ p, ContinuousOn (f p) U) (hm : ∀ w ∈ U, Measurable fun p => f p w) :
    Measurable (Function.uncurry fun p w => U.indicator (f p) w) := by
  set s : Set (S × ℂ) := {x | x.2 ∈ U} with hs
  have hsm : MeasurableSet s := measurable_snd hU
  refine measurable_of_restrict_of_restrict_compl hsm ?_ ?_
  · -- on `s` the function is `(p, w) ↦ f p w`, written through `↥U × S`
    let u : U → S → ℂ := fun i p => f p i
    have hu : Measurable (Function.uncurry u) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun p => (hc p).restrict) (fun i => hm i.1 i.2)
    let φ : s → U × S := fun x => (⟨x.1.2, x.2⟩, x.1.1)
    have hφ : Measurable φ :=
      (measurable_subtype_coe.snd.subtype_mk).prodMk measurable_subtype_coe.fst
    have heq : s.restrict (Function.uncurry fun p w => U.indicator (f p) w)
        = Function.uncurry u ∘ φ := by
      funext x
      simp only [Set.restrict_apply, Function.uncurry_apply_pair, Function.comp_apply, φ, u]
      exact Set.indicator_of_mem x.2 (f x.1.1)
    rw [heq]
    exact hu.comp hφ
  · -- off `s` it is `0`
    have heq : sᶜ.restrict (Function.uncurry fun p w => U.indicator (f p) w) = fun _ => 0 := by
      funext x
      have hx : x.1.2 ∉ U := x.2
      simp only [Set.restrict_apply, Function.uncurry_apply_pair]
      exact Set.indicator_of_notMem hx (f x.1.1)
    rw [heq]
    exact measurable_const

/-- Strongly measurable form (the shape `StronglyMeasurable (Function.uncurry f)` used downstream). -/
theorem stronglyMeasurable_uncurry_cut {f : S → ℂ → ℂ} {U : Set ℂ} (hU : MeasurableSet U)
    (hc : ∀ p, ContinuousOn (f p) U) (hm : ∀ w ∈ U, Measurable fun p => f p w) :
    StronglyMeasurable (Function.uncurry fun p w => U.indicator (f p) w) :=
  (measurable_uncurry_cut hU hc hm).stronglyMeasurable

/-- Upper half-plane version with holomorphy (as in the boundary-value chain). -/
theorem stronglyMeasurable_uncurry_uhp {f : S → ℂ → ℂ}
    (hF : ∀ p, DifferentiableOn ℂ (f p) {w : ℂ | 0 < w.im})
    (hm : ∀ w : ℂ, 0 < w.im → Measurable fun p => f p w) :
    StronglyMeasurable (Function.uncurry fun p w => {w : ℂ | 0 < w.im}.indicator (f p) w) :=
  stronglyMeasurable_uncurry_cut (measurableSet_lt measurable_const Complex.measurable_im)
    (fun p => (hF p).continuousOn) hm

/-- The cut-off agrees with `f p` on the upper half-plane, so holomorphy there is unchanged. -/
theorem differentiableOn_cut_uhp {f : S → ℂ → ℂ}
    (hF : ∀ p, DifferentiableOn ℂ (f p) {w : ℂ | 0 < w.im}) (p : S) :
    DifferentiableOn ℂ (fun w => {w : ℂ | 0 < w.im}.indicator (f p) w) {w : ℂ | 0 < w.im} :=
  (hF p).congr fun w hw => Set.indicator_of_mem hw (f p)

end C4hm

#print axioms C4hm.measurable_uncurry_cut
#print axioms C4hm.stronglyMeasurable_uncurry_cut
#print axioms C4hm.stronglyMeasurable_uncurry_uhp
#print axioms C4hm.differentiableOn_cut_uhp
