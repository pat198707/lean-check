import Mathlib
open MeasureTheory
abbrev S4 := EuclideanSpace ℝ (Fin 4)
abbrev P1 := PiLp 2 (fun _ : Fin 1 => S4)
#synth MeasureSpace P1
#check @PiLp.volume_preserving_ofLp
#check @EuclideanSpace.volume_preserving_measurableEquiv
#check @PiLp.volume_preserving_measurableEquiv
#check @MeasureTheory.volume_preserving_piFinSuccAbove
#check @MeasureTheory.measurePreserving_piFinSuccAbove
#check @MeasureTheory.volume_preserving_funUnique
#check @MeasureTheory.measurePreserving_funUnique
#check @MeasurableEquiv.piFinSuccAbove
#check @MeasurableEquiv.piFinSnoc
#check @MeasureTheory.volume_preserving_piFinSnoc
#check @HasCompactSupport.toSchwartzMap
#check @SchwartzMap.ofCompactSupport
#check @EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
#check @PiLp.volume_preserving_toLp
example : MeasurePreserving (fun x : P1 => x.ofLp 0) := by exact?
example (g : S4 → ℂ) (hg : ContDiff ℝ ⊤ g) (hc : HasCompactSupport g) : ∃ f : SchwartzMap S4 ℂ, ⇑f = g := by exact?
example : MeasurePreserving (fun x : S4 => x.ofLp) := by exact?
example : MeasurePreserving (fun x : Fin 4 → ℝ => (x (Fin.last 3), fun i : Fin 3 => x i.castSucc)) := by exact?
