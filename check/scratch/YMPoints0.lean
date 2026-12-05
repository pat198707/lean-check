import Mathlib
open MeasureTheory

namespace YMQ4
abbrev Spacetime := EuclideanSpace ℝ (Fin 4)
abbrev Points (n : ℕ) := PiLp 2 (fun _ : Fin n => Spacetime)

#synth MeasureSpace (Points 0)

theorem vol_points0 : (volume : Measure (Points 0)) Set.univ = 1 := by
  first
  | simp
  | (haveI : Subsingleton (Points 0) := inferInstance; simp)
  | exact?

theorem integral_points0 (c : ℂ) : (∫ _x : Points 0, c) = c := by
  rw [integral_const]
  simp [Measure.real, vol_points0]

end YMQ4
