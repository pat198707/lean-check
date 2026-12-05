import Mathlib
open MeasureTheory

namespace YMQ4
abbrev Spacetime := EuclideanSpace ℝ (Fin 4)
abbrev Points (n : ℕ) := PiLp 2 (fun _ : Fin n => Spacetime)


instance : Subsingleton (Points 0) := ⟨fun a b => PiLp.ext (fun i => Fin.elim0 i)⟩

theorem vol_points0 : (volume : Measure (Points 0)) Set.univ = 1 := by
  have h := (stdOrthonormalBasis ℝ (Points 0)).volume_parallelepiped
  have hU : parallelepiped (stdOrthonormalBasis ℝ (Points 0)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rw [Subsingleton.elim x 0]
    exact zero_mem_parallelepiped _
  rwa [hU] at h

theorem integral_points0 (c : ℂ) : (∫ _x : Points 0, c) = c := by
  rw [integral_const]
  simp [Measure.real, vol_points0]

end YMQ4
