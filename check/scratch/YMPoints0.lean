import Mathlib
open MeasureTheory

namespace YMQ4
abbrev Spacetime := EuclideanSpace ℝ (Fin 4)
abbrev Points (n : ℕ) := PiLp 2 (fun _ : Fin n => Spacetime)


instance : Subsingleton (Points 0) := ⟨fun _ _ => PiLp.ext (fun i => Fin.elim0 i)⟩

theorem vol_points0 : (volume : Measure (Points 0)) Set.univ = 1 := by
  have h := (stdOrthonormalBasis ℝ (Points 0)).volume_parallelepiped
  have hU : parallelepiped (stdOrthonormalBasis ℝ (Points 0)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    first
    | exact ⟨0, Set.left_mem_Icc.2 zero_le_one, Subsingleton.elim _ _⟩
    | (rw [mem_parallelepiped_iff]; exact ⟨0, Set.left_mem_Icc.2 zero_le_one, Subsingleton.elim _ _⟩)
  rwa [hU] at h

theorem integral_points0 (c : ℂ) : (∫ _x : Points 0, c) = c := by
  rw [integral_const]
  simp [Measure.real, vol_points0]

end YMQ4
