import Mathlib
/-! # C4e29: continuity of an edge slice from local edge pieces (camp 3, pure Mathlib)

The polynomial-slice step needs every slice `u ↦ E (p, u)` to be continuous on all of `ℝ`, while edge continuity of a
primitive chain is only known on one rectangle `(A, B) × [0, c)` at a time. Continuity is local, so it is enough that
every real point lies in some open interval on which the slice agrees with the real-edge values of a function that is
continuous on the corresponding half-closed rectangle. -/

namespace C4e29

open Set

/-- A function `ℝ → ℂ` that is continuous on an open interval around every point is continuous. -/
theorem continuous_of_local {g : ℝ → ℂ}
    (h : ∀ u : ℝ, ∃ A B : ℝ, u ∈ Ioo A B ∧ ContinuousOn g (Ioo A B)) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨A, B, hu, hg⟩ := h u
  exact hg.continuousAt (Ioo_mem_nhds hu.1 hu.2)

/-- **Local edge pieces give a continuous slice.** If around every real point `u` there is an interval `(A, B)` and a
function `F`, continuous on `(A, B) × [0, c)`, whose real-edge values agree with `g` on `(A, B)`, then `g` is
continuous on `ℝ`. -/
theorem continuous_of_local_edge {c : ℝ} (hc : 0 < c) {g : ℝ → ℂ}
    (h : ∀ u : ℝ, ∃ A B : ℝ, ∃ F : ℂ → ℂ, u ∈ Ioo A B ∧
      ContinuousOn F (Ioo A B ×ℂ Ico 0 c) ∧ ∀ x ∈ Ioo A B, g x = F x) :
    Continuous g := by
  refine continuous_of_local fun u => ?_
  obtain ⟨A, B, F, hu, hF, hgF⟩ := h u
  refine ⟨A, B, hu, ?_⟩
  have hmap : MapsTo (fun x : ℝ => (x : ℂ)) (Ioo A B) (Ioo A B ×ℂ Ico 0 c) := by
    intro x hx
    rw [Complex.mem_reProdIm]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hx, le_refl 0, hc⟩
  exact (hF.comp Complex.continuous_ofReal.continuousOn hmap).congr fun x hx => hgF x hx

end C4e29

#print axioms C4e29.continuous_of_local
#print axioms C4e29.continuous_of_local_edge
