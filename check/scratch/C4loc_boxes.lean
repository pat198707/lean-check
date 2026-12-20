import Mathlib
/-! # C4loc: integrability on all boxes gives local integrability on ℝ × ℝ (camp 3, pure Mathlib)

`C4e16.integral_fwdDiff_eq_zero_shear_local` asks, for one radius `R`, that `E` be integrable on every box
`[-R, R] × [A, B]`. `C4e24`/`C4e25` ask that `E` be `LocallyIntegrable` on `ℝ × ℝ`. If the box hypothesis holds for
EVERY `R`, the two agree: every compact set lies in a square box. -/

open MeasureTheory Set

namespace C4loc

theorem locallyIntegrable_of_boxes {E : ℝ × ℝ → ℂ}
    (hE : ∀ R A B : ℝ, IntegrableOn E (Prod.fst ⁻¹' Icc (-R) R ∩ Prod.snd ⁻¹' Icc A B)) :
    LocallyIntegrable E := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨r, hr⟩ := hk.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine (hE r (-r) r).mono_set ?_
  intro p hp
  have hp' : ‖p‖ ≤ r := by simpa [dist_zero_right] using hr hp
  have h1 : |p.1| ≤ r := le_trans (by simpa using norm_fst_le p) hp'
  have h2 : |p.2| ≤ r := le_trans (by simpa using norm_snd_le p) hp'
  exact ⟨abs_le.1 h1, abs_le.1 h2⟩

/-- The converse direction (any locally integrable `E` satisfies the box hypothesis of `C4e16` for every `R`). -/
theorem boxes_of_locallyIntegrable {E : ℝ × ℝ → ℂ} (hE : LocallyIntegrable E) (R A B : ℝ) :
    IntegrableOn E (Prod.fst ⁻¹' Icc (-R) R ∩ Prod.snd ⁻¹' Icc A B) := by
  have hc : IsCompact (Icc (-R) R ×ˢ Icc A B) := isCompact_Icc.prod isCompact_Icc
  exact hE.integrableOn_isCompact hc

end C4loc

#print axioms C4loc.locallyIntegrable_of_boxes
#print axioms C4loc.boxes_of_locallyIntegrable
