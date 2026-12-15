import Mathlib
/-! # C4c part 14: interval pairing ⇒ whole-line pairing with a clamped continuous edge value (camp 3, pure Mathlib)

Bookkeeping for gap (c): C4am's edge value is only continuous on a strip, and its pairing is an interval integral
over `[A, B]`. Clamping `x ↦ e0 (projIcc A B x)` gives a function continuous on all of `ℝ`, equal to `e0` on `[A, B]`,
whose whole-line pairing with `φ^(m)` (`tsupport φ ⊆ Ioo A B`) is the interval pairing (C4c13's `hpair` shape).
* `C4c14.continuous_clamp`, `C4c14.clamp_eq`, `C4c14.intervalIntegral_eq_integral_clamp`. -/

open MeasureTheory Set Filter
open scoped ContDiff

namespace C4c14

/-- Clamped extension of a function on `[A, B]` to all of `ℝ`. -/
noncomputable def clamp {A B : ℝ} (hAB : A ≤ B) (e0 : ℝ → ℂ) (x : ℝ) : ℂ := e0 (projIcc A B hAB x)

theorem continuous_clamp {A B : ℝ} (hAB : A ≤ B) {e0 : ℝ → ℂ} (he : ContinuousOn e0 (Icc A B)) :
    Continuous (clamp hAB e0) :=
  he.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x => (projIcc A B hAB x).2

theorem clamp_eq {A B : ℝ} (hAB : A ≤ B) (e0 : ℝ → ℂ) {x : ℝ} (hx : x ∈ Icc A B) :
    clamp hAB e0 x = e0 x := by
  simp [clamp, projIcc_of_mem hAB hx]

lemma tsupport_iteratedDeriv_subset {φ : ℝ → ℝ} :
    ∀ m : ℕ, tsupport (iteratedDeriv m φ) ⊆ tsupport φ
  | 0 => by simp
  | m + 1 => by
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans (tsupport_iteratedDeriv_subset m)

/-- The interval pairing equals the whole-line pairing with the clamped extension. -/
theorem intervalIntegral_eq_integral_clamp {A B : ℝ} (hAB : A ≤ B) (e0 : ℝ → ℂ) {φ : ℝ → ℝ}
    (hsupp : tsupport φ ⊆ Ioo A B) (m : ℕ) :
    ∫ x in A..B, e0 x * ((iteratedDeriv m φ x : ℝ) : ℂ)
      = ∫ x, ((iteratedDeriv m φ x : ℝ) : ℂ) * clamp hAB e0 x := by
  rw [intervalIntegral.integral_of_le hAB]
  have hz : ∀ x, x ∉ Ioc A B → ((iteratedDeriv m φ x : ℝ) : ℂ) * clamp hAB e0 x = 0 := by
    intro x hx
    have : x ∉ tsupport (iteratedDeriv m φ) := fun hx' =>
      hx (Ioo_subset_Ioc_self (hsupp (tsupport_iteratedDeriv_subset m hx')))
    simp [image_eq_zero_of_notMem_tsupport this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp only
  rw [clamp_eq hAB e0 (Ioc_subset_Icc_self hx), mul_comm]

end C4c14

#print axioms C4c14.continuous_clamp
#print axioms C4c14.clamp_eq
#print axioms C4c14.intervalIntegral_eq_integral_clamp
