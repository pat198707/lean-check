import Mathlib
/-! # C4e19: one-step summation by parts in `u` on `ℝ × ℝ` for a kernel that need not be continuous

Standalone. `C4c2.fwdDiff` copied unchanged. C4c3 does summation by parts only on `ℝ` and for CONTINUOUS `e`;
the edge kernel `E(a, u)` is only locally integrable and depends on the parameter `a`. New section C4e19:
* `C4e19.integral_shift_u`: `∫ F(a, u + h) = ∫ F(a, u)` on `ℝ × ℝ` (translation invariance, no hypotheses).
* `C4e19.integral_mul_fwdDiff_u`: `∫ E · Δ_h Φ = ∫ (E(·, · - h) - E) · Φ`, given the three integrabilities. -/

open MeasureTheory

namespace C4c2
/-- Forward difference with step `h`. -/
def fwdDiff (h : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := φ (x + h) - φ x
end C4c2

namespace C4e19

theorem integral_shift_u (F : ℝ × ℝ → ℂ) (h : ℝ) :
    ∫ q : ℝ × ℝ, F (q.1, q.2 + h) = ∫ q : ℝ × ℝ, F q := by
  have e : (fun q : ℝ × ℝ => F (q.1, q.2 + h)) = fun q => F (q + ((0 : ℝ), h)) := by
    funext q
    congr 1
    ext <;> simp
  rw [e]
  exact integral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ))) F ((0 : ℝ), h)

theorem integral_mul_fwdDiff_u {E : ℝ × ℝ → ℂ} {Φ : ℝ → ℝ → ℝ} (h : ℝ)
    (i1 : Integrable fun q : ℝ × ℝ => E q * ((Φ q.1 (q.2 + h) : ℝ) : ℂ))
    (i2 : Integrable fun q : ℝ × ℝ => E q * ((Φ q.1 q.2 : ℝ) : ℂ))
    (i3 : Integrable fun q : ℝ × ℝ => E (q.1, q.2 + -h) * ((Φ q.1 q.2 : ℝ) : ℂ)) :
    ∫ q : ℝ × ℝ, E q * ((C4c2.fwdDiff h (Φ q.1) q.2 : ℝ) : ℂ)
      = ∫ q : ℝ × ℝ, (E (q.1, q.2 + -h) - E q) * ((Φ q.1 q.2 : ℝ) : ℂ) := by
  have shift : ∫ q : ℝ × ℝ, E q * ((Φ q.1 (q.2 + h) : ℝ) : ℂ)
      = ∫ q : ℝ × ℝ, E (q.1, q.2 + -h) * ((Φ q.1 q.2 : ℝ) : ℂ) := by
    rw [← integral_shift_u (fun q : ℝ × ℝ => E (q.1, q.2 + -h) * ((Φ q.1 q.2 : ℝ) : ℂ)) h]
    congr 1
    funext q
    simp only [add_neg_cancel_right, Prod.mk.eta]
  calc ∫ q : ℝ × ℝ, E q * ((C4c2.fwdDiff h (Φ q.1) q.2 : ℝ) : ℂ)
      = ∫ q : ℝ × ℝ, (E q * ((Φ q.1 (q.2 + h) : ℝ) : ℂ) - E q * ((Φ q.1 q.2 : ℝ) : ℂ)) := by
        congr 1
        funext q
        simp only [C4c2.fwdDiff]
        push_cast
        ring
    _ = ∫ q : ℝ × ℝ, E q * ((Φ q.1 (q.2 + h) : ℝ) : ℂ) - ∫ q : ℝ × ℝ, E q * ((Φ q.1 q.2 : ℝ) : ℂ) :=
        integral_sub i1 i2
    _ = ∫ q : ℝ × ℝ, E (q.1, q.2 + -h) * ((Φ q.1 q.2 : ℝ) : ℂ)
          - ∫ q : ℝ × ℝ, E q * ((Φ q.1 q.2 : ℝ) : ℂ) := by rw [shift]
    _ = ∫ q : ℝ × ℝ, (E (q.1, q.2 + -h) - E q) * ((Φ q.1 q.2 : ℝ) : ℂ) := by
        rw [← integral_sub i3 i2]
        congr 1
        funext q
        ring

end C4e19

#print axioms C4e19.integral_shift_u
#print axioms C4e19.integral_mul_fwdDiff_u
