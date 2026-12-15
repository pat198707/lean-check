import Mathlib

/-! # C4e4: averaging a vanishing pairing over shifts (camp 3, pure Mathlib)

Fubini step of the shift trick. A pairing `Ψ ↦ ∫ E · Ψ` on a product space `X × ℝ` vanishes on every shift
`(p, u) ↦ Φ (p, u + t)` of a test `Φ`, for `t` in `(0, h]`. Then it also vanishes on the shift average
`(p, u) ↦ ∫_{(0,h]} Φ (p, u + t) dt`, provided the three-variable integrand is integrable. Iterating gives the
`m`-fold shift integral `I_h^m Φ`, whose `m`-th derivative in `u` is the `m`-th forward difference of `Φ`. -/

open Set MeasureTheory

namespace C4e4

/-- **Shift averaging.** If `∫ E(q) Φ(q.1, q.2 + t) dq = 0` for every `t ∈ (0, h]` and the integrand is
integrable jointly in `(q, t)`, then `∫ E(q) · (∫_{(0,h]} Φ(q.1, q.2 + t) dt) dq = 0`. -/
theorem integral_mul_shiftAvg_eq_zero {X : Type*} [MeasurableSpace X] {ν : Measure (X × ℝ)} [SFinite ν]
    {E Φ : X × ℝ → ℂ} {h : ℝ}
    (hint : Integrable (fun z : (X × ℝ) × ℝ => E z.1 * Φ (z.1.1, z.1.2 + z.2))
      (ν.prod (volume.restrict (Ioc 0 h))))
    (hzero : ∀ t ∈ Ioc 0 h, ∫ q, E q * Φ (q.1, q.2 + t) ∂ν = 0) :
    ∫ q, E q * (∫ t in Ioc 0 h, Φ (q.1, q.2 + t)) ∂ν = 0 := by
  have h1 : ∫ q, E q * (∫ t in Ioc 0 h, Φ (q.1, q.2 + t)) ∂ν =
      ∫ q, (∫ t in Ioc 0 h, E q * Φ (q.1, q.2 + t)) ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    exact (integral_const_mul (E q) _).symm
  rw [h1]
  refine (integral_integral_swap (f := fun q t => E q * Φ (q.1, q.2 + t)) hint).trans ?_
  refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℂ)) (fun t ht => hzero t ht)).trans ?_
  simp

end C4e4

#print axioms C4e4.integral_mul_shiftAvg_eq_zero
