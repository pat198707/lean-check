import Mathlib

/-! # C4hA1: from a power bound in a gap `δ` to an inverse integer power of the height (camp 3, pure Mathlib)

The growth hypothesis bounds an integral by `K * δ ^ (-N)` with a real exponent `N`, for gaps `0 < δ ≤ 1`.
The strip lemma wants a bound `K0 * (y ^ M)⁻¹` with a natural exponent `M`, for heights `0 < y ≤ 2`.
If the gap is comparable to the height (`y / 2 ≤ δ ≤ 1`), one natural `M` and one constant work for all `y`. -/

namespace C4hA1

open Real

/-- **Gap power bound ⇒ inverse natural power of the height.** For every real `N` there are a natural `M` and a
constant `c > 0` with `δ ^ (-N) ≤ c * (y ^ M)⁻¹` whenever `0 < y ≤ 2` and `y / 2 ≤ δ ≤ 1`. -/
theorem rpow_neg_le_inv_pow (N : ℝ) : ∃ M : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ δ y : ℝ, 0 < y → y ≤ 2 → y / 2 ≤ δ → δ ≤ 1 → δ ^ (-N) ≤ c * (y ^ M)⁻¹ := by
  refine ⟨⌈max N 0⌉₊, 2 ^ ⌈max N 0⌉₊, by positivity, ?_⟩
  intro δ y hy hy2 hyδ hδ1
  set M : ℕ := ⌈max N 0⌉₊ with hM
  have hy2' : 0 < y / 2 := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le hy2' hyδ
  have hy21 : y / 2 ≤ 1 := by linarith
  have hPM : max N 0 ≤ (M : ℝ) := Nat.le_ceil _
  have h1 : δ ^ (-N) ≤ δ ^ (-(M : ℝ)) :=
    rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith [le_max_left N 0])
  have h2 : δ ^ (-(M : ℝ)) ≤ (y / 2) ^ (-(M : ℝ)) :=
    rpow_le_rpow_of_nonpos hy2' hyδ (by linarith [le_max_right N 0])
  have h3 : (y / 2) ^ (-(M : ℝ)) = 2 ^ M * (y ^ M)⁻¹ := by
    rw [rpow_neg hy2'.le, rpow_natCast, div_pow, inv_div, div_eq_mul_inv]
  calc δ ^ (-N) ≤ δ ^ (-(M : ℝ)) := h1
    _ ≤ (y / 2) ^ (-(M : ℝ)) := h2
    _ = 2 ^ M * (y ^ M)⁻¹ := h3

end C4hA1

#print axioms C4hA1.rpow_neg_le_inv_pow
