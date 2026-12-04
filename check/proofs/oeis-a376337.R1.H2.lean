import OMAReductions.R_oeis_a376337_R1_H2_R1

-- Credit: @pat198707

open OMA.S_oeis_a376337

/-- twice a prime power (contains 4*phi(N)=N+1, Lehmer type) -/
theorem twice_pow_not_term : ∀ p r : ℕ, p.Prime → p % 4 = 3 → 0 < r → ¬ IsTerm (2 * p^r) := by
  sorry

/-- even power, exponent at least four -/
theorem even_pow_not_term : ∀ p r : ℕ, p.Prime → p % 4 = 3 → Even r → 4 ≤ r → ¬ IsTerm (p^r) := by
  sorry

theorem OMA.solution : OMA.R_oeis_a376337_R1.H2 :=
  OMA.R_oeis_a376337_R1_H2_R1.main twice_pow_not_term even_pow_not_term
