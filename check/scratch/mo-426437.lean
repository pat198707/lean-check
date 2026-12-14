import Mathlib

/-!
# Dependence on the Green current in Arakelov theory

Source: https://mathoverflow.net/questions/426437/green-currents-in-arakelov-theory

The author's follow-up asks why two choices of Green current for the same
divisor need not give the same Arakelov class. The answer considers equality
modulo arithmetic rational equivalence. The claim is that there can be one
divisor with two Green currents whose arithmetic divisor classes differ.

We use the arithmetic scheme `Spec ℤ` over the ring of integers of `ℚ`.
Its complex fiber is a point fixed by conjugation. Every finite divisor has
empty support on that fiber, and every real scalar gives a conjugation-invariant
smooth Green current of bidegree (0,0), with both `ddᶜ g` and `δ_D` zero.
Thus an arithmetic divisor here is a finite integer sum of positive primes
and a real scalar. A principal arithmetic divisor comes from a nonzero
rational number `f`. Its coefficients at the primes are the numerator
exponents minus the denominator exponents, and its Green current is
`-log |f|²`.
-/

namespace OMA.S_mo_426437

abbrev FiniteDivisor := {p : ℕ // Nat.Prime p} →₀ ℤ

abbrev ArithmeticDivisor := FiniteDivisor × ℝ

/-- The finite divisor of a nonzero rational function on `Spec ℤ`. -/
noncomputable def finitePrincipal (f : ℚˣ) : FiniteDivisor :=
  let q : ℚ := f
  Finsupp.comapDomain Subtype.val
    ((q.num.natAbs.factorization.mapRange (fun n : ℕ => (n : ℤ)) rfl) -
      (q.den.factorization.mapRange (fun n : ℕ => (n : ℤ)) rfl))
    Subtype.val_injective.injOn

/-- The principal arithmetic divisor, including its Green current. -/
noncomputable def principal (f : ℚˣ) : ArithmeticDivisor :=
  (finitePrincipal f, -Real.log (|(f.val : ℝ)| ^ 2))

/-- Arithmetic rational equivalence means that the difference is principal. -/
def arithmeticallyEquivalent (a b : ArithmeticDivisor) : Prop :=
  ∃ f : ℚˣ, a - b = principal f

theorem main :
    ∃ (D : FiniteDivisor) (g g' : ℝ),
      g ≠ g' ∧ ¬ arithmeticallyEquivalent (D, g) (D, g') := by
  sorry


theorem main_proof :
    ∃ (D : FiniteDivisor) (g g' : ℝ),
      g ≠ g' ∧ ¬ arithmeticallyEquivalent (D, g) (D, g') := by
  refine ⟨0, 1, 0, one_ne_zero, ?_⟩
  rintro ⟨f, hf⟩
  have h1 : (0 : FiniteDivisor) = finitePrincipal f := by
    have := congrArg Prod.fst hf
    simpa [principal] using this
  have h2 : (1 : ℝ) = -Real.log (|((f : ℚ) : ℝ)| ^ 2) := by
    have := congrArg Prod.snd hf
    simpa [principal] using this
  set q : ℚ := (f : ℚ) with hqdef
  have hq : q ≠ 0 := f.ne_zero
  have key : q.num.natAbs.factorization = q.den.factorization := by
    ext p
    by_cases hp : p.Prime
    · have := congrArg (fun F : FiniteDivisor => F ⟨p, hp⟩) h1
      simp only [finitePrincipal, Finsupp.comapDomain_apply, Finsupp.coe_sub, Pi.sub_apply,
        Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] at this
      try rw [← hqdef] at this
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hnum : q.num.natAbs ≠ 0 := by
    simpa [Int.natAbs_eq_zero] using (Rat.num_ne_zero.mpr hq)
  have heq : q.num.natAbs = q.den :=
    Nat.eq_of_factorization_eq hnum q.den_nz (fun p => by rw [key])
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  rw [heq] at hcop
  have hden : q.den = 1 := by rw [Nat.Coprime, Nat.gcd_self] at hcop; exact hcop
  have hnat : q.num.natAbs = 1 := heq.trans hden
  have habs : |q| = 1 := by
    rw [Rat.abs_def, hnat, hden]; first | rfl | simp | norm_num
  have habsR : |(q : ℝ)| = 1 := by
    rw [← Rat.cast_abs, habs, Rat.cast_one]
  rw [habsR] at h2
  norm_num at h2

#print axioms main_proof

end OMA.S_mo_426437
