import Mathlib

/-!
# Repeated localization along a prime chain

Source: https://mathoverflow.net/questions/217540

The question makes the following assertion about the version of the Parshin-chain
construction that uses only localization. Let `R` be a commutative ring and
let `p₀ ⊆ ⋯ ⊆ pₙ` be a finite chain of prime ideals.
Starting at `pₙ`, localize successively at the extensions of the primes in
descending order. The result is isomorphic as an `R`-algebra to `R_{p₀}`.
Thus the intermediate primes do not affect the resulting `R`-algebra.

The multiplicative closure in the step definition makes the recursion total on
lists of primes. Along a chain the extended ideal is prime, so its complement
is already multiplicatively closed.
-/

namespace OMA.S_mo_217540

variable {R : Type} [CommRing R]

def stepDenominators (A : CommAlgCat.{0} R) (p : PrimeSpectrum R) : Submonoid A :=
  Submonoid.closure {x | x ∉ p.asIdeal.map (algebraMap R A)}

noncomputable def localizeStep (A : CommAlgCat.{0} R) (p : PrimeSpectrum R) :
    CommAlgCat.{0} R :=
  letI : Algebra R (Localization (stepDenominators A p)) :=
    ((algebraMap A (Localization (stepDenominators A p))).comp (algebraMap R A)).toAlgebra
  CommAlgCat.of R (Localization (stepDenominators A p))

/-- The first argument is the smallest prime. The list contains the larger primes
in ascending order. The recursion starts the localization at the end of the list. -/
noncomputable def iteratedLocalization (p : PrimeSpectrum R) :
    List (PrimeSpectrum R) → CommAlgCat.{0} R
  | [] => CommAlgCat.of R (Localization.AtPrime p.asIdeal)
  | q :: qs => localizeStep (iteratedLocalization q qs) p

theorem main :
    ∀ (R : Type) [CommRing R] (p : PrimeSpectrum R) (qs : List (PrimeSpectrum R)),
      (p :: qs).Pairwise (· ≤ ·) →
      Nonempty (iteratedLocalization p qs ≃ₐ[R] Localization.AtPrime p.asIdeal) := by
  sorry

end OMA.S_mo_217540
