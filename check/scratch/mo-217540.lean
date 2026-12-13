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

theorem mo217540_step (A : CommAlgCat.{0} R) (p q : PrimeSpectrum R) (hpq : p ≤ q)
    [IsLocalization q.asIdeal.primeCompl A] :
    IsLocalization p.asIdeal.primeCompl (localizeStep A p) := by
  let P : Ideal A := p.asIdeal.map (algebraMap R A)
  have hd : Disjoint (q.asIdeal.primeCompl : Set R) p.asIdeal := by
    rw [Set.disjoint_left]
    intro x hx hxp
    exact hx (hpq hxp)
  haveI hP : P.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl A _ p.isPrime hd
  have hcomap : P.comap (algebraMap R A) = p.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl A p.isPrime hd
  have hT : stepDenominators A p = P.primeCompl := by
    show Submonoid.closure (P.primeCompl : Set A) = P.primeCompl
    exact Submonoid.closure_eq _
  letI : Algebra R (Localization (stepDenominators A p)) :=
    ((algebraMap A (Localization (stepDenominators A p))).comp (algebraMap R A)).toAlgebra
  haveI : IsScalarTower R A (Localization (stepDenominators A p)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI hloc : IsLocalization.AtPrime (Localization (stepDenominators A p)) P := by
    show IsLocalization P.primeCompl (Localization (stepDenominators A p))
    rw [← hT]
    infer_instance
  have key := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    q.asIdeal.primeCompl (Localization (stepDenominators A p)) P
  rw [hcomap] at key
  exact key

theorem mo217540_isLoc : ∀ (p : PrimeSpectrum R) (qs : List (PrimeSpectrum R)),
    (p :: qs).Pairwise (· ≤ ·) →
    IsLocalization p.asIdeal.primeCompl (iteratedLocalization p qs)
  | p, [], _ => by
      show IsLocalization p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
      infer_instance
  | p, q :: qs, h => by
      have h' := List.pairwise_cons.mp h
      haveI := mo217540_isLoc q qs h'.2
      show IsLocalization p.asIdeal.primeCompl (localizeStep (iteratedLocalization q qs) p)
      exact mo217540_step _ p q (h'.1 q (by simp))

theorem main_proof :
    ∀ (R : Type) [CommRing R] (p : PrimeSpectrum R) (qs : List (PrimeSpectrum R)),
      (p :: qs).Pairwise (· ≤ ·) →
      Nonempty (iteratedLocalization p qs ≃ₐ[R] Localization.AtPrime p.asIdeal) := by
  intro R _ p qs h
  haveI := mo217540_isLoc p qs h
  exact ⟨IsLocalization.algEquiv p.asIdeal.primeCompl _ _⟩

#print axioms main_proof

end OMA.S_mo_217540
