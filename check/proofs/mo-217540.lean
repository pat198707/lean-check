import OMAStatements.S_mo_217540
import Mathlib.Tactic

-- Problem: mo-217540: Repeated localization along a prime chain gives R localized at the smallest prime.
-- Upstream: formal-conjectures statements/mo-217540.lean:0 (declaration OMA.S_mo_217540.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: by induction on the chain, each stage is an IsLocalization of R at the complement of its
-- smallest prime. If A is R localized at q and p <= q, the extension of p to A is prime with
-- contraction p, the step denominators are exactly its complement (closure of a submonoid), and
-- localization at a prime of a localization is the localization at the contracted prime.
open OMA.S_mo_217540

section
variable {R : Type} [CommRing R]

theorem mo217540_step (A : CommAlgCat.{0} R) (p q : PrimeSpectrum R) (hpq : p ≤ q)
    [IsLocalization q.asIdeal.primeCompl A] :
    IsLocalization p.asIdeal.primeCompl (localizeStep A p) := by
  let P : Ideal A := p.asIdeal.map (algebraMap R A)
  have hd : Disjoint (q.asIdeal.primeCompl : Set R) p.asIdeal := by
    rw [Set.disjoint_left]
    intro x hx hxp
    exact hx (hpq hxp)
  have hP : P.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl A _ p.isPrime hd
  have hcomap : P.comap (algebraMap R A) = p.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl A p.isPrime hd
  have hT : stepDenominators A p = P.primeCompl := by
    show Submonoid.closure (P.primeCompl : Set A) = P.primeCompl
    exact Submonoid.closure_eq _
  let B := localizeStep A p
  letI iA : Algebra A B :=
    (inferInstance : Algebra A (Localization (stepDenominators A p)))
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hloc : IsLocalization.AtPrime B P := by
    show IsLocalization P.primeCompl B
    rw [← hT]
    exact Localization.isLocalization
  have key := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    q.asIdeal.primeCompl B P
  have key' : IsLocalization (P.comap (algebraMap R A)).primeCompl B := key
  convert key' using 2
  all_goals exact hcomap.symm

theorem mo217540_isLoc : ∀ (p : PrimeSpectrum R) (qs : List (PrimeSpectrum R)),
    (p :: qs).Pairwise (· ≤ ·) →
    IsLocalization p.asIdeal.primeCompl (iteratedLocalization p qs)
  | p, [], _ => by
      show IsLocalization p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
      infer_instance
  | p, q :: qs, h => by
      have h' := List.pairwise_cons.mp h
      have := mo217540_isLoc q qs h'.2
      show IsLocalization p.asIdeal.primeCompl (localizeStep (iteratedLocalization q qs) p)
      exact mo217540_step _ p q (h'.1 q (by simp))

end

theorem OMA.solution : type_of% @OMA.S_mo_217540.main := by
  intro R _ p qs h
  have := mo217540_isLoc p qs h
  exact ⟨IsLocalization.algEquiv p.asIdeal.primeCompl _ _⟩
