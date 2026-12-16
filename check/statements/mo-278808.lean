import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic

/-!
# A positive counting formula for the weight spaces of Vρ

MathOverflow 278808, “Non standard” formulas for eigenspaces in Vρ
https://mathoverflow.net/questions/278808

We use the Weyl-character presentation of the weight multiplicities.
For the convention and the equivalence with Lie-theoretic weight-space
dimensions see P. Etingof, Lie Groups and Lie Algebras I & II, MIT 18.755
(Spring 2024), §26, especially Theorem 26.4 and Corollary 26.5.
https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf

Use the weight lattice P, index the positive roots by ι, write α i for
each positive root and take ρ to be their half sum. The Weyl denominator
identity gives A(ρ) = e^ρ ∏ (1 - e^(-α)). Scaling all exponents by t
gives A(tρ) = alternant t. Thus in the integral group ring the character
of V(mρ) is the quotient A((m+1)ρ)/A(ρ). Its coefficient at μ is the
dimension of the μ-weight space. We use these standard character coordinates,
without re-proving the Lie-theoretic character and denominator theorems.

The first conclusion computes this quotient for m = 1 by counting subsets
of positive roots. The second gives the bounded-multiplicity version for
all m. Both prove existence and uniqueness of the quotient as well as all
its coefficients. No character or divisibility hypothesis is required.
The algebra works for arbitrary ρ, with no dominance condition on μ.
UniqueSums holds for every weight lattice (use integral coordinates).
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_278808

open scoped Classical

variable {P ι : Type*} [AddCommGroup P] [Fintype ι]

noncomputable def mon (p : P) : AddMonoidAlgebra ℤ P := AddMonoidAlgebra.single p 1

noncomputable def alternant (α : ι → P) (ρ : P) (t : ℕ) : AddMonoidAlgebra ℤ P :=
  mon (t • ρ) * ∏ i, (1 - mon (t • (-α i)))

noncomputable def subsetCount (α : ι → P) (δ : P) : ℕ :=
  (Finset.univ.powerset.filter fun S : Finset ι => ∑ i ∈ S, α i = δ).card

noncomputable def choiceCount (α : ι → P) (m : ℕ) (δ : P) : ℕ :=
  (Finset.univ.filter fun c : ι → Fin (m + 1) => ∑ i, (c i).val • α i = δ).card

theorem main :
    ∀ (P ι : Type*) [AddCommGroup P] [UniqueSums P] [Fintype ι]
      (α : ι → P) (ρ : P), (∀ i, α i ≠ 0) →
    (∃ χ : AddMonoidAlgebra ℤ P,
      (∀ ψ, alternant α ρ 1 * ψ = alternant α ρ 2 ↔ ψ = χ) ∧
      ∀ μ, χ.coeff μ = (subsetCount α (ρ - μ) : ℤ)) ∧
    (∀ m : ℕ, ∃ χ : AddMonoidAlgebra ℤ P,
      (∀ ψ, alternant α ρ 1 * ψ = alternant α ρ (m + 1) ↔ ψ = χ) ∧
      ∀ μ, χ.coeff μ = (choiceCount α m (m • ρ - μ) : ℤ)) := by
  sorry

end OMA.S_mo_278808
