import Mathlib.Tactic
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
open OMA.S_mo_278808
open scoped Classical

lemma mo278808_mon_add {P : Type*} [AddCommGroup P] (a b : P) : mon a * mon b = mon (a + b) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

lemma mo278808_mon_nsmul {P : Type*} [AddCommGroup P] (a : P) (t : ℕ) :
    mon (t • a) = mon a ^ t := by
  simp [mon, AddMonoidAlgebra.single_pow]

lemma mo278808_mon_prod {P κ : Type*} [AddCommGroup P] (s : Finset κ) (a : κ → P) :
    ∏ i ∈ s, mon (a i) = mon (∑ i ∈ s, a i) := by
  simp [mon, AddMonoidAlgebra.prod_single]

lemma mo278808_coeff_sum {P κ : Type*} [AddCommGroup P] (s : Finset κ) (a : κ → P) (μ : P) :
    (∑ x ∈ s, mon (a x)).coeff μ = ((s.filter fun x => a x = μ).card : ℤ) := by
  simp [mon, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Finsupp.single_apply,
    Finset.sum_boole]

lemma mo278808_geom {P : Type*} [AddCommGroup P] (x : P) (m : ℕ) :
    (1 - mon x) * ∑ c : Fin (m + 1), mon ((c : ℕ) • x) = 1 - mon ((m + 1) • x) := by
  rw [Fin.sum_univ_eq_sum_range (fun c => mon (c • x)) (m + 1)]
  simp_rw [mo278808_mon_nsmul]
  exact mul_neg_geom_sum (mon x) (m + 1)

lemma mo278808_iff {P : Type*} [AddCommGroup P] (a S μ : P) : (a + -S = μ ↔ S = a - μ) := by
  constructor <;> intro h
  · subst h; abel
  · subst h; abel

theorem OMA.solution : type_of% @OMA.S_mo_278808.main := by
  intro P ι _ _ _ α ρ hα
  have hne : alternant α ρ 1 ≠ 0 := by
    unfold alternant
    refine mul_ne_zero (by simp [mon]) (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    rw [sub_ne_zero, one_smul]
    intro h
    simp only [mon, AddMonoidAlgebra.one_def] at h
    have := (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℤ))).1 h
    exact hα i (neg_eq_zero.1 this.symm)
  have key : ∀ m : ℕ, ∀ χ, alternant α ρ 1 * χ = alternant α ρ (m + 1) →
      ∀ ψ, (alternant α ρ 1 * ψ = alternant α ρ (m + 1) ↔ ψ = χ) := by
    intro m χ hχ ψ
    constructor
    · intro h; exact mul_left_cancel₀ hne (h.trans hχ.symm)
    · rintro rfl; exact hχ
  refine ⟨?_, fun m => ?_⟩
  · let χ : AddMonoidAlgebra ℤ P := mon ρ * ∏ i, (mon (-α i) + 1)
    have hχ : alternant α ρ 1 * χ = alternant α ρ 2 := by
      have h2 : ∀ i, (1 - mon (-α i)) * (mon (-α i) + 1) = 1 - mon (2 • -α i) := by
        intro i; rw [mo278808_mon_nsmul]; ring
      have e : alternant α ρ 1 * χ =
          (mon ρ * mon ρ) * ∏ i, ((1 - mon (-α i)) * (mon (-α i) + 1)) := by
        simp only [alternant, χ, one_smul, Finset.prod_mul_distrib]; ring
      rw [e]
      simp_rw [h2]
      rw [mo278808_mon_add, ← two_nsmul]
      rfl
    refine ⟨χ, key 1 χ hχ, fun μ => ?_⟩
    have hχ' : χ = ∑ t ∈ Finset.univ.powerset, mon (ρ + ∑ i ∈ t, -α i) := by
      simp only [χ]
      rw [Finset.prod_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_const_one, mul_one, mo278808_mon_prod, mo278808_mon_add]
    rw [hχ', mo278808_coeff_sum, subsetCount]
    simp only [Finset.sum_neg_distrib, mo278808_iff]
  · let χ : AddMonoidAlgebra ℤ P := mon (m • ρ) * ∏ i, ∑ c : Fin (m + 1), mon ((c : ℕ) • -α i)
    have hχ : alternant α ρ 1 * χ = alternant α ρ (m + 1) := by
      have e : alternant α ρ 1 * χ = (mon ρ * mon (m • ρ)) * ∏ i, ((1 - mon (-α i)) *
            ∑ c : Fin (m + 1), mon ((c : ℕ) • -α i)) := by
        simp only [alternant, χ, one_smul, Finset.prod_mul_distrib]; ring
      rw [e]
      simp_rw [mo278808_geom]
      rw [mo278808_mon_add]
      have e2 : ρ + m • ρ = (m + 1) • ρ := by rw [add_smul, one_smul, add_comm]
      rw [e2]
      rfl
    refine ⟨χ, key m χ hχ, fun μ => ?_⟩
    have hχ' : χ = ∑ c : ι → Fin (m + 1), mon (m • ρ + ∑ i, -((c i : ℕ) • α i)) := by
      simp only [χ]
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mo278808_mon_prod, mo278808_mon_add]
      simp_rw [smul_neg]
    rw [hχ', mo278808_coeff_sum, choiceCount]
    simp only [Finset.sum_neg_distrib, mo278808_iff]

#print axioms OMA.solution
