import OMAStatements.S_mo_278808
import Mathlib.Tactic

-- Problem: mo-278808: A positive counting formula for the weight spaces of V rho.
-- Upstream: formal-conjectures statements/mo-278808.lean:0 (declaration OMA.S_mo_278808.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: 1 - y^(m+1) = (1 - y)(1 + y + ... + y^m) factor by factor; the quotient is unique since
-- Z[P] has no zero divisors (UniqueSums) and A(rho) is nonzero. Expanding the product over
-- choice functions (prod_univ_sum, prod_one_add) and reading coefficients gives the counts.
open OMA.S_mo_278808

section
variable {P ι : Type*} [AddCommGroup P] [Fintype ι]

lemma mo278808_mon_mul (a b : P) : mon a * mon b = mon (a + b) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

lemma mo278808_mon_pow (a : P) (k : ℕ) : mon a ^ k = mon (k • a) := by
  simp [mon, AddMonoidAlgebra.single_pow]

lemma mo278808_factor_ne (b : P) (hb : b ≠ 0) : (1 : AddMonoidAlgebra ℤ P) - mon b ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : AddMonoidAlgebra ℤ P => x.coeff 0) (sub_eq_zero.1 h)
  simp [mon, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    hb] at h1

open Classical in
lemma mo278808_coeff_sum {κ : Type*} (s : Finset κ) (v : κ → P) (μ : P) :
    (∑ x ∈ s, mon (v x)).coeff μ = ∑ x ∈ s, (if v x = μ then (1 : ℤ) else 0) := by
  simp [mon, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma mo278808_alt1_ne [UniqueSums P] (α : ι → P) (ρ : P) (hα : ∀ i, α i ≠ 0) :
    alternant α ρ 1 ≠ 0 := by
  unfold alternant
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
  · simp [mon, AddMonoidAlgebra.single_ne_zero]
  · apply mo278808_factor_ne
    simpa using hα i

lemma mo278808_uniq [UniqueSums P] (α : ι → P) (ρ : P) (hα : ∀ i, α i ≠ 0)
    (t : ℕ) (χ : AddMonoidAlgebra ℤ P) (hχ : alternant α ρ 1 * χ = alternant α ρ t)
    (ψ : AddMonoidAlgebra ℤ P) : alternant α ρ 1 * ψ = alternant α ρ t ↔ ψ = χ := by
  constructor
  · intro h
    have h2 : alternant α ρ 1 * (ψ - χ) = 0 := by rw [mul_sub, h, hχ, sub_self]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (mo278808_alt1_ne α ρ hα)
    · exact sub_eq_zero.1 h3
  · rintro rfl
    exact hχ

end

theorem OMA.solution : type_of% @OMA.S_mo_278808.main := by
  intro P ι _ _ _ α ρ hα
  classical
  refine ⟨?_, fun m => ?_⟩
  · have hf : ∀ i, (1 - mon (1 • -α i)) * (1 + mon (-α i)) = 1 - mon (2 • -α i) := by
      intro i
      rw [one_nsmul, two_nsmul, ← mo278808_mon_mul]
      ring
    have hχ : alternant α ρ 1 * (mon ρ * ∏ i, (1 + mon (-α i))) = alternant α ρ 2 := by
      unfold alternant
      calc (mon (1 • ρ) * ∏ i, (1 - mon (1 • -α i))) * (mon ρ * ∏ i, (1 + mon (-α i)))
          = (mon (1 • ρ) * mon ρ) * ((∏ i, (1 - mon (1 • -α i))) * ∏ i, (1 + mon (-α i))) := by
            ring
        _ = (mon (1 • ρ) * mon ρ) * ∏ i, ((1 - mon (1 • -α i)) * (1 + mon (-α i))) := by
            rw [Finset.prod_mul_distrib]
        _ = mon (2 • ρ) * ∏ i, (1 - mon (2 • -α i)) := by
            rw [mo278808_mon_mul, one_nsmul, ← two_nsmul]
            simp only [hf]
    refine ⟨_, mo278808_uniq α ρ hα 2 _ hχ, fun μ => ?_⟩
    have hexp : mon ρ * ∏ i, (1 + mon (-α i))
        = ∑ t ∈ (Finset.univ : Finset ι).powerset, mon (ρ + ∑ i ∈ t, -α i) := by
      rw [Finset.prod_one_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [mon, AddMonoidAlgebra.single_mul_single]
    rw [hexp, mo278808_coeff_sum, subsetCount, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun S _ => ?_
    have hiff : (ρ + ∑ i ∈ S, -α i = μ) ↔ (∑ i ∈ S, α i = ρ - μ) := by
      rw [Finset.sum_neg_distrib]
      constructor
      · intro h
        rw [← h]
        abel
      · intro h
        rw [h]
        abel
    rcases em (ρ + ∑ i ∈ S, -α i = μ) with h1 | h1
    · rw [if_pos h1, if_pos (hiff.1 h1)]
    · rw [if_neg h1, if_neg (mt hiff.2 h1)]
  · let S : ι → AddMonoidAlgebra ℤ P := fun i => ∑ k : Fin (m + 1), mon ((k : ℕ) • -α i)
    have hS : ∀ i, S i = ∑ k ∈ Finset.range (m + 1), mon (-α i) ^ k := by
      intro i
      simp only [S, mo278808_mon_pow]
      exact Fin.sum_univ_eq_sum_range (fun k => mon (k • -α i)) (m + 1)
    have hf : ∀ i, (1 - mon (1 • -α i)) * S i = 1 - mon ((m + 1) • -α i) := by
      intro i
      rw [hS, one_nsmul, mul_comm, geom_sum_mul_neg, mo278808_mon_pow]
    have hχ : alternant α ρ 1 * (mon (m • ρ) * ∏ i, S i) = alternant α ρ (m + 1) := by
      unfold alternant
      calc (mon (1 • ρ) * ∏ i, (1 - mon (1 • -α i))) * (mon (m • ρ) * ∏ i, S i)
          = (mon (1 • ρ) * mon (m • ρ)) * ((∏ i, (1 - mon (1 • -α i))) * ∏ i, S i) := by
            ring
        _ = (mon (1 • ρ) * mon (m • ρ)) * ∏ i, ((1 - mon (1 • -α i)) * S i) := by
            rw [Finset.prod_mul_distrib]
        _ = mon ((m + 1) • ρ) * ∏ i, (1 - mon ((m + 1) • -α i)) := by
            rw [mo278808_mon_mul, add_nsmul, one_nsmul, add_comm ρ]
            simp only [hf]
    refine ⟨_, mo278808_uniq α ρ hα (m + 1) _ hχ, fun μ => ?_⟩
    have hexp : mon (m • ρ) * ∏ i, S i
        = ∑ c : ι → Fin (m + 1), mon (m • ρ + ∑ i, ((c i : ℕ) • -α i)) := by
      simp only [S, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [mon, AddMonoidAlgebra.single_mul_single]
    rw [hexp, mo278808_coeff_sum, choiceCount, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    have hiff : (m • ρ + ∑ i, ((c i : ℕ) • -α i) = μ) ↔ (∑ i, (c i).val • α i = m • ρ - μ) := by
      simp only [smul_neg, Finset.sum_neg_distrib]
      constructor
      · intro h
        rw [← h]
        abel
      · intro h
        rw [h]
        abel
    rcases em (m • ρ + ∑ i, ((c i : ℕ) • -α i) = μ) with h1 | h1
    · rw [if_pos h1, if_pos (hiff.1 h1)]
    · rw [if_neg h1, if_neg (mt hiff.2 h1)]

