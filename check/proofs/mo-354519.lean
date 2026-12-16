import OMAStatements.S_mo_354519
import Mathlib.Tactic

-- Problem: mo-354519: All-rank combinatorial branching for the three block subgroups
-- Upstream: formal-conjectures statements/mo-354519.lean:0 (declaration OMA.S_mo_354519.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: expand prod (1 - x^(-a)) = sum over subsets t of (-1)^|t| x^(-sum t) (Finset.prod_add), take the coefficient of v in the product with the character, and split the signed count by the parity of |t|.

open OMA.S_mo_354519
open scoped Classical

namespace OMA.P_mo_354519

lemma den_expand {T : Type*} [AddCommGroup T] (R : Finset T) :
    ∏ a ∈ R, (1 - AddMonoidAlgebra.single (-a) (1 : ℤ)) =
      ∑ t ∈ R.powerset, AddMonoidAlgebra.single (∑ a ∈ t, -a) ((-1 : ℤ) ^ t.card) := by
  have e : ∀ a : T, (1 - AddMonoidAlgebra.single (-a) (1 : ℤ) : AddMonoidAlgebra ℤ T)
      = AddMonoidAlgebra.single (-a) (-1) + 1 := by
    intro a; rw [AddMonoidAlgebra.single_neg]; abel
  rw [Finset.prod_congr rfl (fun a _ => e a), Finset.prod_add]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.prod_const_one, mul_one, AddMonoidAlgebra.prod_single, Finset.prod_const]

end OMA.P_mo_354519

open OMA.P_mo_354519 in
theorem OMA.solution : type_of% @OMA.S_mo_354519.main := by
  intro g n m ι _ w v
  have hiff : ∀ (x : Target) (t : Finset Target),
      (x = -∑ a ∈ t, -a + v) ↔ (x - ∑ a ∈ t, a = v) := by
    intro x t
    rw [Finset.sum_neg_distrib, neg_neg]
    constructor
    · intro h; rw [h]; abel
    · intro h; rw [← h]; abel
  unfold OMA.S_mo_354519.multiplicity choices
  try dsimp only
  rw [den_expand, Finset.sum_mul]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single_mul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    hiff]
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib,
    Finset.sum_product]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  clear hiff
  rcases Nat.mod_two_eq_zero_or_one t.card with h | h
  · rw [Even.neg_one_pow (Nat.even_iff.mpr h)]
    first
      | simp [h]
      | (split_ifs <;> simp_all)
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr h)]
    split_ifs <;> simp_all

