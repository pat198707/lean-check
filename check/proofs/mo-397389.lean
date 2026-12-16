import OMAStatements.S_mo_397389
import Mathlib.Tactic

-- Problem: mo-397389: Top polyrelative cohomology of the semilocal simplex in weight zero
-- Upstream: formal-conjectures statements/mo-397389.lean:0 (declaration OMA.S_mo_397389.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: the coordinate sum vanishes on every e_i - e_j, hence on the range of topDifferential,
-- while Pi.single 0 1 has sum 1; so the range is not top and the quotient is nontrivial.

open OMA.S_mo_397389

namespace OMA.Sol_S_mo_397389

theorem sum_topDifferential (m : ℕ) (a : OmittedPair m → ℤ) :
    ∑ i, (topDifferential m a) i = 0 := by
  simp only [topDifferential, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

theorem main_aux : ∀ m : ℕ, Nontrivial (WeightZeroTopCohomology m) := by
  intro m
  rw [WeightZeroTopCohomology, Submodule.Quotient.nontrivial_iff]
  intro htop
  have hmem : (Pi.single 0 1 : Fin (m + 1) → ℤ) ∈ LinearMap.range (topDifferential m) := by
    rw [htop]; trivial
  obtain ⟨a, ha⟩ := hmem
  have h := sum_topDifferential m a
  rw [ha] at h
  simp at h

end OMA.Sol_S_mo_397389

theorem OMA.solution : type_of% @OMA.S_mo_397389.main := OMA.Sol_S_mo_397389.main_aux
