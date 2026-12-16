import OMAStatements.S_mo_426437
import Mathlib.Tactic

-- Problem: mo-426437: Dependence on the Green current in Arakelov theory
-- Upstream: formal-conjectures statements/mo-426437.lean:0 (declaration OMA.S_mo_426437.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: D = 0, g = 1, g' = 0. If (0,1) = principal f, the finite part forces num.natAbs and den
-- to have the same factorization, so num.natAbs = den, coprime with itself, so |f| = 1 and the
-- Green part -log |f|^2 = 0, not 1.

open OMA.S_mo_426437

namespace OMA.Sol_S_mo_426437

theorem main_aux :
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
    rw [Rat.abs_def, hnat, hden]; rfl
  have habsR : |(q : ℝ)| = 1 := by
    rw [← Rat.cast_abs, habs, Rat.cast_one]
  rw [habsR] at h2
  norm_num at h2

end OMA.Sol_S_mo_426437

theorem OMA.solution : type_of% @OMA.S_mo_426437.main := OMA.Sol_S_mo_426437.main_aux
