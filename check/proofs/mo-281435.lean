import OMAStatements.S_mo_281435
import Mathlib.Tactic

-- Problem: mo-281435: Jacobson radicals of tensor products of commutative Frobenius algebras
-- Upstream: formal-conjectures statements/mo-281435.lean:0 (declaration OMA.S_mo_281435.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: false over an imperfect field. k = F_2(t), A = B = k[x]/(x^2 - t) is a field (rad = 0, any functional
-- with value nonzero at 1 is Frobenius), but z = x (x) 1 + 1 (x) x satisfies z^2 = 2 t = 0 and z /= 0
-- (the coordinate functional coord_1 (x) coord_0 sends z to 1), so rad(A (x) A) /= 0 = right-hand side.

open OMA.S_mo_281435
open scoped TensorProduct

namespace OMA.D_mo_281435

open Polynomial

abbrev K := RatFunc (ZMod 2)

noncomputable abbrev p : K[X] := X ^ 2 - C (RatFunc.X : K)

theorem p_natDegree : p.natDegree = 2 := natDegree_X_pow_sub_C

theorem p_ne_zero : p ≠ 0 := by
  intro h
  have := p_natDegree
  rw [h, natDegree_zero] at this
  exact absurd this (by norm_num)

theorem p_irreducible : Irreducible p := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [p_natDegree]; decide
  · intro x hx
    simp only [p, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
    by_cases h0 : x = 0
    · exact RatFunc.X_ne_zero (by simpa [h0] using hx.symm)
    · have := RatFunc.intDegree_mul h0 h0
      rw [← pow_two, hx, RatFunc.intDegree_X] at this
      omega

instance : Fact (Irreducible p) := ⟨p_irreducible⟩

abbrev A := AdjoinRoot p

noncomputable abbrev pb : PowerBasis K A := AdjoinRoot.powerBasis p_ne_zero

instance : FiniteDimensional K A := pb.finite

theorem frob : OMA.S_mo_281435.HasFrobeniusForm K A := by
  obtain ⟨ε, hε⟩ : ∃ ε : Module.Dual K A, ε 1 ≠ 0 := by
    by_contra h
    push_neg at h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff K (1 : A)).mp h)
  refine ⟨ε, fun a ha => ?_⟩
  by_contra hne
  exact hε (by simpa [mul_inv_cancel₀ hne] using ha a⁻¹)

end OMA.D_mo_281435

open OMA.D_mo_281435 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281435.main) := by
  intro hmain
  have h := hmain K A A frob frob
  have hjA : (⊥ : Ideal A).jacobson = ⊥ := Ideal.jacobson_eq_self_of_isMaximal
  rw [hjA, Ideal.map_bot, Ideal.map_bot, sup_bot_eq] at h
  have hα : (AdjoinRoot.root p : A) ^ 2 = algebraMap K A RatFunc.X := by
    have := AdjoinRoot.eval₂_root p
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at this
    rw [AdjoinRoot.algebraMap_eq]
    exact sub_eq_zero.mp this
  have h2 : (2 : A ⊗[K] A) = 0 := by
    have hK : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    rw [← map_ofNat (algebraMap K (A ⊗[K] A)) 2, hK, map_zero]
  have e1 : (AdjoinRoot.root p ⊗ₜ[K] (1 : A)) ^ 2 = algebraMap K (A ⊗[K] A) RatFunc.X := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow, hα, Algebra.TensorProduct.algebraMap_apply]
  have e2 : ((1 : A) ⊗ₜ[K] AdjoinRoot.root p) ^ 2 = algebraMap K (A ⊗[K] A) RatFunc.X := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow, hα, Algebra.TensorProduct.algebraMap_apply']
  have hz2 : (AdjoinRoot.root p ⊗ₜ[K] (1 : A) + (1 : A) ⊗ₜ[K] AdjoinRoot.root p) ^ 2 = 0 := by
    linear_combination e1 + e2 + (algebraMap K (A ⊗[K] A) RatFunc.X +
      AdjoinRoot.root p ⊗ₜ[K] (1 : A) * (1 : A) ⊗ₜ[K] AdjoinRoot.root p) * h2
  have hzJ : AdjoinRoot.root p ⊗ₜ[K] (1 : A) + (1 : A) ⊗ₜ[K] AdjoinRoot.root p ∈
      (⊥ : Ideal (A ⊗[K] A)).jacobson :=
    Ideal.radical_le_jacobson ⟨2, by rw [hz2]; exact Ideal.zero_mem _⟩
  rw [h, Ideal.mem_bot] at hzJ
  have hd : pb.dim = 2 := by simp [pb]
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  have hb0 : pb.basis i0 = 1 := by simp [PowerBasis.coe_basis, i0]
  have hb1 : pb.basis i1 = AdjoinRoot.root p := by simp [PowerBasis.coe_basis, i1, pb]
  have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  let φ : A ⊗[K] A →ₗ[K] K :=
    TensorProduct.lid K K ∘ₗ TensorProduct.map (pb.basis.coord i1) (pb.basis.coord i0)
  have hφ : φ (AdjoinRoot.root p ⊗ₜ[K] (1 : A) + (1 : A) ⊗ₜ[K] AdjoinRoot.root p) = 1 := by
    simp only [φ, map_add, LinearMap.comp_apply, TensorProduct.map_tmul]
    rw [← hb1, ← hb0]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      eq_self_iff_true, if_true, hne, hne.symm, if_false, smul_eq_mul, mul_one, mul_zero, add_zero]
    try simp
  rw [hzJ, map_zero] at hφ
  exact zero_ne_one hφ

