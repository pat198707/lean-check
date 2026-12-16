import OMAStatements.S_mo_128740
import Mathlib.Tactic

-- Problem: mo-128740: tensor presheaf of sheaves of modules (special case: every open affine)
-- Upstream: formal-conjectures statements/mo-128740.lean:0 (declaration OMA.S_mo_128740.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: when every open is affine, affineEquiv identifies tensor sections with Tsec on every open,
-- compatibly with restriction (checked on pure tensors, extended additively), so the sheaf
-- condition of Tsec transfers to the tensor presheaf.

open TopologicalSpace OMA.S_mo_128740

universe w

lemma tres_tmul {X : Type w} [TopologicalSpace X] (D : TensorSheafData X) {U V : Opens X}
    (h : V ≤ U) (f : D.Fsec U) (g : D.Gsec U) :
    tensorResFun D h (f ⊗ₜ[D.Osec U] g) = D.resF h f ⊗ₜ[D.Osec V] D.resG h g := by
  rfl

lemma tres_add {X : Type w} [TopologicalSpace X] (D : TensorSheafData X) {U V : Opens X}
    (h : V ≤ U) (x y : tensorSec D U) :
    tensorResFun D h (x + y) = tensorResFun D h x + tensorResFun D h y := by
  unfold tensorResFun; rw [map_add]

lemma tres_zero {X : Type w} [TopologicalSpace X] (D : TensorSheafData X) {U V : Opens X}
    (h : V ≤ U) : tensorResFun D h (0 : tensorSec D U) = 0 := by
  unfold tensorResFun; rw [map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_128740.main := by
  intro X _ D hA
  let e : ∀ U, tensorSec D U ≃ₗ[D.Osec U] D.Tsec U := fun U => D.affineEquiv U (hA U)
  have he : ∀ {U V : Opens X} (h : V ≤ U) (x : tensorSec D U),
      e V (tensorResFun D h x) = D.resT h (e U x) := by
    intro U V h x
    induction x using TensorProduct.induction_on with
    | zero => rw [tres_zero, map_zero, map_zero, D.resT_zero]
    | tmul f g => rw [tres_tmul]; exact D.affineEquiv_tmul h (hA U) (hA V) f g
    | add x y hx hy => rw [tres_add, map_add, hx, hy, map_add, D.resT_add]
  refine ⟨?_, fun U _ => ⟨e U⟩⟩
  intro U ι V hV s hs
  obtain ⟨t', ht', huniq⟩ := D.sheafT U ι V hV (fun i => e (V i) (s i)) (by
    intro i j
    simp only
    rw [← he, ← he]
    exact congrArg (e (V i ⊓ V j)) (hs i j))
  refine ⟨(e U).symm t', ?_, ?_⟩
  · intro i
    apply (e (V i)).injective
    simp only
    rw [he, LinearEquiv.apply_symm_apply]
    exact ht' i
  · intro t2 ht2
    apply (e U).injective
    rw [LinearEquiv.apply_symm_apply]
    apply huniq
    intro i
    simp only
    rw [← he]
    exact congrArg (e (V i)) (ht2 i)

