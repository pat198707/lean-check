import OMAStatements.S_mo_248273
import Mathlib.Tactic

-- Problem: mo-248273: ddbar-lemma inherited by compact submanifolds
-- Upstream: formal-conjectures statements/mo-248273.lean:0 (declaration OMA.S_mo_248273.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: with pull = 0 and zero operators on PUnit for Y, X can carry the nilpotent N(x,y)=(0,x) as both del and delbar; (0,1) is d-exact and closed but not del-delbar-exact.

open OMA.S_mo_248273

universe u

/-- The nilpotent map `(x, y) ↦ (0, x)` on `ULift (ℝ × ℝ)`. -/
def nilN : ULift.{u} (ℝ × ℝ) →ₗ[ℝ] ULift.{u} (ℝ × ℝ) where
  toFun x := ULift.up (0, x.down.1)
  map_add' a b := by apply ULift.ext; simp
  map_smul' c a := by apply ULift.ext; simp

lemma nilN_sq : nilN.{u} ∘ₗ nilN.{u} = 0 := by
  ext x
  · simp [nilN]
  · simp [nilN]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248273.main) := by
  intro h
  let D : DDbarData PUnit PUnit (ULift (ℝ × ℝ)) PUnit :=
    { dX := nilN + nilN, partX := nilN, partbX := nilN,
      dY := 0, partY := 0, partbY := 0, pull := 0,
      dX_eq := rfl, dY_eq := by simp,
      partX_sq := nilN_sq, partbX_sq := nilN_sq,
      partX_partbX := by rw [nilN_sq]; simp,
      partY_sq := by simp, partbY_sq := by simp,
      partY_partbY := by simp,
      pull_d := by simp, pull_part := by simp, pull_partb := by simp }
  have hY : SatisfiesDDbar D.dY D.partY D.partbY :=
    fun _ _ _ _ => ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨γ, hγ⟩ := h _ _ _ _ D hY (ULift.up (0, 1))
    (by apply ULift.ext; simp [D, nilN]) (by apply ULift.ext; simp [D, nilN])
    ⟨ULift.up (1 / 2, 0), by apply ULift.ext; simp [D, nilN]; norm_num⟩
  have h0 : nilN.{_} (nilN γ) = 0 := by
    rw [← LinearMap.comp_apply, nilN_sq]; rfl
  have h1 := congrArg (fun z => z.down.2) (hγ.symm.trans h0)
  simp at h1

