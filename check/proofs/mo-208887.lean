import OMAStatements.S_mo_208887
import Mathlib.Tactic

-- Problem: mo-208887: Chang model and AD under a limit of Woodins
-- Upstream: formal-conjectures statements/mo-208887.lean:0 (declaration OMA.S_mo_208887.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: WinsI/WinsII only ask for SOME play consistent with the strategy to land in/out of A, so any point of A (or any point when A is empty) gives a winning strategy by copying it.

open OMA.S_mo_208887

theorem OMA.solution : type_of% @OMA.S_mo_208887.main := by
  intro _ A
  by_cases h : A.Nonempty
  · obtain ⟨x, hx⟩ := h
    left
    exact ⟨fun l => x l.length, x, hx, fun n => by simp [hist]⟩
  · right
    refine ⟨fun l => (fun _ => 0 : ℕ → ℕ) l.length, fun _ => 0, fun hx => h ⟨_, hx⟩, fun n => rfl⟩

