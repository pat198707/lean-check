import OMAStatements.S_arxiv_2509_15018
import Mathlib.Tactic

-- Problem: arxiv-2509.15018: Shumakovitch operator as a nilpotent BV Laplacian (one tensor factor)
-- Upstream: formal-conjectures statements/arxiv-2509.15018.lean:0 (declaration OMA.S_arxiv_2509_15018.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: the last conjunct (graded commutativity) fails: h is odd (sigma h = -h), but h * h = -(h * h) is false (evaluate at X = 0, h = 1).

open OMA.S_arxiv_2509_15018

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_15018.main) := by
  rintro ⟨d, -, -, -, -, hc⟩
  have hh : homogeneous true h := by
    simp [homogeneous, signed, sigma, h]
  have e := hc true true h h hh hh
  have e2 := congrArg (fun p : A => (p.eval 0).eval 1) e
  simp [signed, h] at e2 <;> norm_num at e2
