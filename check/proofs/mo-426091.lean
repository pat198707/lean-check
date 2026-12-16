import OMAStatements.S_mo_426091
import Mathlib.Tactic

-- Problem: mo-426091: Adjoining a positive transcendental and closing under lattice operations
-- Upstream: formal-conjectures statements/mo-426091.lean:0 (declaration OMA.S_mo_426091.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: false in classical Lean. Any FieldOrder has meets and joins: meet a b = if lt b a then b else a
-- (the iff uses trans and cotrans only), join dually. So for K = Q with its usual order, part 1 would
-- give an order s on Q(X) with no LatticeOps, contradicting the same construction for s.

open OMA.S_mo_426091

namespace OMA.Sol_S_mo_426091
universe u

/-- Classically every constructive strict field order has meets and joins. -/
noncomputable def latticeOpsOf {K : Type u} [CommRing K] (r : FieldOrder K) : LatticeOps r := by
  classical
  refine
    { meet := fun a b => if r.lt b a then b else a
      join := fun a b => if r.lt b a then a else b
      isMeet := ?_
      isJoin := ?_ }
  · intro a b z
    unfold FieldOrder.le
    by_cases hba : r.lt b a
    · simp only [hba, if_true]
      constructor
      · intro hbz
        refine ⟨fun haz => hbz (r.trans hba haz), hbz⟩
      · exact fun h => h.2
    · simp only [hba, if_false]
      constructor
      · intro haz
        refine ⟨haz, fun hbz => ?_⟩
        rcases r.cotrans hbz a with h | h
        · exact hba h
        · exact haz h
      · exact fun h => h.1
  · intro a b z
    unfold FieldOrder.le
    by_cases hba : r.lt b a
    · simp only [hba, if_true]
      constructor
      · intro hza
        refine ⟨hza, fun hzb => hza (r.trans hzb hba)⟩
      · exact fun h => h.1
    · simp only [hba, if_false]
      constructor
      · intro hzb
        refine ⟨fun hza => ?_, hzb⟩
        rcases r.cotrans hza b with h | h
        · exact hzb h
        · exact hba h
      · exact fun h => h.2

/-- The usual order of the rationals as a constructive field order. -/
noncomputable def ratOrder : FieldOrder ℚ where
  lt := (· < ·)
  irrefl := fun a => lt_irrefl a
  trans := fun h1 h2 => lt_trans h1 h2
  cotrans := fun {a b} h x => (lt_or_ge a x).imp id (fun hx => lt_of_le_of_lt hx h)
  tight := fun h1 h2 => le_antisymm (not_lt.mp h2) (not_lt.mp h1)
  zero_lt_one := zero_lt_one
  add_pos := fun h1 h2 => add_pos h1 h2
  mul_pos := fun h1 h2 => mul_pos h1 h2
  inverse := fun a h => ⟨a⁻¹, mul_inv_cancel₀ (by rcases h with h | h; exacts [h.ne, h.ne'])⟩

theorem main_aux : ¬ (type_of% @main) := by
  intro h
  obtain ⟨s, -, -, hs⟩ := h.1 ℚ ratOrder ⟨latticeOpsOf ratOrder⟩
  exact hs ⟨latticeOpsOf s⟩

end OMA.Sol_S_mo_426091

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426091.main) := OMA.Sol_S_mo_426091.main_aux
