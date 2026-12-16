import OMAStatements.S_mo_151404
import Mathlib.Tactic

-- Problem: mo-151404: The Tits group and the derived Ree family.
-- Upstream: formal-conjectures statements/mo-151404.lean:0 (declaration OMA.S_mo_151404.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: index two gives [G,G] <= T and simple nonabelian T gives T = [T,T] <= [G,G];
-- simple nonabelian groups are perfect; T has order reeOrder 0 / 2, which no Ree n has.
open OMA.S_mo_151404

lemma mo151404_comm_top (K : Type*) [Group K] [IsSimpleGroup K] (h : ¬ IsMulCommutative K) :
    commutator K = ⊤ := by
  have hn : (commutator K).Normal := by rw [commutator_def]; infer_instance
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator K) hn with h1 | h1
  · exact absurd ((commutator_eq_bot_iff K).mp h1) h
  · exact h1

lemma mo151404_order_ge (m : ℕ) : 8 ^ 12 ≤ reeOrder (m + 1) := by
  have hq : 8 ≤ 2 ^ (2 * (m + 1) + 1) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (2 * (m + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold reeOrder
  simp only
  generalize 2 ^ (2 * (m + 1) + 1) = q at hq ⊢
  have a1 : 8 ^ 12 ≤ q ^ 12 := Nat.pow_le_pow_left hq 12
  have a2 : 1 ≤ q ^ 6 + 1 := by omega
  have a3 : 1 ≤ q ^ 4 - 1 := by
    have : 8 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
    norm_num at this
    omega
  have a4 : 1 ≤ q ^ 3 + 1 := by omega
  have a5 : 1 ≤ q - 1 := by omega
  have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3) a4) a5
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_151404.main := by
  intro Ree _ T hcard hidx hTs hTnc hRee
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [commutator_def, Subgroup.commutator_le]
      intro g1 _ g2 _
      rw [commutatorElement_def]
      simp only [Subgroup.mul_mem_iff_of_index_two hidx, inv_mem_iff]
      tauto
    · have h1 : commutator T = ⊤ := mo151404_comm_top T hTnc
      have h2 := congrArg (Subgroup.map T.subtype) h1
      rw [commutator_def, Subgroup.map_commutator] at h2
      have h3 : Subgroup.map T.subtype ⊤ = T := by
        rw [← MonoidHom.range_eq_map]
        exact Subgroup.range_subtype T
      rw [h3] at h2
      rw [commutator_def]
      calc T = ⁅T, T⁆ := h2.symm
        _ ≤ ⁅⊤, ⊤⁆ := Subgroup.commutator_mono le_top le_top
  · intro n
    have := (hRee n).1
    exact mo151404_comm_top _ (hRee n).2
  · intro n
    refine ⟨fun e => ?_⟩
    have hc := Nat.card_congr e.toEquiv
    have hm := T.card_mul_index
    rw [hidx, hcard 0] at hm
    rw [hcard n] at hc
    rw [hc] at hm
    have h0 : reeOrder 0 = 35942400 := by
      rfl
    cases n with
    | zero => rw [h0] at hm; omega
    | succ m =>
      have := mo151404_order_ge m
      rw [h0] at hm
      norm_num at this
      omega

