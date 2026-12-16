import OMAStatements.S_mo_209536
import Mathlib.Tactic

-- Problem: mo-209536: A generator in the regular representation for a Schur plethysm.
-- Upstream: formal-conjectures statements/mo-209536.lean:0 (declaration OMA.S_mo_209536.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: sum_g c(g) (g . generator)(h) = sum_a amplitude(a) c(h * place(a)^-1) by reindexing.
-- So y is cyclic iff y is read off actOnSlots z with z(perm) = c; multilinear tensors are
-- determined by their values on bijections, which gives uniqueness.
open OMA.S_mo_209536
open Equiv
open scoped Classical

lemma mo209536_key {m n : ℕ} (L : Layout m) (M : Layout n) (c : Regular (Slots m n))
    (h : Perm (Slots m n)) :
    ∑ g : Perm (Slots m n), c g * left g (generator L M) h =
      ∑ a : Choices m n, amplitude L M a * c (h * (place a)⁻¹) := by
  simp only [left, generator, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (h * (place a)⁻¹)]
  · rw [if_pos (by group)]
    ring
  · intro g _ hg
    rw [if_neg, mul_zero]
    intro hp
    apply hg
    rw [hp]
    group
  · simp

lemma mo209536_uniq {D : Type} (w1 w2 : Tensor D) (h1 : Multilinear w1) (h2 : Multilinear w2)
    (hr : read w1 = read w2) : w1 = w2 := by
  funext v
  by_cases hv : Function.Bijective v
  · exact congrFun hr (Equiv.ofBijective v hv)
  · rw [h1 v hv, h2 v hv]

theorem OMA.solution : type_of% @OMA.S_mo_209536.main := by
  intro m n L M
  refine ⟨?_, ?_, ?_⟩
  · intro w z c
    funext h
    rfl
  · intro g w
    refine ⟨?_, ?_⟩
    · funext h
      simp only [OMA.S_mo_209536.read, relabel, left]
      rfl
    · rintro ⟨hml, z, hz⟩
      refine ⟨?_, relabel g z, ?_⟩
      · intro v hv
        simp only [relabel]
        apply hml
        intro hb
        apply hv
        have hv' : v = g ∘ (g.symm ∘ v) := by funext x; simp
        rw [hv']
        exact g.bijective.comp hb
      · funext v
        rw [← hz]
        simp only [actOnSlots, relabel]
        rfl
  · intro y
    constructor
    · rintro ⟨c, hc⟩
      let z : Tensor (Slots m n) := fun v =>
        if hv : Function.Bijective v then c (Equiv.ofBijective v hv) else 0
      have hwm : Multilinear (actOnSlots L M z) := by
        intro v hv
        simp only [actOnSlots]
        apply Finset.sum_eq_zero
        intro a _
        have hnb : ¬ Function.Bijective (v ∘ (place a).symm) := by
          intro hb
          apply hv
          have hv' : v = (v ∘ (place a).symm) ∘ place a := by funext x; simp
          rw [hv']
          exact hb.comp (place a).bijective
        simp only [z, dif_neg hnb, mul_zero]
      have hread : read (actOnSlots L M z) = y := by
        funext h
        refine Eq.trans ?_ ((hc h).trans (mo209536_key L M c h)).symm
        simp only [OMA.S_mo_209536.read, actOnSlots]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hb : Function.Bijective (⇑h ∘ ⇑(place a).symm) :=
          h.bijective.comp (place a).symm.bijective
        simp only [z, dif_pos hb]
        rw [show Equiv.ofBijective _ hb = h * (place a)⁻¹ from Equiv.ext fun x => rfl]
      refine ⟨actOnSlots L M z, ⟨⟨hwm, z, rfl⟩, hread⟩, ?_⟩
      rintro w' ⟨⟨hm', _⟩, hr'⟩
      exact mo209536_uniq _ _ hm' hwm (hr'.trans hread.symm)
    · rintro ⟨w, ⟨⟨hml, z, hz⟩, hr⟩, _⟩
      refine ⟨fun g => z ⇑g, fun h => ?_⟩
      refine Eq.trans ?_ (mo209536_key L M (fun g => z ⇑g) h).symm
      rw [← hr]
      simp only [OMA.S_mo_209536.read]
      rw [← hz]
      rfl
