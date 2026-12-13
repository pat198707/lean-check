import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A generator in the regular representation for a Schur plethysm

Source: MathOverflow 209536, https://mathoverflow.net/questions/209536

We use the multilinear realization of s_λ ∘ s_μ. See Fulton and Harris,
Representation Theory, §§4.1, 6.1 (Young symmetrizers and the Schur
construction) and Macdonald, Symmetric Functions and Hall Polynomials,
I §§7–8 (Frobenius characteristic and plethysm). The standard correspondence
with symmetric functions is used to specify the representation, rather
than reproved here.

Number the boxes of λ and μ by Fin m and Fin n. Record each box's row and
column. Think of m blocks of n slots, with mn possible basis labels. A tensor
has one complex amplitude per word assigning labels to slots. Applying the
inner Young operator separately in every block gives S_μ(V) tensor-powered m
times. Then apply the outer Young operator to the blocks. The simultaneous
expansion of these two steps is actOnSlots, using the right place action
(word · p) = word ∘ p. Normalizing factors do not affect the image.

In the multilinear part every label occurs once. The theorem identifies it
with the span of left translates of ONE explicit vector in the regular
representation of the permutations of the mn slots. To construct that vector
start with the identity labeling and accumulate signed copies of each block
permutation in the two-stage symmetrization. The map reads off just the
bijective words. It is linear, respects label permutations and has a unique
preimage for each vector in the span. The result works even for arbitrary
row/column assignments, in particular for every pair of Young diagrams.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_209536

open Equiv
open scoped Classical

abbrev Layout (m : ℕ) := (Fin m → ℕ) × (Fin m → ℕ)
abbrev Pair (m : ℕ) := Perm (Fin m) × Perm (Fin m)
abbrev Slots (m n : ℕ) := Fin m × Fin n
abbrev Choices (m n : ℕ) := Pair m × (Fin m → Pair n)
abbrev Tensor (D : Type) := (D → D) → ℂ
abbrev Regular (D : Type) := Perm D → ℂ

variable {m n : ℕ} {D : Type}

noncomputable def signTerm (L : Layout m) (p : Pair m) : ℂ :=
  if (∀ i, L.1 (p.1 i) = L.1 i) ∧ (∀ i, L.2 (p.2 i) = L.2 i) then
    ((Perm.sign p.2).val : ℂ)
  else 0

noncomputable def amplitude (L : Layout m) (M : Layout n) (a : Choices m n) : ℂ :=
  signTerm L a.1 * ∏ i, signTerm M (a.2 i)

def place (a : Choices m n) : Perm (Slots m n) :=
  Equiv.prodCongrRight (fun i => (a.2 i).1 * (a.2 i).2) *
    Equiv.prodCongr (a.1.1 * a.1.2) (Equiv.refl (Fin n))

noncomputable def actOnSlots (L : Layout m) (M : Layout n)
    (z : Tensor (Slots m n)) : Tensor (Slots m n) :=
  fun v => ∑ a : Choices m n, amplitude L M a * z (v ∘ (place a).symm)

def Multilinear (z : Tensor D) : Prop := ∀ v, ¬ Function.Bijective v → z v = 0

def Plethysm (L : Layout m) (M : Layout n) (w : Tensor (Slots m n)) : Prop :=
  Multilinear w ∧ ∃ z, actOnSlots L M z = w

noncomputable def generator (L : Layout m) (M : Layout n) : Regular (Slots m n) :=
  fun h => ∑ a : Choices m n, if place a = h then amplitude L M a else 0

def read (w : Tensor D) : Regular D := fun h => w h

def relabel (g : Perm D) (w : Tensor D) : Tensor D := fun v => w (g.symm ∘ v)

def left (g : Perm D) (b : Regular D) : Regular D := fun h => b (g⁻¹ * h)

def Cyclic [Fintype D] [DecidableEq D] (b y : Regular D) : Prop :=
  ∃ c : Regular D, ∀ h, y h = ∑ g : Perm D, c g * left g b h

theorem main :
    ∀ (m n : ℕ) (L : Layout m) (M : Layout n),
    (∀ (w z : Tensor (Slots m n)) (c : ℂ), read (w + c • z) = read w + c • read z) ∧
    (∀ (g : Perm (Slots m n)) (w : Tensor (Slots m n)),
      read (relabel g w) = left g (read w) ∧
      (Plethysm L M w → Plethysm L M (relabel g w))) ∧
    (∀ y, Cyclic (generator L M) y ↔ ∃! w, Plethysm L M w ∧ read w = y) := by
  sorry

end OMA.S_mo_209536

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

#print axioms OMA.solution
