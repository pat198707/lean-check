import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Equational Noetherianity of affine algebraic universal algebras

Source: arsmath, MathOverflow 310327, "Is there a theory of algebraic
universal algebra?"
https://mathoverflow.net/questions/310327/is-there-a-theory-of-algebraic-universal-algebra

The question asks for results that genuinely use algebraic geometry.
Here is a uniform theorem for affine varieties with regular operations,
including affine algebraic groups and monoids and arbitrary systems of
algebraic operations. Embed the variety in affine d-space. Each coordinate
of each operation on its powers is represented by a polynomial. Terms can
then be evaluated in ambient coordinates, and hence also on the variety.
For example, inversion on GL is polynomial after adjoining the coordinate
for the inverse determinant. Nullary operations allow named parameters.

For arbitrary finitary signatures and any family of term equations in
finitely many variables, a finite subfamily generates the same ideal of
coordinate differences. It therefore defines the same solutions uniformly
over every commutative base algebra, even with nilpotents. The result
holds already on the ambient space, hence on every affine subvariety
preserved by the operations, with no dependence on its defining equations.
We allow every Noetherian coefficient ring, in particular every field.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_310327

open MvPolynomial

inductive Term {Op : Type} (ar : Op → ℕ) (V : Type) where
  | var (v : V)
  | app (o : Op) (args : Fin (ar o) → Term ar V)

variable {Op V D I K : Type} {ar : Op → ℕ} [CommRing K]

abbrev Operations (K D : Type) [CommRing K] (ar : Op → ℕ) :=
  (o : Op) → D → MvPolynomial (Fin (ar o) × D) K

noncomputable def coord (p : Operations K D ar) : Term ar V → D → MvPolynomial (V × D) K
  | .var v, j => X (v, j)
  | .app o args, j => bind₁ (fun u => coord p (args u.1) u.2) (p o j)

noncomputable def interpret {B : Type} [CommRing B] [Algebra K B]
    (p : Operations K D ar) (x : V → D → B) : Term ar V → D → B
  | .var v, j => x v j
  | .app o args, j => aeval (fun u => interpret p x (args u.1) u.2) (p o j)

noncomputable def equationIdeal (p : Operations K D ar) (s t : I → Term ar V) (J : Set I) :
    Ideal (MvPolynomial (V × D) K) :=
  Ideal.span {q | ∃ i ∈ J, ∃ j, coord p (s i) j - coord p (t i) j = q}

theorem main :
    ∀ (K : Type) [CommRing K] [IsNoetherianRing K]
      {Op V D I : Type} [Finite V] [Finite D] (ar : Op → ℕ)
      (p : Operations K D ar) (s t : I → Term ar V),
    ∃ F : Finset I,
      equationIdeal p s t F = equationIdeal p s t Set.univ ∧
      ∀ (B : Type) [CommRing B] [Algebra K B] (x : V → D → B),
        (∀ i ∈ F, interpret p x (s i) = interpret p x (t i)) ↔
        ∀ i, interpret p x (s i) = interpret p x (t i) := by
  sorry

end OMA.S_mo_310327
open OMA.S_mo_310327
open MvPolynomial

lemma mo310327_eval {Op V D K B : Type} {ar : Op → ℕ} [CommRing K] [CommRing B] [Algebra K B]
    (p : Operations K D ar) (x : V → D → B) (t : Term ar V) (j : D) :
    interpret p x t j = aeval (fun u : V × D => x u.1 u.2) (coord p t j) := by
  induction t generalizing j with
  | var v => simp [interpret, coord]
  | app o args ih => simp only [interpret, coord, aeval_bind₁, ih]

lemma mo310327_mono {Op V D I K : Type} {ar : Op → ℕ} [CommRing K] (p : Operations K D ar)
    (s t : I → Term ar V) {J J' : Set I} (h : J ⊆ J') :
    equationIdeal p s t J ≤ equationIdeal p s t J' := by
  apply Ideal.span_mono
  rintro q ⟨i, hi, j, rfl⟩
  exact ⟨i, h hi, j, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_310327.main := by
  intro K _ _ Op V D I _ _ ar p s t
  classical
  have hN : IsNoetherian (MvPolynomial (V × D) K) (MvPolynomial (V × D) K) := inferInstance
  obtain ⟨M, ⟨F, rfl⟩, hmax⟩ :=
    (set_has_maximal_iff_noetherian (R := MvPolynomial (V × D) K)
      (M := MvPolynomial (V × D) K)).2 hN
      (Set.range fun F : Finset I => equationIdeal p s t (F : Set I)) ⟨_, ⟨∅, rfl⟩⟩
  have hF : equationIdeal p s t (F : Set I) = equationIdeal p s t Set.univ := by
    apply le_antisymm (mo310327_mono p s t (Set.subset_univ _))
    apply Ideal.span_le.2
    rintro q ⟨i, -, j, rfl⟩
    have hle : equationIdeal p s t (F : Set I) ≤
        equationIdeal p s t ((insert i F : Finset I) : Set I) :=
      mo310327_mono p s t (by simp)
    have heq : equationIdeal p s t (F : Set I) =
        equationIdeal p s t ((insert i F : Finset I) : Set I) := by
      by_contra hne
      exact hmax _ ⟨insert i F, rfl⟩ (lt_of_le_of_ne hle hne)
    rw [heq]
    exact Ideal.subset_span ⟨i, by simp, j, rfl⟩
  refine ⟨F, hF, fun B _ _ x => ⟨fun h i => ?_, fun h i _ => h i⟩⟩
  funext j
  rw [mo310327_eval, mo310327_eval, ← sub_eq_zero, ← map_sub]
  have hmem : coord p (s i) j - coord p (t i) j ∈ equationIdeal p s t (F : Set I) := by
    rw [hF]; exact Ideal.subset_span ⟨i, Set.mem_univ _, j, rfl⟩
  have hker : equationIdeal p s t (F : Set I) ≤
      RingHom.ker (aeval (fun u : V × D => x u.1 u.2) : MvPolynomial (V × D) K →ₐ[K] B) := by
    apply Ideal.span_le.2
    rintro q ⟨i', hi', j', rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub]
    rw [← mo310327_eval, ← mo310327_eval, congrFun (h i' hi') j', sub_self]
  exact hker hmem

#print axioms OMA.solution
