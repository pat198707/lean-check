import Mathlib

/-!
# Riemann–Hilbert problem via quiver description

Source: https://mathoverflow.net/questions/466863

Fix one adjoint orbit of complex `n × n` residue matrices at each of `m`
distinct poles on the complex projective line. The additive Deligne–Simpson space consists of
tuples in those orbits with sum zero, modulo simultaneous conjugation. For
nonresonant residues, the matching multiplicative space consists of tuples in
the conjugacy classes of `exp(2π i A_j)` with ordered product one, modulo
simultaneous conjugation.

The question asks whether the two quiver descriptions are isomorphic in
general, via Riemann–Hilbert or by another construction. We test existence of
an isomorphism at the level of the displayed orbit sets. A variety
isomorphism would in particular give such a bijection. The pole locations
do not occur in these two descriptions. The order on `Fin m` records the
order of the monodromy factors.
-/

namespace OMA.S_mo_466863

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def conjugate {n : ℕ} (g : (Mat n)ˣ) (A : Mat n) : Mat n :=
  (g : Mat n) * A * (↑(g⁻¹) : Mat n)

def SameOrbit {n : ℕ} (A B : Mat n) : Prop :=
  ∃ g : (Mat n)ˣ, conjugate g A = B

def SameTupleOrbit {n m : ℕ} (A B : Fin m → Mat n) : Prop :=
  ∃ g : (Mat n)ˣ, ∀ j, conjugate g (A j) = B j

/-- Nonresonance excludes a nonzero integer difference between eigenvalues. -/
def Nonresonant {n : ℕ} (A : Mat n) : Prop :=
  ∀ a ∈ spectrum ℂ A, ∀ b ∈ spectrum ℂ A, ∀ k : ℤ, a - b = (k : ℂ) → k = 0

noncomputable def localExponential {n : ℕ} (A : Mat n) : Mat n :=
  NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I) • A)

def AdditiveTuples {n m : ℕ} (A : Fin m → Mat n) :=
  {B : Fin m → Mat n // (∀ j, SameOrbit (A j) (B j)) ∧ ∑ j, B j = 0}

def MultiplicativeTuples {n m : ℕ} (A : Fin m → Mat n) :=
  {M : Fin m → (Mat n)ˣ //
    (∀ j, SameOrbit (localExponential (A j)) (M j : Mat n)) ∧ (List.ofFn M).prod = 1}

def AdditiveSpace {n m : ℕ} (A : Fin m → Mat n) :=
  Quot (fun B C : AdditiveTuples A => SameTupleOrbit B.val C.val)

def MultiplicativeSpace {n m : ℕ} (A : Fin m → Mat n) :=
  Quot (fun M N : MultiplicativeTuples A =>
    SameTupleOrbit (fun j => (M.val j : Mat n)) (fun j => (N.val j : Mat n)))

theorem main :
    ∀ (n m : ℕ), 0 < n → 0 < m → ∀ A : Fin m → Mat n,
      (∀ j, Nonresonant (A j)) →
      Nonempty (AdditiveSpace A ≃ MultiplicativeSpace A) := by
  sorry

end OMA.S_mo_466863


-- Problem: mo-466863: Riemann-Hilbert problem via quiver description
-- Upstream: formal-conjectures statements/mo-466863.lean:0 (declaration OMA.S_mo_466863.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: false for n = m = 1 and the residue matrix 1: the additive space is empty (the only tuple has sum 1),
-- but exp(2 pi i) = 1, so the multiplicative space has a point.

open OMA.S_mo_466863

namespace OMA.Sol_S_mo_466863

theorem nonres_one : Nonresonant (1 : Mat 1) := by
  intro a ha b hb k h
  rw [spectrum.one_eq, Set.mem_singleton_iff] at ha hb
  rw [ha, hb, sub_self] at h
  exact_mod_cast h.symm

theorem localExponential_one : localExponential (1 : Mat 1) = 1 := by
  unfold localExponential
  have h : (2 * (Real.pi : ℂ) * Complex.I) • (1 : Mat 1) =
      Matrix.diagonal (fun _ => 2 * (Real.pi : ℂ) * Complex.I) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1
    funext i
    simp
  rw [h, Matrix.exp_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I]

theorem main_aux : ¬ (∀ (n m : ℕ), 0 < n → 0 < m → ∀ A : Fin m → Mat n,
      (∀ j, Nonresonant (A j)) →
      Nonempty (AdditiveSpace A ≃ MultiplicativeSpace A)) := by
  intro H
  obtain ⟨e⟩ := H 1 1 one_pos one_pos (fun _ => 1) (fun _ => nonres_one)
  let M : MultiplicativeTuples (fun _ : Fin 1 => (1 : Mat 1)) :=
    ⟨fun _ => 1, fun _ => ⟨1, by rw [localExponential_one]; simp [conjugate]⟩, by simp⟩
  have x : AdditiveSpace (fun _ : Fin 1 => (1 : Mat 1)) := e.symm (Quot.mk _ M)
  obtain ⟨y, _⟩ := Quot.exists_rep x
  obtain ⟨B, hB, hs⟩ := y
  obtain ⟨g, hg⟩ := hB 0
  have h1 : B 0 = 1 := by
    rw [← hg]
    change (g : Mat 1) * 1 * (↑(g⁻¹) : Mat 1) = 1
    rw [mul_one]
    exact Units.mul_inv g
  have hs' : B 0 = 0 := by simpa using hs
  rw [h1] at hs'
  exact one_ne_zero hs'

end OMA.Sol_S_mo_466863

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466863.main) := OMA.Sol_S_mo_466863.main_aux

#print axioms OMA.disproof
