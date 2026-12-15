import Mathlib

/-!
# Decomposability and reduction of a p-adic group-ring module

Source: https://mathoverflow.net/questions/110910

The question quotes the following claim. For a prime `p`, a finite group `G`, and a
`ℤ_[p][G]`-module `M`, the module `M` is (in)decomposable if and only if
`M / p^k M` is (in)decomposable over `(ℤ / p^k ℤ)[G]` for some `k ≥ 1`.
The two readings of (in)decomposable give the two equivalences below.

The reduction is written as a module over `ℤ_[p][G]` by restriction of scalars.
Its action factors through the surjective coefficient reduction to `(ℤ / p^k ℤ)[G]`, so
the submodules and their direct sum decompositions are the same over either ring.
The quoted claim places no finite generation or freeness assumption on `M`.
-/

namespace OMA.S_mo_110910

/-- A direct sum of two nonzero submodules. -/
def Decomposable (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∃ U V : Submodule R M, U ≠ ⊥ ∧ V ≠ ⊥ ∧ IsCompl U V

/-- A nonzero module with no direct sum decomposition into two nonzero submodules. -/
def Indecomposable (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ¬ Decomposable R M

/-- The image of multiplication by the integer `p^k`. -/
def pPowerSubmodule (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    (p k : ℕ) : Submodule R M :=
  LinearMap.range (p ^ k • (LinearMap.id : M →ₗ[R] M))

abbrev Reduction (R M : Type) [Ring R] [AddCommGroup M] [Module R M] (p k : ℕ) :=
  M ⧸ pPowerSubmodule R M p k

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G]
      (M : Type) [AddCommGroup M] [Module (MonoidAlgebra ℤ_[p] G) M],
      (Decomposable (MonoidAlgebra ℤ_[p] G) M ↔
        ∃ k : ℕ, 0 < k ∧ Decomposable (MonoidAlgebra ℤ_[p] G)
          (Reduction (MonoidAlgebra ℤ_[p] G) M p k)) ∧
      (Indecomposable (MonoidAlgebra ℤ_[p] G) M ↔
        ∃ k : ℕ, 0 < k ∧ Indecomposable (MonoidAlgebra ℤ_[p] G)
          (Reduction (MonoidAlgebra ℤ_[p] G) M p k)) := by
  sorry

end OMA.S_mo_110910
open OMA.S_mo_110910

namespace OMA.D_mo_110910

abbrev R := MonoidAlgebra ℤ_[2] Unit

noncomputable def φ : R →+* ℚ_[2] := (MonoidAlgebra.lift ℤ_[2] ℚ_[2] Unit 1).toRingHom

abbrev M := ℚ_[2] × ℚ_[2]

noncomputable instance instModM : Module R M := Module.compHom M φ

theorem smul_def (r : R) (x : M) : r • x = (φ r * x.1, φ r * x.2) := rfl

def U : Submodule R M where
  carrier := {x | x.2 = 0}
  add_mem' := by
    intro a b ha hb
    show a.2 + b.2 = 0
    rw [show a.2 = 0 from ha, show b.2 = 0 from hb, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro r x hx
    show φ r * x.2 = 0
    rw [show x.2 = 0 from hx, mul_zero]

def V : Submodule R M where
  carrier := {x | x.1 = 0}
  add_mem' := by
    intro a b ha hb
    show a.1 + b.1 = 0
    rw [show a.1 = 0 from ha, show b.1 = 0 from hb, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro r x hx
    show φ r * x.1 = 0
    rw [show x.1 = 0 from hx, mul_zero]

theorem decomp : Decomposable R M := by
  refine ⟨U, V, ?_, ?_, ?_⟩
  · intro hU
    have h : ((1 : ℚ_[2]), (0 : ℚ_[2])) ∈ U := by show ((1 : ℚ_[2]), (0 : ℚ_[2])).2 = 0; rfl
    rw [hU, Submodule.mem_bot] at h
    exact one_ne_zero (congrArg Prod.fst h)
  · intro hV
    have h : ((0 : ℚ_[2]), (1 : ℚ_[2])) ∈ V := by show ((0 : ℚ_[2]), (1 : ℚ_[2])).1 = 0; rfl
    rw [hV, Submodule.mem_bot] at h
    exact one_ne_zero (congrArg Prod.snd h)
  · constructor
    · rw [Submodule.disjoint_def]
      intro x hU hV
      exact Prod.ext hV hU
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨(x.1, 0), ?_, (0, x.2), ?_, ?_⟩
      · show ((x.1, (0 : ℚ_[2])) : M).2 = 0; rfl
      · show ((0 : ℚ_[2]), x.2).1 = 0; rfl
      · ext <;> simp

theorem top_eq (k : ℕ) : pPowerSubmodule R M 2 k = ⊤ := by
  rw [eq_top_iff]
  intro x _
  unfold pPowerSubmodule
  rw [LinearMap.mem_range]
  have h2 : ((2 : ℚ_[2]) ^ k) ≠ 0 := pow_ne_zero _ two_ne_zero
  refine ⟨(((2 : ℚ_[2]) ^ k)⁻¹ * x.1, ((2 : ℚ_[2]) ^ k)⁻¹ * x.2), ?_⟩
  show ((2 ^ k) • (LinearMap.id : M →ₗ[R] M)) _ = x
  rw [LinearMap.smul_apply, LinearMap.id_apply]
  ext
  · rw [Prod.smul_fst, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel_left₀ h2 x.1
  · rw [Prod.smul_snd, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel_left₀ h2 x.2

theorem not_decomp_red (k : ℕ) : ¬ Decomposable R (Reduction R M 2 k) := by
  rintro ⟨U', V', hU', _, _⟩
  have : Subsingleton (Reduction R M 2 k) :=
    Submodule.Quotient.subsingleton_iff.2 (top_eq k)
  apply hU'
  ext x
  simp [Subsingleton.elim x 0]

end OMA.D_mo_110910

open OMA.D_mo_110910 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110910.main) := by
  intro h
  obtain ⟨k, _, hk⟩ := ((h 2 Unit M).1).1 decomp
  exact not_decomp_red k hk

#print axioms OMA.disproof
