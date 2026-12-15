import Mathlib

/-!
# Which polytopal fans are secondary?

Source: https://mathoverflow.net/questions/199579

The question asks which polytopal fans in the height space ℝⁿ are the secondary
fan of a (d−1)-dimensional polytope with n vertices in ℝᵈ. Here the input fan is
given in these height coordinates, and fans are families of closed cones.

The recognition criterion uses the intersection L of the input cones. It must
be a d-dimensional linear subspace containing the constant heights. Each
coordinate must be the unique maximum of some vector of L. For each height w,
test every vertex index subset S for feasibility: a vector of L must agree
with w on S and lie strictly below w at every other index. Partition the
heights by their answers to these finite lists of feasibility tests. The
closures of the classes must be precisely the input cones.

A realizing configuration is normalized to lie in a hyperplane f(x) = 1.
Translation allows this normalization without changing its lifted
subdivisions. Injectivity of the linear-functional evaluation map says that
the points linearly span ℝᵈ, so their affine hull is the entire normalized
hyperplane. Each listed point must be strictly exposed by a linear
functional, which for a finite configuration means that the points are
distinct and are exactly the vertices of their convex hull. A lower face
projects to the convex hull of the indices on which its supporting graph
agrees with the lift. With all points vertices, the projected cell uniquely
determines this index set.
-/

namespace OMA.S_mo_199579

open Set
open scoped BigOperators

abbrev Heights (n : ℕ) := Fin n → ℝ

noncomputable def pairing {n : ℕ} (a b : Heights n) : ℝ :=
  ∑ i, a i * b i

/-- The normal cone of the face of V's convex hull maximizing the functional w. -/
def normalCone {n : ℕ} (V : Finset (Heights n)) (w : Heights n) : Set (Heights n) :=
  {v | ∀ p ∈ V, (∀ q ∈ V, pairing w q ≤ pairing w p) →
    ∀ q ∈ V, pairing v q ≤ pairing v p}

def IsPolytopalFan {n : ℕ} (F : Set (Set (Heights n))) : Prop :=
  ∃ V : Finset (Heights n), V.Nonempty ∧ F = range (normalCone V)

/-- Evaluate a linear functional at the listed points of the configuration. -/
noncomputable def evaluate {n d : ℕ} (p : Fin n → Heights d) :
    Heights d →ₗ[ℝ] Heights n where
  toFun a i := pairing a (p i)
  map_add' a b := by
    ext i
    simp [pairing, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    ext i
    simp [pairing, Finset.mul_sum, mul_assoc]

def IsVertexConfiguration {n d : ℕ} (p : Fin n → Heights d) : Prop :=
  Function.Injective (evaluate p) ∧
    (∃ a : Heights d, ∀ i, pairing a (p i) = 1) ∧
    ∀ i, ∃ a : Heights d, ∀ j, j ≠ i → pairing a (p j) < pairing a (p i)

def liftedCells {n d : ℕ} (p : Fin n → Heights d) (w : Heights n) :
    Set (Set (Fin n)) :=
  {S | ∃ a : Heights d, (∀ i, pairing a (p i) ≤ w i) ∧
    ∀ i, pairing a (p i) = w i ↔ i ∈ S}

/-- Closed cones of heights inducing each regular subdivision. -/
def secondaryFan {n d : ℕ} (p : Fin n → Heights d) : Set (Set (Heights n)) :=
  range fun w => closure {v | liftedCells p v = liftedCells p w}

/-- Lower support test using only the subspace cut out by the input cones. -/
def supportProfile {n : ℕ} (L : Submodule ℝ (Heights n)) (w : Heights n) :
    Set (Set (Fin n)) :=
  {S | ∃ a ∈ L, (∀ i, a i ≤ w i) ∧ ∀ i, a i = w i ↔ i ∈ S}

theorem main :
    ∀ (n d : ℕ) (_ : 0 < n) (_ : 0 < d)
      (F : Set (Set (Heights n))) (_ : IsPolytopalFan F),
    (∃ p : Fin n → Heights d, IsVertexConfiguration p ∧ F = secondaryFan p) ↔
    ∃ L : Submodule ℝ (Heights n),
      (L : Set (Heights n)) = ⋂₀ F ∧
      Module.finrank ℝ L = d ∧
      (fun _ => 1) ∈ L ∧
      (∀ i, ∃ a ∈ L, ∀ j, j ≠ i → a j < a i) ∧
      F = range (fun w => closure {v | supportProfile L v = supportProfile L w}) := by
  sorry

end OMA.S_mo_199579

open OMA.S_mo_199579

namespace OMA.Sol_S_mo_199579

open Set

theorem sp_smul_sub {n : ℕ} (L : Submodule ℝ (Heights n)) {t : ℝ} (ht : 0 < t)
    {w : Heights n} {S : Set (Fin n)} (h : S ∈ supportProfile L w) :
    S ∈ supportProfile L (t • w) := by
  obtain ⟨a, ha, h1, h2⟩ := h
  refine ⟨t • a, L.smul_mem t ha, fun i => ?_, fun i => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h1 i) ht.le
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_right_inj' ht.ne']
    exact h2 i

theorem sp_smul {n : ℕ} (L : Submodule ℝ (Heights n)) {t : ℝ} (ht : 0 < t)
    (w : Heights n) : supportProfile L (t • w) = supportProfile L w := by
  ext S
  refine ⟨fun h => ?_, fun h => sp_smul_sub L ht h⟩
  have := sp_smul_sub L (inv_pos.2 ht) h
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

theorem sp_add {n : ℕ} (L : Submodule ℝ (Heights n)) {b : Heights n} (hb : b ∈ L)
    (w : Heights n) : supportProfile L (b + w) = supportProfile L w := by
  ext S
  constructor
  · rintro ⟨a, ha, h1, h2⟩
    refine ⟨a - b, L.sub_mem ha hb, fun i => ?_, fun i => ?_⟩
    · have := h1 i
      simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      linarith
    · rw [← h2 i]
      simp only [Pi.add_apply, Pi.sub_apply]
      constructor <;> intro h <;> linarith
  · rintro ⟨a, ha, h1, h2⟩
    refine ⟨a + b, L.add_mem ha hb, fun i => ?_, fun i => ?_⟩
    · have := h1 i
      simp only [Pi.add_apply] at this ⊢
      linarith
    · rw [← h2 i]
      simp only [Pi.add_apply]
      constructor <;> intro h <;> linarith

theorem sInter_classes {n : ℕ} (L : Submodule ℝ (Heights n)) :
    ⋂₀ range (fun w => closure {v | supportProfile L v = supportProfile L w}) =
      (L : Set (Heights n)) := by
  ext v
  simp only [Set.mem_sInter, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, SetLike.mem_coe]
  constructor
  · intro h
    have hv := h 0
    have hsub : {u | supportProfile L u = supportProfile L 0} ⊆ (L : Set (Heights n)) := by
      intro u hu
      have h0 : (Set.univ : Set (Fin n)) ∈ supportProfile L 0 :=
        ⟨0, L.zero_mem, fun i => le_refl _, fun i => by simp⟩
      rw [← (show supportProfile L u = supportProfile L 0 from hu)] at h0
      obtain ⟨a, ha, -, h2⟩ := h0
      have : a = u := funext fun i => (h2 i).2 (Set.mem_univ i)
      subst this
      exact ha
    exact closure_minimal hsub (Submodule.closed_of_finiteDimensional L) hv
  · intro hv w
    have ht : Filter.Tendsto (fun t : ℝ => v + t • w) (nhdsWithin 0 (Set.Ioi 0)) (nhds v) := by
      have hc : Continuous (fun t : ℝ => v + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have := hc.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    refine eventually_nhdsWithin_of_forall fun t (htt : 0 < t) => ?_
    show supportProfile L (v + t • w) = supportProfile L w
    rw [sp_add L hv, sp_smul L htt]

theorem evaluate_apply {n d : ℕ} (p : Fin n → Heights d) (a : Heights d) (i : Fin n) :
    evaluate p a i = pairing a (p i) := rfl

theorem lifted_eq {n d : ℕ} (p : Fin n → Heights d) (v : Heights n) :
    liftedCells p v = supportProfile (LinearMap.range (evaluate p)) v := by
  ext S
  constructor
  · rintro ⟨a, h1, h2⟩
    exact ⟨evaluate p a, ⟨a, rfl⟩, h1, h2⟩
  · rintro ⟨x, ⟨a, rfl⟩, h1, h2⟩
    exact ⟨a, h1, h2⟩

theorem secondary_eq {n d : ℕ} (p : Fin n → Heights d) :
    secondaryFan p = range (fun w => closure
      {v | supportProfile (LinearMap.range (evaluate p)) v =
        supportProfile (LinearMap.range (evaluate p)) w}) := by
  unfold secondaryFan
  simp only [lifted_eq]

theorem main_aux :
    ∀ (n d : ℕ) (_ : 0 < n) (_ : 0 < d)
      (F : Set (Set (Heights n))) (_ : IsPolytopalFan F),
    (∃ p : Fin n → Heights d, IsVertexConfiguration p ∧ F = secondaryFan p) ↔
    ∃ L : Submodule ℝ (Heights n),
      (L : Set (Heights n)) = ⋂₀ F ∧
      Module.finrank ℝ L = d ∧
      (fun _ => 1) ∈ L ∧
      (∀ i, ∃ a ∈ L, ∀ j, j ≠ i → a j < a i) ∧
      F = range (fun w => closure {v | supportProfile L v = supportProfile L w}) := by
  intro n d _ _ F _
  constructor
  · rintro ⟨p, ⟨hinj, ⟨f, hf⟩, hvert⟩, hF⟩
    rw [secondary_eq] at hF
    refine ⟨LinearMap.range (evaluate p), ?_, ?_, ?_, ?_, hF⟩
    · rw [hF, sInter_classes]
    · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    · exact ⟨f, funext fun i => hf i⟩
    · intro i
      obtain ⟨a, ha⟩ := hvert i
      exact ⟨evaluate p a, ⟨a, rfl⟩, ha⟩
  · rintro ⟨L, -, hfin, h1, hvert, hF⟩
    let e : (Fin d → ℝ) ≃ₗ[ℝ] L :=
      LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hfin])
    let φ : (Fin d → ℝ) →ₗ[ℝ] Heights n := L.subtype.comp e.toLinearMap
    let p : Fin n → Heights d := fun i j => φ (fun k => if j = k then 1 else 0) i
    have hev : ∀ a, evaluate p a = φ a := by
      intro a
      funext i
      rw [evaluate_apply, LinearMap.pi_apply_eq_sum_univ φ a, Finset.sum_apply]
      simp only [pairing, Pi.smul_apply, smul_eq_mul, p]
    have hφ : ∀ a, φ a = (e a : Heights n) := fun a => rfl
    have hrange : LinearMap.range (evaluate p) = L := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        rw [hev, hφ]
        exact (e a).2
      · intro hx
        refine ⟨e.symm ⟨x, hx⟩, ?_⟩
        rw [hev, hφ, LinearEquiv.apply_symm_apply]
    refine ⟨p, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro a b hab
      rw [hev, hev, hφ, hφ] at hab
      exact e.injective (Subtype.ext hab)
    · refine ⟨e.symm ⟨_, h1⟩, fun i => ?_⟩
      have := congrFun (hev (e.symm ⟨_, h1⟩)) i
      rw [evaluate_apply] at this
      rw [this, hφ, LinearEquiv.apply_symm_apply]
    · intro i
      obtain ⟨b, hb, hlt⟩ := hvert i
      refine ⟨e.symm ⟨b, hb⟩, fun j hj => ?_⟩
      have hj' := congrFun (hev (e.symm ⟨b, hb⟩)) j
      have hi' := congrFun (hev (e.symm ⟨b, hb⟩)) i
      rw [evaluate_apply] at hj' hi'
      rw [hj', hi', hφ, LinearEquiv.apply_symm_apply]
      exact hlt j hj
    · rw [secondary_eq, hrange]
      exact hF

end OMA.Sol_S_mo_199579

theorem OMA.solution : type_of% @OMA.S_mo_199579.main := OMA.Sol_S_mo_199579.main_aux

#print axioms OMA.solution
