import Mathlib

/-!
# Nonunique length minimizers in a homology class on the flat torus

Source: https://mathoverflow.net/questions/299328/dual-to-hodge-theory

The question asks whether a Riemannian metric gives a best homology representative, as
in Hodge theory. The author suggests that a torus may have several best representatives
and asks in the comments whether minimum-volume representatives are unique.

We formalize this uniqueness question on the square flat torus. Under the standard winding
coordinates on its first homology, the class (1, 0) has a different length-one minimizing
circle at each height. A closed curve is given by a lift to the Euclidean covering plane,
and its winding is the endpoint displacement. The curve length is the metric variation
of the lift, which gives the flat length since the covering projection is a local isometry.
For a rational weighted family of closed curves the class is the sum of the weighted
windings, and the length counts each component with the absolute value of its weight.
The lower bound thus includes disconnected representatives and rational multiplicities.
-/

namespace OMA.S_mo_299328

open Set
open scoped BigOperators ENNReal

abbrev Plane := WithLp 2 (ℝ × ℝ)
abbrev UnitCircle := AddCircle (1 : ℝ)
abbrev FlatTorus := UnitCircle × UnitCircle

/-- The quotient of the Euclidean covering plane by integer translations. -/
def project (p : Plane) : FlatTorus := ((p.fst : UnitCircle), (p.snd : UnitCircle))

def ClosedLift (γ : ℝ → Plane) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ project (γ 1) = project (γ 0)

noncomputable def winding (γ : ℝ → Plane) : Plane := γ 1 - γ 0

noncomputable def curveLength (γ : ℝ → Plane) : ℝ≥0∞ :=
  eVariationOn γ (Icc 0 1)

def curveImage (γ : ℝ → Plane) : Set FlatTorus :=
  (project ∘ γ) '' Icc 0 1

def horizontalSlice (c : UnitCircle) : Set FlatTorus :=
  {p | p.2 = c}

noncomputable def horizontalStep : Plane := WithLp.toLp 2 (1, 0)

/-- The horizontal homology class has distinct shortest representatives of length one. -/
theorem main :
    (∀ c : UnitCircle, ∃ γ : ℝ → Plane,
      ClosedLift γ ∧ winding γ = horizontalStep ∧ curveLength γ = 1 ∧
        curveImage γ = horizontalSlice c) ∧
    (∀ (n : ℕ) (γ : Fin n → ℝ → Plane) (w : Fin n → ℚ),
      (∀ i, ClosedLift (γ i)) →
      (∑ i, (w i : ℝ) • winding (γ i)) = horizontalStep →
      1 ≤ ∑ i, ENNReal.ofReal |(w i : ℝ)| * curveLength (γ i)) ∧
    horizontalSlice 0 ≠ horizontalSlice ((1 / 2 : ℝ) : UnitCircle) := by
  sorry

end OMA.S_mo_299328

open OMA.S_mo_299328
open Set
open scoped BigOperators ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_299328.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    set y : ℝ := (AddCircle.equivIco (1 : ℝ) 0 c : ℝ) with hy
    have hyc : ((y : ℝ) : UnitCircle) = c := AddCircle.coe_equivIco
    let γ : ℝ → Plane := fun t => WithLp.toLp 2 (t, y)
    have hsub : ∀ s t : ℝ, γ s - γ t = WithLp.toLp 2 (s - t, (0 : ℝ)) := by
      intro s t
      simp only [γ, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
    have hd : ∀ s t : ℝ, dist (γ s) (γ t) = dist s t := by
      intro s t
      rw [dist_eq_norm, hsub, Real.dist_eq]
      simp
    have hiso : Isometry γ := Isometry.of_dist_eq hd
    have hL : LipschitzWith 1 γ := hiso.lipschitz
    refine ⟨γ, ⟨hL.continuous.continuousOn, ?_⟩, ?_, ?_, ?_⟩
    · simp only [project, γ, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [AddCircle.coe_period]
      simp
    · simp only [winding, horizontalStep, hsub, sub_zero]
    · apply le_antisymm
      · have h := (hL.lipschitzOnWith (s := univ)).comp_eVariationOn_le
          (g := id) (s := Icc (0 : ℝ) 1) (mapsTo_univ _ _)
        simpa [curveLength] using h
      · have h := eVariationOn.edist_le γ (left_mem_Icc.2 (zero_le_one' ℝ))
          (right_mem_Icc.2 (zero_le_one' ℝ))
        rw [edist_dist, hd] at h
        simpa [curveLength, Real.dist_eq] using h
    · ext ⟨a, b⟩
      constructor
      · rintro ⟨t, -, h⟩
        simp only [Function.comp, project, γ, WithLp.toLp_fst, WithLp.toLp_snd,
          Prod.mk.injEq] at h
        show b = c
        rw [← h.2, hyc]
      · intro hb
        change b = c at hb
        set t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 a : ℝ) with ht
        have hta : ((t : ℝ) : UnitCircle) = a := AddCircle.coe_equivIco
        have htI : t ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 a).2
        refine ⟨t, ⟨htI.1, by linarith [htI.2]⟩, ?_⟩
        simp only [Function.comp, project, γ, WithLp.toLp_fst, WithLp.toLp_snd, hta, hyc, hb]
  · intro n γ w _ hsum
    have key : ∀ i, ENNReal.ofReal |(winding (γ i)).fst| ≤ curveLength (γ i) := fun i => by
      calc ENNReal.ofReal |(winding (γ i)).fst|
          = edist ((γ i 1).fst) ((γ i 0).fst) := by
            rw [edist_dist, Real.dist_eq, winding, WithLp.sub_fst]
        _ ≤ edist (γ i 1) (γ i 0) := WithLp.edist_fst_le _ _
        _ ≤ curveLength (γ i) := eVariationOn.edist_le _ (right_mem_Icc.2 (zero_le_one' ℝ))
            (left_mem_Icc.2 (zero_le_one' ℝ))
    have hlin : ∀ s : Finset (Fin n), (∑ i ∈ s, (w i : ℝ) • winding (γ i)).fst
        = ∑ i ∈ s, (w i : ℝ) * (winding (γ i)).fst := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [WithLp.zero_fst]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, WithLp.add_fst, WithLp.smul_fst, ih,
          smul_eq_mul]
    have h1 : (1 : ℝ) ≤ ∑ i, |(w i : ℝ)| * |(winding (γ i)).fst| := by
      have : (1 : ℝ) = ∑ i, (w i : ℝ) * (winding (γ i)).fst := by
        rw [← hlin, hsum]
        rfl
      rw [this]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← abs_mul]
      exact le_abs_self _
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (∑ i, |(w i : ℝ)| * |(winding (γ i)).fst|) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ∑ i, ENNReal.ofReal |(w i : ℝ)| * ENNReal.ofReal |(winding (γ i)).fst| := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
          exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (abs_nonneg _)
      _ ≤ ∑ i, ENNReal.ofReal |(w i : ℝ)| * curveLength (γ i) :=
          Finset.sum_le_sum fun i _ => by gcongr; exact key i
  · intro h
    have h0 : ((0 : UnitCircle), (0 : UnitCircle)) ∈ horizontalSlice 0 := rfl
    rw [h] at h0
    change (0 : UnitCircle) = ((1 / 2 : ℝ) : UnitCircle) at h0
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0.symm
    rw [zsmul_eq_mul, mul_one] at hm
    have h2 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h3 : 2 * m = 1 := by exact_mod_cast h2
    omega


#print axioms OMA.solution
