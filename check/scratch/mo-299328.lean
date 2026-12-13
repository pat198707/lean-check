import Mathlib.Tactic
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

lemma mo299328_dist_fst_le (x y : Plane) : |x.fst - y.fst| ≤ dist x y := by
  rw [WithLp.prod_dist_eq_of_L2]
  apply Real.abs_le_sqrt
  simp only [Real.dist_eq, sq_abs]
  nlinarith [sq_nonneg (x.snd - y.snd)]

lemma mo299328_horiz_dist (s t y : ℝ) :
    dist (WithLp.toLp 2 (s, y) : Plane) (WithLp.toLp 2 (t, y)) = dist s t := by
  rw [WithLp.prod_dist_eq_of_L2]
  simp [Real.sqrt_sq_eq_abs, Real.dist_eq]

lemma mo299328_horiz_len (y : ℝ) :
    eVariationOn (fun t : ℝ => (WithLp.toLp 2 (t, y) : Plane)) (Icc 0 1) = 1 := by
  apply le_antisymm
  · have hL : LipschitzOnWith 1 (fun t : ℝ => (WithLp.toLp 2 (t, y) : Plane)) univ :=
      (LipschitzWith.of_dist_le_mul fun s t => by simp [mo299328_horiz_dist]).lipschitzOnWith
    have := hL.comp_eVariationOn_le (g := id) (s := Icc (0:ℝ) 1) (mapsTo_univ _ _)
    simpa using this
  · have := eVariationOn.edist_le (fun t : ℝ => (WithLp.toLp 2 (t, y) : Plane))
      (s := Icc (0:ℝ) 1) (x := 0) (y := 1) (by simp) (by simp)
    rw [edist_dist, mo299328_horiz_dist] at this
    simpa [Real.dist_eq] using this

theorem OMA.solution : type_of% @OMA.S_mo_299328.main := by
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine ⟨fun t => WithLp.toLp 2 (t, y), ⟨?_, ?_⟩, ?_, mo299328_horiz_len y, ?_⟩
    · exact ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
        (continuous_id.prodMk continuous_const)).continuousOn
    · simp only [project, WithLp.toLp_fst, WithLp.toLp_snd]
      congr 1
      exact (AddCircle.coe_period (p := (1:ℝ))).trans (AddCircle.coe_zero (1:ℝ)).symm
    · rw [winding, horizontalStep, ← WithLp.toLp_sub]
      simp
    · ext ⟨a, b⟩
      simp only [curveImage, horizontalSlice, project, mem_image, mem_setOf_eq,
        Function.comp_apply, WithLp.toLp_fst, WithLp.toLp_snd, Prod.mk.injEq]
      constructor
      · rintro ⟨t, -, -, h⟩
        exact h.symm
      · intro hb
        refine ⟨(AddCircle.equivIco (1:ℝ) 0 a : ℝ), ?_, AddCircle.coe_equivIco, hb.symm⟩
        have h := (AddCircle.equivIco (1:ℝ) 0 a).2
        exact ⟨h.1, by linarith [h.2]⟩
  · intro n γ w hcl hsum
    have hfst : ∑ i, (w i : ℝ) * (winding (γ i)).fst = 1 := by
      have h := congrArg (WithLp.fstₗ 2 ℝ ℝ ℝ) hsum
      rw [map_sum] at h
      simpa [horizontalStep] using h
    have key : ∀ i, ENNReal.ofReal (|(w i : ℝ)| * |(winding (γ i)).fst|) ≤
        ENNReal.ofReal |(w i : ℝ)| * curveLength (γ i) := by
      intro i
      rw [ENNReal.ofReal_mul (abs_nonneg _)]
      gcongr
      calc ENNReal.ofReal |(winding (γ i)).fst|
          ≤ ENNReal.ofReal (dist (γ i 1) (γ i 0)) :=
            ENNReal.ofReal_le_ofReal
              (by simpa [winding, WithLp.sub_fst] using mo299328_dist_fst_le (γ i 1) (γ i 0))
        _ = edist (γ i 1) (γ i 0) := (edist_dist _ _).symm
        _ ≤ curveLength (γ i) := eVariationOn.edist_le _ (by simp) (by simp)
    calc (1 : ℝ≥0∞) = ENNReal.ofReal |∑ i, (w i : ℝ) * (winding (γ i)).fst| := by
          rw [hfst]; simp
      _ ≤ ENNReal.ofReal (∑ i, |(w i : ℝ)| * |(winding (γ i)).fst|) := by
          apply ENNReal.ofReal_le_ofReal
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp [abs_mul]
      _ = ∑ i, ENNReal.ofReal (|(w i : ℝ)| * |(winding (γ i)).fst|) :=
          ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)
      _ ≤ _ := Finset.sum_le_sum fun i _ => key i
  · intro h
    have hm : ((0 : UnitCircle), (0 : UnitCircle)) ∈ horizontalSlice 0 := rfl
    rw [h] at hm
    simp only [horizontalSlice, mem_setOf_eq] at hm
    rw [eq_comm, AddCircle.coe_eq_zero_iff] at hm
    obtain ⟨m, hm⟩ := hm
    have h1 : (m : ℝ) * 2 = 1 := by
      have : (m : ℝ) = 1 / 2 := by simpa using hm
      rw [this]; norm_num
    have : m * 2 = 1 := by exact_mod_cast h1
    omega

#print axioms OMA.solution
