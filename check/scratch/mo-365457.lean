import Mathlib

/-!
# Shortest paths with endpoints in the interior of an Alexandrov space

Source: https://mathoverflow.net/questions/365457

The question asks whether every shortest path between points outside the boundary of a
finite-dimensional Alexandrov space of curvature bounded below avoids the boundary. The
question also asks about the special case of a smooth Riemannian manifold with smooth boundary
under the same curvature assumption.

We use the metric double formulation. Perelman's doubling theorem gives the same lower
curvature bound on the double along the closed Alexandrov boundary (Alexander, Kapovitch and
Petrunin, https://arxiv.org/abs/1903.08539, Chapter 8, Remarks). One can then use any strictly
negative lower bound at most that bound, written as `-k^2` with `k > 0`. The formal theorem
takes the four-point comparison on that double as input. It applies more generally to a
nonempty closed gluing set `B` whenever its metric double has this comparison. It proves that
every shortest path with both endpoints outside `B` stays outside `B`.
-/

namespace OMA.S_mo_365457

/-- The metric double of `X` obtained by identifying the two copies of `B`. -/
abbrev Double {X : Type} [MetricSpace X] (B : Set X) [Nonempty B] :=
  Metric.GlueSpace (Φ := (Subtype.val : B → X)) (Ψ := (Subtype.val : B → X))
    (Isometry.of_dist_eq fun _ _ => rfl) (Isometry.of_dist_eq fun _ _ => rfl)

/-- The comparison angle between sides of lengths `a` and `b`, opposite the side of length
`c`, in the hyperbolic plane of curvature `-k^2`. -/
noncomputable def comparisonAngle (k a b c : ℝ) : ℝ :=
  Real.arccos ((Real.cosh (k * a) * Real.cosh (k * b) - Real.cosh (k * c)) /
    (Real.sinh (k * a) * Real.sinh (k * b)))

/-- Four-point comparison for an Alexandrov lower curvature bound of `-k^2`. -/
def FourPointComparison (Y : Type) [MetricSpace Y] (k : ℝ) : Prop :=
  ∀ p x y z : Y, 0 < dist p x → 0 < dist p y → 0 < dist p z →
    comparisonAngle k (dist p x) (dist p y) (dist x y) +
      comparisonAngle k (dist p y) (dist p z) (dist y z) +
      comparisonAngle k (dist p z) (dist p x) (dist z x) ≤ 2 * Real.pi

/-- A shortest path parametrized with constant speed on the unit interval. -/
def IsShortestPath {X : Type} [MetricSpace X] (γ : ℝ → X) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist (γ 0) (γ 1)

theorem angle_pi (k a b c : ℝ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (hc : a + b ≤ c) :
    comparisonAngle k a b c = Real.pi := by
  unfold comparisonAngle
  rw [Real.arccos_eq_pi]
  have hs : 0 < Real.sinh (k * a) * Real.sinh (k * b) :=
    mul_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.sinh_pos_iff.2 (by positivity))
  rw [div_le_iff₀ hs]
  have h : Real.cosh (k * (a + b)) ≤ Real.cosh (k * c) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by nlinarith)]
    nlinarith
  rw [mul_add, Real.cosh_add] at h
  linarith

theorem angle_pos (k a b c : ℝ) (hk : 0 < k) (ha : 0 < a) (hab : a = b) (hc : 0 < c) :
    0 < comparisonAngle k a b c := by
  subst hab
  unfold comparisonAngle
  have hs : 0 < Real.sinh (k * a) * Real.sinh (k * a) :=
    mul_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.sinh_pos_iff.2 (by positivity))
  rw [Real.arccos_pos, div_lt_one hs]
  have h1 := Real.cosh_sq (k * a)
  have h2 := Real.one_lt_cosh.2 (ne_of_gt (mul_pos hk hc))
  nlinarith

theorem main :
    ∀ (X : Type) [MetricSpace X] (B : Set X) [Nonempty B],
      IsClosed B → (∃ k : ℝ, 0 < k ∧ FourPointComparison (Double B) k) →
      ∀ γ : ℝ → X, IsShortestPath γ → γ 0 ∉ B → γ 1 ∉ B →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ B := by
  rintro X _ B _ hB ⟨k, hk, hcomp⟩ γ hγ h0 h1 t ht hbt
  set D := dist (γ 0) (γ 1) with hD
  have hx : dist (γ 0) (γ t) = t * D := by
    rw [hγ 0 ⟨le_refl _, zero_le_one⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have hy : dist (γ t) (γ 1) = (1 - t) * D := by
    rw [hγ t ht 1 ⟨zero_le_one, le_refl _⟩, abs_of_nonpos (by linarith [ht.2]), neg_sub]
  have hxpos : 0 < dist (γ t) (γ 0) :=
    dist_pos.2 (fun h => h0 (by rw [← h]; exact hbt))
  have hypos : 0 < dist (γ t) (γ 1) :=
    dist_pos.2 (fun h => h1 (by rw [← h]; exact hbt))
  have hsum : dist (γ t) (γ 0) + dist (γ t) (γ 1) = D := by
    rw [dist_comm, hx, hy]; ring
  let b : B := ⟨γ t, hbt⟩
  let hI : Isometry (Subtype.val : B → X) := Isometry.of_dist_eq fun _ _ => rfl
  let L : X → Double B := Metric.toGlueL hI hI
  let R : X → Double B := Metric.toGlueR hI hI
  have hLL : ∀ u v, dist (L u) (L v) = dist u v := fun _ _ => rfl
  have hRR : ∀ u v, dist (R u) (R v) = dist u v := fun _ _ => rfl
  have hLR : ∀ u v, dist (L u) (R v) = (⨅ z : B, dist u (z : X) + dist v (z : X)) + 0 :=
    fun _ _ => rfl
  have hcomm : L (γ t) = R (γ t) := congrFun (Metric.toGlue_commute hI hI) b
  have hinf : 0 < Metric.infDist (γ 1) B := (hB.notMem_iff_infDist_pos ⟨_, hbt⟩).1 h1
  have hP23 : 0 < dist (L (γ 1)) (R (γ 1)) := by
    rw [hLR]
    have : 2 * Metric.infDist (γ 1) B ≤ ⨅ z : B, dist (γ 1) (z : X) + dist (γ 1) (z : X) :=
      le_ciInf fun z => by
        have := Metric.infDist_le_dist_of_mem z.2 (x := γ 1)
        linarith
    linarith
  have hP31 : D ≤ dist (R (γ 1)) (L (γ 0)) := by
    rw [dist_comm, hLR, add_zero]
    exact le_ciInf fun z => dist_triangle_right _ _ _
  have hp1 : dist (L (γ t)) (L (γ 0)) = dist (γ t) (γ 0) := hLL _ _
  have hp2 : dist (L (γ t)) (L (γ 1)) = dist (γ t) (γ 1) := hLL _ _
  have hp3 : dist (L (γ t)) (R (γ 1)) = dist (γ t) (γ 1) := by rw [hcomm, hRR]
  have h12 : dist (L (γ 0)) (L (γ 1)) = D := hLL _ _
  have key := hcomp (L (γ t)) (L (γ 0)) (L (γ 1)) (R (γ 1))
    (by rw [hp1]; exact hxpos) (by rw [hp2]; exact hypos) (by rw [hp3]; exact hypos)
  have A1 : comparisonAngle k (dist (L (γ t)) (L (γ 0))) (dist (L (γ t)) (L (γ 1)))
      (dist (L (γ 0)) (L (γ 1))) = Real.pi := by
    rw [hp1, hp2, h12]; exact angle_pi _ _ _ _ hk hxpos hypos hsum.le
  have A2 : 0 < comparisonAngle k (dist (L (γ t)) (L (γ 1))) (dist (L (γ t)) (R (γ 1)))
      (dist (L (γ 1)) (R (γ 1))) := by
    rw [hp2, hp3]; exact angle_pos _ _ _ _ hk hypos rfl hP23
  have A3 : comparisonAngle k (dist (L (γ t)) (R (γ 1))) (dist (L (γ t)) (L (γ 0)))
      (dist (R (γ 1)) (L (γ 0))) = Real.pi := by
    rw [hp3, hp1]; exact angle_pi _ _ _ _ hk hypos hxpos (by linarith)
  rw [A1, A3] at key
  linarith

#print axioms main

end OMA.S_mo_365457
