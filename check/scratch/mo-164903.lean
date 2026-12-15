import Mathlib

/-!
# Minimax polynomial approximation of a planar curve

Source: https://mathoverflow.net/questions/164903/approximation-of-curves

The edited planar question asks for real polynomials `u, v` that interpolate two
given endpoints in the same connected component of the zero set of a real
function on the plane. They should minimize the maximum Euclidean distance
from `(u(t), v(t))` to that zero set for `0 ≤ t ≤ 1`.

We formalize the existence of that minimizer in the edited formulation, which
places no degree bound on the polynomials. The complex numbers represent the
Euclidean plane, with `u(t)` and `v(t)` as the real and imaginary coordinates.
The supremum in `maxError` is a maximum, since the zero set is nonempty and
distance to it is continuous on the compact parameter interval.
-/

namespace OMA.S_mo_164903

def zeroSet (f : ℂ → ℝ) : Set ℂ := {z | f z = 0}

noncomputable def point (u v : Polynomial ℝ) (t : ℝ) : ℂ :=
  Complex.ofReal (u.eval t) + Complex.ofReal (v.eval t) * Complex.I

def Interpolates (u v : Polynomial ℝ) (p₀ p₁ : ℂ) : Prop :=
  point u v 0 = p₀ ∧ point u v 1 = p₁

noncomputable def maxError (F : Set ℂ) (u v : Polynomial ℝ) : ℝ :=
  sSup ((fun t => Metric.infDist (point u v t) F) '' Set.Icc (0 : ℝ) 1)

theorem main :
    ∀ (f : ℂ → ℝ) (p₀ p₁ : ℂ), p₀ ∈ zeroSet f →
      p₁ ∈ connectedComponentIn (zeroSet f) p₀ →
      ∃ u v : Polynomial ℝ, Interpolates u v p₀ p₁ ∧
        ∀ a b : Polynomial ℝ, Interpolates a b p₀ p₁ →
          maxError (zeroSet f) u v ≤ maxError (zeroSet f) a b := by
  sorry

end OMA.S_mo_164903
open OMA.S_mo_164903

namespace OMA.D_mo_164903

open Polynomial

noncomputable def g : ℂ → ℝ := fun z => z.im * (z.re - 1)

theorem g_closed : IsClosed (zeroSet g) :=
  isClosed_eq (by unfold g; fun_prop) continuous_const

theorem g_nonempty : (zeroSet g).Nonempty := ⟨0, by simp [zeroSet, g]⟩

theorem mem_g (z : ℂ) : z ∈ zeroSet g ↔ z.im * (z.re - 1) = 0 := Iff.rfl

theorem conn : (1 + Complex.I : ℂ) ∈ connectedComponentIn (zeroSet g) 0 := by
  let S1 : Set ℂ := Set.range (fun x : ℝ => (x : ℂ))
  let S2 : Set ℂ := Set.range (fun y : ℝ => (1 : ℂ) + (y : ℂ) * Complex.I)
  have h1 : IsPreconnected S1 :=
    (isPreconnected_range (by fun_prop))
  have h2 : IsPreconnected S2 :=
    (isPreconnected_range (by fun_prop))
  have hU : IsPreconnected (S1 ∪ S2) :=
    IsPreconnected.union 1 ⟨1, by simp⟩ ⟨0, by simp⟩ h1 h2
  have hsub : S1 ∪ S2 ⊆ zeroSet g := by
    rintro z (⟨x, rfl⟩ | ⟨y, rfl⟩) <;> simp [zeroSet, g]
  have h0 : (0 : ℂ) ∈ S1 ∪ S2 := Or.inl ⟨0, by simp⟩
  exact hU.subset_connectedComponentIn h0 hsub (Or.inr ⟨1, by simp⟩)

noncomputable def un (n : ℕ) : ℝ[X] := 1 - (1 - X) ^ (n + 1)
noncomputable def vn (n : ℕ) : ℝ[X] := X ^ (n + 1)

theorem interp (n : ℕ) : Interpolates (un n) (vn n) 0 (1 + Complex.I) := by
  constructor <;> simp [point, un, vn]

theorem approx (n : ℕ) : maxError (zeroSet g) (un n) (vn n) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  unfold maxError
  apply csSup_le ((Set.nonempty_Icc.2 zero_le_one).image _)
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rcases le_total t (1 / 2) with h | h
  · have hq : ((((un n).eval t : ℝ)) : ℂ) ∈ zeroSet g := by simp [zeroSet, g]
    refine (Metric.infDist_le_dist_of_mem hq).trans ?_
    have : dist (point (un n) (vn n) t) (((un n).eval t : ℝ) : ℂ) = t ^ (n + 1) := by
      rw [Complex.dist_eq]
      simp only [point, add_sub_cancel_left, Complex.norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, vn, eval_pow, eval_X, Real.norm_eq_abs]
      exact abs_of_nonneg (pow_nonneg ht0 _)
    rw [this]
    exact pow_le_pow_left₀ ht0 h _
  · have hq : ((1 : ℂ) + (((vn n).eval t : ℝ) : ℂ) * Complex.I) ∈ zeroSet g := by
      simp [zeroSet, g]
    refine (Metric.infDist_le_dist_of_mem hq).trans ?_
    have : dist (point (un n) (vn n) t) ((1 : ℂ) + (((vn n).eval t : ℝ) : ℂ) * Complex.I)
        = (1 - t) ^ (n + 1) := by
      rw [Complex.dist_eq]
      have : point (un n) (vn n) t - ((1 : ℂ) + (((vn n).eval t : ℝ) : ℂ) * Complex.I)
          = (((un n).eval t - 1 : ℝ) : ℂ) := by
        simp only [point]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      simp only [un, eval_sub, eval_one, eval_pow, eval_X, sub_sub_cancel_left, abs_neg]
      exact abs_of_nonneg (pow_nonneg (by linarith) _)
    rw [this]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem point_cont (u v : ℝ[X]) : Continuous (point u v) := by
  unfold point
  have hu := u.continuous
  have hv := v.continuous
  fun_prop

end OMA.D_mo_164903

open OMA.D_mo_164903 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164903.main) := by
  intro hmain
  obtain ⟨u, v, hI, hmin⟩ := hmain g 0 (1 + Complex.I) (by simp [zeroSet, g]) conn
  set M := maxError (zeroSet g) u v with hM
  have hM0 : M ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := (hmin _ _ (interp n)).trans (approx n)
    have h2 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    linarith
  have hbdd : BddAbove ((fun t => Metric.infDist (point u v t) (zeroSet g)) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.bddAbove_image
      ((Metric.continuous_infDist_pt _).comp (point_cont u v)).continuousOn
  have hroot : ∀ t ∈ Set.Icc (0 : ℝ) 1, (v * (u - 1)).IsRoot t := by
    intro t ht
    have hle : Metric.infDist (point u v t) (zeroSet g) ≤ M :=
      le_csSup hbdd (Set.mem_image_of_mem _ ht)
    have h0 : Metric.infDist (point u v t) (zeroSet g) = 0 :=
      le_antisymm (hle.trans hM0) Metric.infDist_nonneg
    have hmem : point u v t ∈ zeroSet g := by
      rw [← g_closed.closure_eq]
      exact (Metric.mem_closure_iff_infDist_zero g_nonempty).2 h0
    rw [mem_g] at hmem
    simpa [point, Polynomial.IsRoot] using hmem
  have hP : v * (u - 1) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono hroot)
  rcases mul_eq_zero.1 hP with hv | hu
  · have := congrArg Complex.im hI.2
    simp [point, hv] at this
  · have hu' : u = 1 := sub_eq_zero.1 hu
    have := congrArg Complex.re hI.1
    simp [point, hu'] at this

#print axioms OMA.disproof
-- recheck
