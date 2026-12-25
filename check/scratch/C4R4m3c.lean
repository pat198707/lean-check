import Mathlib
open MeasureTheory Filter Set Complex Topology Metric

/-! R4 Meta step 3c: H = L-fold primitive of R with H^(L) = R, built EXPLICITLY (iterated Mathlib
  `Complex.wedgeIntegral` from the centre c of a disc on which R is holomorphic), so that later
  measurability in the parameter a and L^1_a bounds can be read off the formula. -/
namespace C4R4m3c

/-- k-fold wedge primitive of R from base point c. -/
noncomputable def wprim (c : ℂ) (R : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => R
  | k + 1 => fun w => wedgeIntegral c w (wprim c R k)

theorem wprim_zero (c : ℂ) (R : ℂ → ℂ) : wprim c R 0 = R := rfl

theorem wprim_succ (c : ℂ) (R : ℂ → ℂ) (k : ℕ) :
    wprim c R (k + 1) = fun w => wedgeIntegral c w (wprim c R k) := rfl

theorem wprim_diff {c : ℂ} {r : ℝ} {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R (ball c r)) :
    ∀ k : ℕ, DifferentiableOn ℂ (wprim c R k) (ball c r) ∧
      ∀ z ∈ ball c r, HasDerivAt (wprim c R (k + 1)) (wprim c R k z) z := by
  intro k
  induction k with
  | zero =>
    refine ⟨by rw [wprim_zero]; exact hR, fun z hz => ?_⟩
    have h0 : DifferentiableOn ℂ (wprim c R 0) (ball c r) := by rw [wprim_zero]; exact hR
    show HasDerivAt (fun w => wedgeIntegral c w (wprim c R 0)) _ z
    exact h0.isConservativeOn.hasDerivAt_wedgeIntegral h0.continuousOn hz
  | succ k ih =>
    have hd : DifferentiableOn ℂ (wprim c R (k + 1)) (ball c r) :=
      fun z hz => (ih.2 z hz).differentiableAt.differentiableWithinAt
    refine ⟨hd, fun z hz => ?_⟩
    show HasDerivAt (fun w => wedgeIntegral c w (wprim c R (k + 1))) _ z
    exact hd.isConservativeOn.hasDerivAt_wedgeIntegral hd.continuousOn hz

theorem iteratedDeriv_eqOn_openC {g₁ g₂ : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (h : EqOn g₁ g₂ S) :
    ∀ k : ℕ, EqOn (iteratedDeriv k g₁) (iteratedDeriv k g₂) S := by
  intro k
  induction k with
  | zero => simpa [iteratedDeriv_zero] using h
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv k g₁ =ᶠ[𝓝 t] iteratedDeriv k g₂ := by
      filter_upwards [hS.mem_nhds ht] with x hx using ih hx
    exact hev.deriv_eq

theorem wprim_iter {c : ℂ} {r : ℝ} {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R (ball c r)) :
    ∀ m k : ℕ, EqOn (iteratedDeriv m (wprim c R (k + m))) (wprim c R k) (ball c r) := by
  intro m
  induction m with
  | zero => intro k z _; simp [iteratedDeriv_zero]
  | succ m ih =>
    intro k z hz
    rw [iteratedDeriv_succ']
    have heq : EqOn (deriv (wprim c R (k + (m + 1)))) (wprim c R (k + m)) (ball c r) := by
      intro y hy
      have e : k + (m + 1) = (k + m) + 1 := by omega
      rw [e]
      exact ((wprim_diff hR (k + m)).2 y hy).deriv
    rw [iteratedDeriv_eqOn_openC isOpen_ball heq m hz]
    exact ih k hz

/-- Meta step 3 (algebraic part): H := wprim c R L satisfies H^(L) = R on the disc. -/
theorem wprim_top {c : ℂ} {r : ℝ} {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R (ball c r)) (L : ℕ) :
    DifferentiableOn ℂ (wprim c R L) (ball c r) ∧
      EqOn (iteratedDeriv L (wprim c R L)) R (ball c r) := by
  refine ⟨(wprim_diff hR L).1, fun z hz => ?_⟩
  have h := wprim_iter hR L 0 hz
  rw [Nat.zero_add] at h
  exact h

end C4R4m3c

#print axioms C4R4m3c.wprim_top
