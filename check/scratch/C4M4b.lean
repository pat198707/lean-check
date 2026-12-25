import Mathlib
/-! c4.M4 piece (Session 147): the tensor-test class is closed under d/dx, and hlim (stuck-pack form) transfers to the
  u-derivative test ∂_u (t0 ⊗ t1) = t0 ⊗ t1' - t0' ⊗ t1  (u = (q2-q1)/2, a = (q1+q2)/2, ∂_u = ∂_{q2} - ∂_{q1}). -/
open MeasureTheory Set Filter Topology Complex
open scoped ContDiff

namespace C4M4b

theorem factor_deriv {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t) (hs : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t x = 0) :
    ContDiff ℝ ∞ (deriv t) ∧ ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → deriv t x = 0 := by
  refine ⟨(contDiff_infty_iff_deriv.mp ht).2, ?_⟩
  obtain ⟨R, hR⟩ := hs
  refine ⟨R, fun x hx => ?_⟩
  have hev : t =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds (show x ∈ (Icc (-R) R)ᶜ from hx)] with y hy
    exact hR y hy
  rw [hev.deriv_eq, deriv_const]

/-- hlim for the u-derivative of a tensor test: from the stuck-pack `hint` and `hlim`. -/
theorem hlim_du {f : ℝ → ℂ → ℂ}
    (hint : ∀ y : ℝ, 0 < y → ∀ t0 t1 : ℝ → ℝ, ContDiff ℝ ∞ t0 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t0 x = 0) →
      ContDiff ℝ ∞ t1 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0) →
      Integrable (fun q : ℝ × ℝ => f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I) * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)))
    (hlim : ∀ t0 t1 : ℝ → ℝ, ContDiff ℝ ∞ t0 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t0 x = 0) →
      ContDiff ℝ ∞ t1 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0) →
      Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ, f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0))
    {t0 t1 : ℝ → ℝ} (h0 : ContDiff ℝ ∞ t0) (hs0 : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t0 x = 0)
    (h1 : ContDiff ℝ ∞ t1) (hs1 : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0) :
    Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ, f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * deriv t1 q.2 - deriv t0 q.1 * t1 q.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d0, ds0⟩ := factor_deriv h0 hs0
  obtain ⟨d1, ds1⟩ := factor_deriv h1 hs1
  have hA := hlim t0 (deriv t1) h0 hs0 d1 ds1
  have hB := hlim (deriv t0) t1 d0 ds0 h1 hs1
  have hAB := hA.sub hB
  rw [sub_zero] at hAB
  refine hAB.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [← integral_sub (hint y hy t0 (deriv t1) h0 hs0 d1 ds1) (hint y hy (deriv t0) t1 d0 ds0 h1 hs1)]
  congr 1
  funext q
  push_cast
  ring




/-- iterated derivatives of a compactly supported smooth test are again such tests. -/
theorem factor_iter {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t) (hs : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t x = 0) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n t) ∧ ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → iteratedDeriv n t x = 0 := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using And.intro ht hs
  | succ n ih => rw [iteratedDeriv_succ]; exact factor_deriv ih.1 ih.2

/-- hlim for the k-th u-derivative of a tensor test, written as the binomial kernel
  ∂_u^k (t0 ⊗ t1) = ∑_j C(k,j) (-1)^(k-j) t0^{(k-j)} ⊗ t1^{(j)}   (∂_u = ∂_{q2} - ∂_{q1}). -/
theorem hlim_du_iter {f : ℝ → ℂ → ℂ}
    (hint : ∀ y : ℝ, 0 < y → ∀ t0 t1 : ℝ → ℝ, ContDiff ℝ ∞ t0 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t0 x = 0) →
      ContDiff ℝ ∞ t1 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0) →
      Integrable (fun q : ℝ × ℝ => f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I) * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)))
    (hlim : ∀ t0 t1 : ℝ → ℝ, ContDiff ℝ ∞ t0 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t0 x = 0) →
      ContDiff ℝ ∞ t1 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0) →
      Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ, f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0))
    {t0 t1 : ℝ → ℝ} (h0 : ContDiff ℝ ∞ t0) (hs0 : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t0 x = 0)
    (h1 : ContDiff ℝ ∞ t1) (hs1 : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0) (k : ℕ) :
    Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ, f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)
              * iteratedDeriv (k - j) t0 q.1 * iteratedDeriv j t1 q.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have key : ∀ j : ℕ, Tendsto (fun y : ℝ => ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) : ℂ) *
      ∫ q : ℝ × ℝ, f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((iteratedDeriv (k - j) t0 q.1 * iteratedDeriv j t1 q.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    intro j
    have h := (hlim _ _ (factor_iter h0 hs0 (k - j)).1 (factor_iter h0 hs0 (k - j)).2
      (factor_iter h1 hs1 j).1 (factor_iter h1 hs1 j).2).const_mul
      (((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) : ℝ) : ℂ)
    rw [mul_zero] at h
    simpa using h
  have hsum := tendsto_finset_sum (Finset.range (k + 1)) (fun j _ => key j)
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hI : ∀ j ∈ Finset.range (k + 1), Integrable (fun q : ℝ × ℝ =>
      ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) : ℂ) * (f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((iteratedDeriv (k - j) t0 q.1 * iteratedDeriv j t1 q.2 : ℝ) : ℂ))) := fun j _ =>
    (hint y hy _ _ (factor_iter h0 hs0 (k - j)).1 (factor_iter h0 hs0 (k - j)).2
      (factor_iter h1 hs1 j).1 (factor_iter h1 hs1 j).2).const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum _ hI]
  congr 1
  funext q
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end C4M4b

#print axioms C4M4b.hlim_du_iter
