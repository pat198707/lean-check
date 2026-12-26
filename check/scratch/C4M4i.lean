import Mathlib
-- check3: fix line 469 (rw already closed goal)
/-! c4.M4 piece (Session 147): the tensor-test class is closed under d/dx, and hlim (stuck-pack form) transfers to the
  u-derivative test ∂_u (t0 ⊗ t1) = t0 ⊗ t1' - t0' ⊗ t1  (u = (q2-q1)/2, a = (q1+q2)/2, ∂_u = ∂_{q2} - ∂_{q1}). -/
open MeasureTheory Set Filter Topology Complex
open scoped ContDiff

namespace C4M4b2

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

/-- integration by parts on ℝ against a compactly supported smooth real test: no boundary terms. -/
theorem ibp_test {F F' : ℝ → ℂ} (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : Continuous F')
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → φ x = 0) :
    ∫ x, F x * ((deriv φ x : ℝ) : ℂ) = - ∫ x, F' x * ((φ x : ℝ) : ℂ) := by
  obtain ⟨hd, R', hR'⟩ := factor_deriv hφ hs
  obtain ⟨R, hR⟩ := hs
  set S : ℝ := |R| + |R'| + 1 with hSdef
  have hS : -S ≤ S := by have := abs_nonneg R; have := abs_nonneg R'; linarith
  have out : ∀ x, x ∉ Ioc (-S) S → x ∉ Icc (-R) R ∧ x ∉ Icc (-R') R' := by
    intro x hx
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    have h1 := le_abs_self R; have h2 := neg_abs_le R; have h3 := le_abs_self R'; have h4 := neg_abs_le R'
    have h5 := abs_nonneg R; have h6 := abs_nonneg R'
    constructor <;> intro hm <;> simp only [mem_Icc] at hm <;> rcases hx with hx | hx <;> linarith [hm.1, hm.2]
  have z1 : ∀ x, x ∉ Ioc (-S) S → F x * ((deriv φ x : ℝ) : ℂ) = 0 := by
    intro x hx; rw [hR' x (out x hx).2]; simp
  have z2 : ∀ x, x ∉ Ioc (-S) S → F' x * ((φ x : ℝ) : ℂ) = 0 := by
    intro x hx; rw [hR x (out x hx).1]; simp
  have bS : φ S = 0 := hR S (fun hm => by
    have := abs_nonneg R; have := abs_nonneg R'; have := le_abs_self R; simp only [mem_Icc] at hm; linarith [hm.2])
  have bmS : φ (-S) = 0 := hR (-S) (fun hm => by
    have := abs_nonneg R; have := abs_nonneg R'; have := neg_abs_le R; have := le_abs_self R; simp only [mem_Icc] at hm; linarith [hm.1])
  have hdiff : Differentiable ℝ φ := (contDiff_infty_iff_deriv.mp hφ).1
  have hv : ∀ x ∈ uIcc (-S) S, HasDerivAt (fun x => ((φ x : ℝ) : ℂ)) ((deriv φ x : ℝ) : ℂ) x :=
    fun x _ => (hdiff x).hasDerivAt.ofReal_comp
  have hu : ∀ x ∈ uIcc (-S) S, HasDerivAt F (F' x) x := fun x _ => hF x
  have hi1 : IntervalIntegrable F' volume (-S) S := hF'.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => ((deriv φ x : ℝ) : ℂ)) volume (-S) S :=
    (continuous_ofReal.comp hd.continuous).intervalIntegrable _ _
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hi1 hi2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z1, ← setIntegral_eq_integral_of_forall_compl_eq_zero z2,
    ← intervalIntegral.integral_of_le hS, ← intervalIntegral.integral_of_le hS, key, bS, bmS]
  simp

end C4M4b2

namespace C4M4d
open C4M4b2

/-- k-fold integration by parts against a compactly supported smooth real test (no boundary terms):
  F 0, ..., F k with F (j+1) = (F j)' everywhere, all continuous ⇒ ∫ F0 · φ^{(k)} = (-1)^k ∫ Fk · φ. -/
theorem ibp_iter (k : ℕ) : ∀ {F : ℕ → ℝ → ℂ}, (∀ j < k, ∀ x, HasDerivAt (F j) (F (j+1) x) x) →
    (∀ j ≤ k, Continuous (F j)) → ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → φ x = 0) →
    ∫ x, F 0 x * ((iteratedDeriv k φ x : ℝ) : ℂ) = (-1 : ℂ) ^ k * ∫ x, F k x * ((φ x : ℝ) : ℂ) := by
  induction k with
  | zero => intro F _ _ φ _ _; simp
  | succ k ih =>
    intro F hF hc φ hφ hs
    obtain ⟨hd, hds⟩ := factor_deriv hφ hs
    have h1 := ih (F := F) (fun j hj x => hF j (by omega) x) (fun j hj => hc j (by omega)) hd hds
    have h2 := ibp_test (hF k (by omega)) (hc (k+1) le_rfl) hφ hs
    rw [iteratedDeriv_succ', h1, h2, pow_succ]
    ring

/-- the same on a horizontal line u ↦ u + y·I for complex functions G j that are complex-differentiable along the line. -/
theorem ibp_iter_line (k : ℕ) {G : ℕ → ℂ → ℂ} (y : ℝ)
    (hG : ∀ j < k, ∀ u : ℝ, HasDerivAt (G j) (G (j+1) ((u : ℂ) + (y : ℂ) * I)) ((u : ℂ) + (y : ℂ) * I))
    (hc : ∀ j ≤ k, Continuous (fun u : ℝ => G j ((u : ℂ) + (y : ℂ) * I)))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → φ x = 0) :
    ∫ u : ℝ, G 0 ((u : ℂ) + (y : ℂ) * I) * ((iteratedDeriv k φ u : ℝ) : ℂ)
      = (-1 : ℂ) ^ k * ∫ u : ℝ, G k ((u : ℂ) + (y : ℂ) * I) * ((φ u : ℝ) : ℂ) := by
  refine ibp_iter k (F := fun j u => G j ((u : ℂ) + (y : ℂ) * I)) ?_ hc hφ hs
  intro j hj u
  have h0 : HasDerivAt (fun z : ℂ => G j (z + (y : ℂ) * I)) (G (j+1) ((u : ℂ) + (y : ℂ) * I)) (u : ℂ) :=
    (hG j hj u).comp_add_const (u : ℂ) ((y : ℂ) * I)
  exact h0.comp_ofReal

end C4M4d


/-! ## C4M4e: the k-th u-derivative of the shear tensor test u ↦ t0(a-u) t1(a+u) is the binomial kernel of hlim_du_iter. -/
section C4M4e
namespace C4M4e

noncomputable def tf (t0 t1 : ℝ → ℝ) (a u : ℝ) (i j : ℕ) : ℝ :=
  iteratedDeriv i t1 (a + u) * ((-1 : ℝ) ^ j * iteratedDeriv j t0 (a - u))

noncomputable def P (t0 t1 : ℝ → ℝ) (a : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)), (k.choose ij.1 : ℝ) * tf t0 t1 a u ij.1 ij.2

lemma hasDerivAt_tf {t0 t1 : ℝ → ℝ} (h0 : ContDiff ℝ ∞ t0) (h1 : ContDiff ℝ ∞ t1) (a u : ℝ) (i j : ℕ) :
    HasDerivAt (fun v => tf t0 t1 a v i j) (tf t0 t1 a u (i+1) j + tf t0 t1 a u i (j+1)) u := by
  have e1 := ((h1.differentiable_iteratedDeriv i (by exact_mod_cast ENat.coe_lt_top i)) (a + u)).hasDerivAt
  have e0 := ((h0.differentiable_iteratedDeriv j (by exact_mod_cast ENat.coe_lt_top j)) (a - u)).hasDerivAt
  have d1 : HasDerivAt (fun v => iteratedDeriv i t1 (a + v)) (iteratedDeriv (i+1) t1 (a + u)) u := by
    rw [iteratedDeriv_succ]
    first
      | exact HasDerivAt.comp_const_add a u e1
      | exact e1.comp_const_add a u
      | (have := e1.comp u ((hasDerivAt_id u).const_add a); simp only [mul_one, id] at this; exact this)
  have d0 : HasDerivAt (fun v => iteratedDeriv j t0 (a - v)) (-(iteratedDeriv (j+1) t0 (a - u))) u := by
    rw [iteratedDeriv_succ]
    first
      | exact HasDerivAt.comp_const_sub a u e0
      | exact e0.comp_const_sub a u
      | (have := e0.comp u ((hasDerivAt_id u).const_sub a); simp only [mul_neg, mul_one, id] at this; exact this)
  have h := d1.mul (d0.const_mul ((-1 : ℝ) ^ j))
  convert h using 1 <;> first | rfl | (simp only [tf]; ring) | ring

lemma hasDerivAt_P {t0 t1 : ℝ → ℝ} (h0 : ContDiff ℝ ∞ t0) (h1 : ContDiff ℝ ∞ t1) (a : ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (P t0 t1 a k) (P t0 t1 a (k+1) u) u := by
  have key := Finset.sum_antidiagonal_choose_succ_mul (fun i j => tf t0 t1 a u i j) k
  try simp only at key
  have hBC : ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)),
      (k.choose ij.2 : ℝ) * tf t0 t1 a u (ij.1 + 1) ij.2
      = ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)),
      (k.choose ij.1 : ℝ) * tf t0 t1 a u (ij.1 + 1) ij.2 := by
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [(Nat.choose_symm_of_eq_add hij.symm).symm]
  have hval : P t0 t1 a (k+1) u = ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)),
      (k.choose ij.1 : ℝ) * (tf t0 t1 a u (ij.1 + 1) ij.2 + tf t0 t1 a u ij.1 (ij.2 + 1)) := by
    unfold P
    rw [key, hBC]
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  have hfun : P t0 t1 a k = fun y => ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ)),
      (k.choose ij.1 : ℝ) * tf t0 t1 a y ij.1 ij.2 := rfl
  rw [hfun, hval]
  first
    | exact HasDerivAt.fun_sum (fun (ij : ℕ × ℕ) _ => (hasDerivAt_tf h0 h1 a u ij.1 ij.2).const_mul (k.choose ij.1 : ℝ))
    | (have hs := HasDerivAt.sum (u := (Finset.HasAntidiagonal.antidiagonal k : Finset (ℕ × ℕ))) (x := u)
          (fun (ij : ℕ × ℕ) _ => (hasDerivAt_tf h0 h1 a u ij.1 ij.2).const_mul (k.choose ij.1 : ℝ))
       convert hs using 1 <;> first | rfl | (ext y; simp [Finset.sum_apply]))

/-- ∂_u^k (t0(a-u) t1(a+u)) = ∑_j C(k,j) (-1)^(k-j) t0^{(k-j)}(a-u) t1^{(j)}(a+u), for smooth t0, t1 (all k, all a). -/
theorem iteratedDeriv_shear_tensor {t0 t1 : ℝ → ℝ} (h0 : ContDiff ℝ ∞ t0) (h1 : ContDiff ℝ ∞ t1) (a : ℝ) (k : ℕ) :
    iteratedDeriv k (fun u => t0 (a - u) * t1 (a + u)) = fun u =>
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)
        * iteratedDeriv (k - j) t0 (a - u) * iteratedDeriv j t1 (a + u) := by
  have hP : ∀ k : ℕ, iteratedDeriv k (fun u => t0 (a - u) * t1 (a + u)) = P t0 t1 a k := by
    intro k
    induction k with
    | zero =>
      rw [iteratedDeriv_zero]
      funext u
      simp [P, tf]
      try ring
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext u
      exact (hasDerivAt_P h0 h1 a k u).deriv
  rw [hP k]
  funext u
  rw [P, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (k.choose i : ℝ) * tf t0 t1 a u i j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [tf]
  ring

end C4M4e
end C4M4e

/-! ## C4M4f: at fixed a, ∂_u^k moves from the shear tensor test onto G(a, · + yI): the u-line pairing against the
  binomial kernel of hlim_du_iter equals (-1)^k times the pairing of the k-th derivative against t0(a-u) t1(a+u). -/
section C4M4f
namespace C4M4f
open C4M4b2 C4M4d C4M4e

theorem shear_contDiff {t0 t1 : ℝ → ℝ} (h0 : ContDiff ℝ ∞ t0) (h1 : ContDiff ℝ ∞ t1) (a : ℝ) :
    ContDiff ℝ ∞ (fun u => t0 (a - u) * t1 (a + u)) :=
  (h0.comp (contDiff_const.sub contDiff_id)).mul (h1.comp (contDiff_const.add contDiff_id))

theorem shear_support {t0 t1 : ℝ → ℝ} (hs1 : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0) (a : ℝ) :
    ∃ R : ℝ, ∀ u, u ∉ Icc (-R) R → t0 (a - u) * t1 (a + u) = 0 := by
  obtain ⟨R, hR⟩ := hs1
  refine ⟨|a| + |R|, fun u hu => ?_⟩
  have : a + u ∉ Icc (-R) R := by
    intro hm
    simp only [mem_Icc] at hm
    apply hu
    simp only [mem_Icc]
    have := le_abs_self a; have := neg_abs_le a; have := le_abs_self R; have := neg_abs_le R
    constructor <;> linarith [hm.1, hm.2]
  rw [hR _ this, mul_zero]

/-- fixed a, height y: ∫ G0(u+yI) · ∑_j C(k,j)(-1)^(k-j) t0^{(k-j)}(a-u) t1^{(j)}(a+u) du
    = (-1)^k ∫ Gk(u+yI) · t0(a-u) t1(a+u) du, for G j complex-differentiable along the line with G (j+1) = (G j)'. -/
theorem ibp_shear_line (k : ℕ) {G : ℕ → ℂ → ℂ} (y : ℝ)
    (hG : ∀ j < k, ∀ u : ℝ, HasDerivAt (G j) (G (j+1) ((u : ℂ) + (y : ℂ) * I)) ((u : ℂ) + (y : ℂ) * I))
    (hc : ∀ j ≤ k, Continuous (fun u : ℝ => G j ((u : ℂ) + (y : ℂ) * I)))
    {t0 t1 : ℝ → ℝ} (h0 : ContDiff ℝ ∞ t0) (h1 : ContDiff ℝ ∞ t1)
    (hs1 : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0) (a : ℝ) :
    ∫ u : ℝ, G 0 ((u : ℂ) + (y : ℂ) * I) *
        ((∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)
          * iteratedDeriv (k - j) t0 (a - u) * iteratedDeriv j t1 (a + u) : ℝ) : ℂ)
      = (-1 : ℂ) ^ k * ∫ u : ℝ, G k ((u : ℂ) + (y : ℂ) * I) * ((t0 (a - u) * t1 (a + u) : ℝ) : ℂ) := by
  have key := ibp_iter_line k y hG hc (shear_contDiff h0 h1 a) (shear_support hs1 a)
  rw [iteratedDeriv_shear_tensor h0 h1 a k] at key
  exact key

end C4M4f
end C4M4f

/-! ## C4M4g: the same on the (a,u)-plane (Fubini), G depending on a. -/
section C4M4g
namespace C4M4g
open C4M4b2 C4M4d C4M4e C4M4f

/-- (a,u)-plane: for G a j complex-differentiable along u ↦ u + yI with G a (j+1) = (G a j)', and both integrands integrable
    on ℝ×ℝ: ∫∫ G a 0 (u+yI) · [binomial kernel at (a-u, a+u)] = (-1)^k ∫∫ G a k (u+yI) · t0(a-u) t1(a+u). -/
theorem ibp_shear_plane (k : ℕ) {G : ℝ → ℕ → ℂ → ℂ} (y : ℝ)
    (hG : ∀ a : ℝ, ∀ j < k, ∀ u : ℝ,
      HasDerivAt (G a j) (G a (j+1) ((u : ℂ) + (y : ℂ) * I)) ((u : ℂ) + (y : ℂ) * I))
    (hc : ∀ a : ℝ, ∀ j ≤ k, Continuous (fun u : ℝ => G a j ((u : ℂ) + (y : ℂ) * I)))
    {t0 t1 : ℝ → ℝ} (h0 : ContDiff ℝ ∞ t0) (h1 : ContDiff ℝ ∞ t1)
    (hs1 : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0)
    (hI0 : Integrable (fun p : ℝ × ℝ => G p.1 0 ((p.2 : ℂ) + (y : ℂ) * I) *
        ((∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)
          * iteratedDeriv (k - j) t0 (p.1 - p.2) * iteratedDeriv j t1 (p.1 + p.2) : ℝ) : ℂ)))
    (hIk : Integrable (fun p : ℝ × ℝ => G p.1 k ((p.2 : ℂ) + (y : ℂ) * I) *
        ((t0 (p.1 - p.2) * t1 (p.1 + p.2) : ℝ) : ℂ))) :
    ∫ p : ℝ × ℝ, G p.1 0 ((p.2 : ℂ) + (y : ℂ) * I) *
        ((∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)
          * iteratedDeriv (k - j) t0 (p.1 - p.2) * iteratedDeriv j t1 (p.1 + p.2) : ℝ) : ℂ)
      = (-1 : ℂ) ^ k * ∫ p : ℝ × ℝ, G p.1 k ((p.2 : ℂ) + (y : ℂ) * I) *
        ((t0 (p.1 - p.2) * t1 (p.1 + p.2) : ℝ) : ℂ) := by
  rw [Measure.volume_eq_prod, integral_prod _ hI0, integral_prod _ hIk, ← integral_const_mul]
  congr 1
  funext a
  exact ibp_shear_line k y (hG a) (hc a) h0 h1 hs1 a

end C4M4g
end C4M4g


/-! ## C4e14 (shear change of variables), unchanged -/
section C4e14part
open MeasureTheory Module

namespace C4e14

/-- The shear `(a, u) ↦ (a - u, a + u)` as a linear map, written by its matrix. -/
noncomputable def shearL : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) !![1, -1; 1, 1]

lemma shearL_apply (p : ℝ × ℝ) : shearL p = (p.1 - p.2, p.1 + p.2) := by
  rw [shearL, Matrix.toLin_finTwoProd_apply]
  simp only [Prod.mk.injEq]
  constructor <;> ring

lemma det_shearL : LinearMap.det shearL = 2 := by
  rw [shearL, LinearMap.det_toLin, Matrix.det_fin_two_of]
  norm_num

/-- The shear as a measurable equivalence (inverse `(x0, x1) ↦ ((x0 + x1)/2, (x1 - x0)/2)`). -/
noncomputable def shearE : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 - p.2, p.1 + p.2)
  invFun q := ((q.1 + q.2) / 2, (q.2 - q.1) / 2)
  left_inv p := by
    ext <;> first | (simp; done) | (simp; ring) | (dsimp only; ring)
  right_inv q := by
    ext <;> first | (simp; done) | (simp; ring) | (dsimp only; ring)
  measurable_toFun :=
    ((continuous_fst.sub continuous_snd).prodMk (continuous_fst.add continuous_snd)).measurable
  measurable_invFun :=
    (((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_snd.sub continuous_fst).div_const 2)).measurable

lemma shearE_apply (p : ℝ × ℝ) : shearE p = (p.1 - p.2, p.1 + p.2) := rfl

lemma coe_shearE : (shearE : ℝ × ℝ → ℝ × ℝ) = shearL := by
  funext p
  rw [shearE_apply, shearL_apply]

/-- Lebesgue measure pushed forward by the shear is half of Lebesgue measure. -/
theorem map_shearE :
    Measure.map shearE (volume : Measure (ℝ × ℝ)) = ENNReal.ofReal |(2 : ℝ)⁻¹| • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ)) (f := shearL)
    (by rw [det_shearL]; norm_num)
  rw [det_shearL] at h
  rw [coe_shearE]
  exact h

/-- Change of variables for the shear: `∫ F(a - u, a + u) d(a,u) = (1/2) • ∫ F`. -/
theorem integral_comp_shear {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : ℝ × ℝ → G) :
    ∫ p : ℝ × ℝ, F (p.1 - p.2, p.1 + p.2) = (1 / 2 : ℝ) • ∫ q : ℝ × ℝ, F q := by
  have h := integral_map_equiv shearE F (μ := (volume : Measure (ℝ × ℝ)))
  rw [map_shearE, integral_smul_measure] at h
  simp only [shearE_apply] at h
  rw [← h, ENNReal.toReal_ofReal (abs_nonneg _)]
  norm_num

/-- Integrability transfers along the shear. -/
theorem integrable_comp_shear {G : Type*} [NormedAddCommGroup G] {F : ℝ × ℝ → G}
    (hF : Integrable F) : Integrable (fun p : ℝ × ℝ => F (p.1 - p.2, p.1 + p.2)) := by
  have h1 : Integrable F (Measure.map shearE (volume : Measure (ℝ × ℝ))) := by
    rw [map_shearE]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  have h2 := (shearE.measurableEmbedding.integrable_map_iff).1 h1
  exact h2

/-- The pairing of `E ∘ shear` with the shear test is half the pairing of `E` with the tensor test. -/
theorem integral_shear_tensor (E : ℝ × ℝ → ℂ) (t0 t1 : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, E (p.1 - p.2, p.1 + p.2) * ((t0 (p.1 - p.2) * t1 (p.1 + p.2) : ℝ) : ℂ)
      = (1 / 2 : ℝ) • ∫ q : ℝ × ℝ, E q * ((t0 q.1 * t1 q.2 : ℝ) : ℂ) :=
  integral_comp_shear (fun q : ℝ × ℝ => E q * ((t0 q.1 * t1 q.2 : ℝ) : ℂ))

end C4e14
end C4e14part

/-! ## C4M4h: q-plane form: pairing against the binomial kernel at shear points = (-1)^k (1/2) × tensor pairing of E. -/
section C4M4h
namespace C4M4h
open C4M4b2 C4M4d C4M4e C4M4f C4M4g

theorem ibp_tensor_pairing (k : ℕ) {G : ℝ → ℕ → ℂ → ℂ} (y : ℝ)
    (hG : ∀ a : ℝ, ∀ j < k, ∀ u : ℝ,
      HasDerivAt (G a j) (G a (j+1) ((u : ℂ) + (y : ℂ) * I)) ((u : ℂ) + (y : ℂ) * I))
    (hc : ∀ a : ℝ, ∀ j ≤ k, Continuous (fun u : ℝ => G a j ((u : ℂ) + (y : ℂ) * I)))
    {t0 t1 : ℝ → ℝ} (h0 : ContDiff ℝ ∞ t0) (h1 : ContDiff ℝ ∞ t1)
    (hs1 : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0)
    (hI0 : Integrable (fun p : ℝ × ℝ => G p.1 0 ((p.2 : ℂ) + (y : ℂ) * I) *
        ((∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)
          * iteratedDeriv (k - j) t0 (p.1 - p.2) * iteratedDeriv j t1 (p.1 + p.2) : ℝ) : ℂ)))
    (hIk : Integrable (fun p : ℝ × ℝ => G p.1 k ((p.2 : ℂ) + (y : ℂ) * I) *
        ((t0 (p.1 - p.2) * t1 (p.1 + p.2) : ℝ) : ℂ)))
    (E : ℝ × ℝ → ℂ) (hE : ∀ a u : ℝ, E (a - u, a + u) = G a k ((u : ℂ) + (y : ℂ) * I)) :
    ∫ p : ℝ × ℝ, G p.1 0 ((p.2 : ℂ) + (y : ℂ) * I) *
        ((∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)
          * iteratedDeriv (k - j) t0 (p.1 - p.2) * iteratedDeriv j t1 (p.1 + p.2) : ℝ) : ℂ)
      = (-1 : ℂ) ^ k * ((1 / 2 : ℝ) • ∫ q : ℝ × ℝ, E q * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) := by
  rw [ibp_shear_plane k y hG hc h0 h1 hs1 hI0 hIk, ← C4e14.integral_shear_tensor E t0 t1]
  congr 1
  congr 1
  funext p
  rw [hE p.1 p.2]

end C4M4h
end C4M4h

/-! ## C4M4i (Session 153): the honest derivative-test limit. If G a k = c · f a on Im > 0 (e.g. G = F - I^L H, c = I^L),
  then the pairing of G a 0 at height y against ∂_u^k of the shear test u ↦ t0(a-u) t1(a+u) tends to 0 as y → 0+.
  (This is NOT the tensor-pairing limit for G itself; see Session 152 notes.) -/
section C4M4i
namespace C4M4i
open C4M4b2 C4M4d C4M4e C4M4f C4M4g C4M4h

theorem ibp_limit (k : ℕ) {G : ℝ → ℕ → ℂ → ℂ} {f : ℝ → ℂ → ℂ} (c : ℂ)
    (hGk : ∀ a : ℝ, ∀ w : ℂ, 0 < w.im → G a k w = c * f a w)
    (hlim : ∀ t0 t1 : ℝ → ℝ, ContDiff ℝ ∞ t0 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t0 x = 0) →
      ContDiff ℝ ∞ t1 → (∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0) →
      Tendsto (fun y : ℝ => ∫ q : ℝ × ℝ, f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I)
        * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0))
    (hG : ∀ y : ℝ, 0 < y → ∀ a : ℝ, ∀ j < k, ∀ u : ℝ,
      HasDerivAt (G a j) (G a (j+1) ((u : ℂ) + (y : ℂ) * I)) ((u : ℂ) + (y : ℂ) * I))
    (hc : ∀ y : ℝ, 0 < y → ∀ a : ℝ, ∀ j ≤ k, Continuous (fun u : ℝ => G a j ((u : ℂ) + (y : ℂ) * I)))
    {t0 t1 : ℝ → ℝ} (h0 : ContDiff ℝ ∞ t0) (hs0 : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t0 x = 0)
    (h1 : ContDiff ℝ ∞ t1) (hs1 : ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → t1 x = 0)
    (hI0 : ∀ y : ℝ, 0 < y → Integrable (fun p : ℝ × ℝ => G p.1 0 ((p.2 : ℂ) + (y : ℂ) * I) *
        ((iteratedDeriv k (fun u => t0 (p.1 - u) * t1 (p.1 + u)) p.2 : ℝ) : ℂ)))
    (hIk : ∀ y : ℝ, 0 < y → Integrable (fun p : ℝ × ℝ => G p.1 k ((p.2 : ℂ) + (y : ℂ) * I) *
        ((t0 (p.1 - p.2) * t1 (p.1 + p.2) : ℝ) : ℂ))) :
    Tendsto (fun y : ℝ => ∫ p : ℝ × ℝ, G p.1 0 ((p.2 : ℂ) + (y : ℂ) * I) *
        ((iteratedDeriv k (fun u => t0 (p.1 - u) * t1 (p.1 + u)) p.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have hl := (hlim t0 t1 h0 hs0 h1 hs1).const_mul ((-1 : ℂ) ^ k * ((1 / 2 : ℝ) : ℂ) * c)
  rw [mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : (0 : ℝ) < y := hy
  have hker : ∀ p : ℝ × ℝ, iteratedDeriv k (fun u => t0 (p.1 - u) * t1 (p.1 + u)) p.2 =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)
        * iteratedDeriv (k - j) t0 (p.1 - p.2) * iteratedDeriv j t1 (p.1 + p.2) := fun p => by
    rw [C4M4e.iteratedDeriv_shear_tensor h0 h1 p.1 k]
  have hI0' := hI0 y hy'
  simp_rw [hker] at hI0' ⊢
  rw [ibp_tensor_pairing k y (hG y hy') (hc y hy') h0 h1 hs1 hI0' (hIk y hy')
    (fun q => c * f ((q.1 + q.2) / 2) ((((q.2 - q.1) / 2 : ℝ) : ℂ) + y * I))]
  · rw [Complex.real_smul]
    simp only [mul_assoc]
    rw [integral_const_mul]
    all_goals ring
  · intro a u
    have him : 0 < ((u : ℂ) + (y : ℂ) * I).im := by simpa using hy'
    rw [hGk a _ him]
    have e1 : ((a - u) + (a + u)) / 2 = a := by ring
    have e2 : ((a + u) - (a - u)) / 2 = u := by ring
    simp only [e1, e2]

end C4M4i
end C4M4i

#print axioms C4M4i.ibp_limit
