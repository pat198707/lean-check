import Mathlib

/-!
# Tangent sections and the real derivative identity in Polygons and gravitons

Source: https://mathoverflow.net/questions/241744

The construction and real-locus constraint are also described on pp. 24–27 of
https://diposit.ub.edu/server/api/core/bitstreams/fc1d2aab-bde1-411c-9cc7-03c6a51fd176/content.

In the polynomial chart of Hitchin's construction, put
`z(u) = a*u² + 2*b*u + c` and `f = x*y - ∏ᵢ (z - pᵢ)`.
Here the fixed `pᵢ` have degree at most two. A section of the hypersurface
has `f = 0`. Use the coordinate chart where `x` and `y` have degree `k`
and are coprime. This includes the case where the quadratics `z - pᵢ`
have simple, pairwise disjoint root sets.

The tangent tuple `(a', b', c', A')` determines a unique kernel section
`(x', y', z')` in the polynomial model of `Hᵏ ⊕ Hᵏ ⊕ H²`.
Its quadratic component is `a'*u² + 2*b'*u + c'`, and the coefficient
of `uᵏ` in `x'` is `A'`, the variation in the leading coefficient of `x`.
The kernel equation is
`y*x' + x*y' = ∑ᵢ z' * ∏ⱼ₍ⱼ≠ᵢ₎ (z - pⱼ)`.
These are the ambient components of a section of the normal bundle along
the smooth section. An identification of that bundle with `H ⊕ H` gives
another representation of the same section when such a splitting is given.

On the real locus, `c = -conj a`, `b` is real, and the fixed centers
have coordinates `(aᵢ, bᵢ, -conj aᵢ)`. On the chart `a ≠ aᵢ`, set
`Δᵢ = √((b-bᵢ)² + |a-aᵢ|²)`, `αᵢ = (Δᵢ - (b-bᵢ))/(a-aᵢ)`,
`γ = ∑ᵢ 1/Δᵢ`, and `δ = ∑ᵢ αᵢ/Δᵢ`.
Along a differentiable real-parameter path with
`|A|² = ∏ᵢ ((b-bᵢ) + Δᵢ)` near the point of differentiation,
`Re(2*A'/A) = ∑ᵢ (b' + Δᵢ')/((b-bᵢ) + Δᵢ) = γ*b' + Re(δ*a')`.
-/

namespace OMA.S_mo_241744

open scoped BigOperators
open Polynomial

noncomputable def quadratic (a b c : ℂ) : Polynomial ℂ :=
  C a * X ^ 2 + C (2 * b) * X + C c

/-- The derivative in the `z` direction of the product in the section equation. -/
noncomputable def productVariation {k : ℕ} (p : Fin k → Polynomial ℂ)
    (z dz : Polynomial ℂ) : Polynomial ℂ :=
  ∑ i : Fin k, ∏ j : Fin k, if j = i then dz else z - p j

noncomputable def delta (a a₀ : ℂ) (b b₀ : ℝ) : ℝ :=
  Real.sqrt ((b - b₀) ^ 2 + Complex.normSq (a - a₀))

noncomputable def gamma {k : ℕ} (a₀ : Fin k → ℂ) (b₀ : Fin k → ℝ)
    (a : ℂ) (b : ℝ) : ℝ :=
  ∑ i : Fin k, 1 / delta a (a₀ i) b (b₀ i)

noncomputable def deltaCoefficient {k : ℕ} (a₀ : Fin k → ℂ) (b₀ : Fin k → ℝ)
    (a : ℂ) (b : ℝ) : ℂ :=
  ∑ i : Fin k, (↑((delta a (a₀ i) b (b₀ i) - (b - b₀ i)) /
    delta a (a₀ i) b (b₀ i)) : ℂ) / (a - a₀ i)

theorem main :
    (∀ (k : ℕ) (hk : 0 < k) (p : Fin k → Polynomial ℂ)
      (a b c : ℂ) (x y : Polynomial ℂ),
      (∀ i, (p i).natDegree ≤ 2) →
      x.natDegree = k → y.natDegree = k → IsCoprime x y →
      x * y = ∏ i : Fin k, (quadratic a b c - p i) →
      ∀ da db dc dA : ℂ,
        ∃! dxy : Polynomial ℂ × Polynomial ℂ,
          dxy.1.natDegree ≤ k ∧ dxy.2.natDegree ≤ k ∧
          dxy.1.coeff k = dA ∧
          y * dxy.1 + x * dxy.2 =
            productVariation p (quadratic a b c) (quadratic da db dc)) ∧
    (∀ (k : ℕ) (a₀ : Fin k → ℂ) (b₀ : Fin k → ℝ)
      (a A : ℝ → ℂ) (b : ℝ → ℝ) (t : ℝ) (da dA : ℂ) (db : ℝ),
      HasDerivAt a da t → HasDerivAt A dA t → HasDerivAt b db t →
      (∀ i, a t ≠ a₀ i) →
      (∀ᶠ s in nhds t, Complex.normSq (A s) =
        ∏ i : Fin k, (b s - b₀ i + delta (a s) (a₀ i) (b s) (b₀ i))) →
      let sum := ∑ i : Fin k,
        (db + deriv (fun s => delta (a s) (a₀ i) (b s) (b₀ i)) t) /
          (b t - b₀ i + delta (a t) (a₀ i) (b t) (b₀ i))
      (2 * dA / A t).re = sum ∧
        sum = gamma a₀ b₀ (a t) (b t) * db + (deltaCoefficient a₀ b₀ (a t) (b t) * da).re) := by
  sorry

end OMA.S_mo_241744


-- Problem: mo-241744: Tangent sections and the real derivative identity in Polygons and gravitons
-- Upstream: formal-conjectures statements/mo-241744.lean:0 (declaration OMA.S_mo_241744.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: part 1 is the Bezout identity with degree control: solutions differ by a multiple of (x, -y), and
-- the leading coefficient fixes the multiple. Part 2 is the logarithmic derivative of the product formula
-- for |A|^2 together with the chain rule for the square root.

open scoped BigOperators
open Polynomial
open OMA.S_mo_241744

namespace OMA.Sol_S_mo_241744

theorem productVariation_natDegree {k : ℕ} (p : Fin k → Polynomial ℂ) (z dz : Polynomial ℂ)
    (hp : ∀ i, (p i).natDegree ≤ 2) (hz : z.natDegree ≤ 2) (hdz : dz.natDegree ≤ 2) :
    (productVariation p z dz).natDegree ≤ 2 * k := by
  unfold productVariation
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_prod_le _ _).trans ?_
  have h : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      (if j = i then dz else z - p j).natDegree ≤ 2 := by
    intro j _
    split_ifs
    · exact hdz
    · exact (natDegree_sub_le_of_le hz (hp j)).trans (by simp)
  refine (Finset.sum_le_sum h).trans ?_
  simp [mul_comm]

theorem section_exists_unique (k : ℕ) (hk : 0 < k) (x y R : Polynomial ℂ)
    (hx : x.natDegree = k) (hy : y.natDegree = k) (hxy : IsCoprime x y)
    (hR : R.natDegree ≤ 2 * k) (dA : ℂ) :
    ∃! dxy : Polynomial ℂ × Polynomial ℂ,
      dxy.1.natDegree ≤ k ∧ dxy.2.natDegree ≤ k ∧ dxy.1.coeff k = dA ∧
      y * dxy.1 + x * dxy.2 = R := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hx
    omega
  have hlc : x.coeff k ≠ 0 := by
    rw [← hx]
    exact leadingCoeff_ne_zero.mpr hx0
  obtain ⟨u, v, huv⟩ := id hxy
  have hdm : x * (R * v / x) + R * v % x = R * v := EuclideanDomain.div_add_mod _ _
  have hr : (R * v % x).natDegree < k := by
    have h := natDegree_mod_lt (R * v) (q := x) (by omega)
    omega
  generalize R * v % x = r at hdm hr
  generalize R * v / x = q at hdm
  have hdx : (r + C (dA / x.coeff k) * x).natDegree ≤ k := by
    refine (natDegree_add_le_of_le hr.le ((natDegree_C_mul_le _ _).trans hx.le)).trans ?_
    simp
  have heq : y * (r + C (dA / x.coeff k) * x) + x * (R * u + y * q - y * C (dA / x.coeff k)) = R := by
    linear_combination y * hdm + R * huv
  refine ⟨(r + C (dA / x.coeff k) * x, R * u + y * q - y * C (dA / x.coeff k)), ⟨hdx, ?_, ?_, heq⟩, ?_⟩
  · generalize hw : R * u + y * q - y * C (dA / x.coeff k) = w at heq
    change w.natDegree ≤ k
    by_cases hw0 : w = 0
    · rw [hw0, natDegree_zero]
      exact Nat.zero_le _
    · have h1 : x * w = R - y * (r + C (dA / x.coeff k) * x) := by
        linear_combination heq
      have h2 : (x * w).natDegree ≤ 2 * k := by
        rw [h1]
        refine (natDegree_sub_le_of_le hR (natDegree_mul_le_of_le hy.le hdx)).trans ?_
        exact max_le le_rfl (by omega)
      rw [natDegree_mul hx0 hw0, hx] at h2
      omega
  · change (r + C (dA / x.coeff k) * x).coeff k = dA
    rw [coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hr, zero_add,
      div_mul_cancel₀ _ hlc]
  · rintro ⟨s, w⟩ ⟨hs, _, hsA, hsw⟩
    change s.natDegree ≤ k at hs
    change s.coeff k = dA at hsA
    change y * s + x * w = R at hsw
    have hcoeff : (r + C (dA / x.coeff k) * x).coeff k = dA := by
      rw [coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hr, zero_add,
        div_mul_cancel₀ _ hlc]
    generalize r + C (dA / x.coeff k) * x = s' at heq hdx hcoeff ⊢
    generalize R * u + y * q - y * C (dA / x.coeff k) = w' at heq ⊢
    have hdvd : x ∣ y * (s - s') := ⟨w' - w, by linear_combination hsw - heq⟩
    have hdvd' : x ∣ s - s' := hxy.dvd_of_dvd_mul_left hdvd
    have hs0 : s - s' = 0 := by
      by_contra hne
      have h1 := natDegree_le_of_dvd hdvd' hne
      have h2 : (s - s').natDegree ≤ k := (natDegree_sub_le_of_le hs hdx).trans (by simp)
      have h3 : (s - s').natDegree = k := by omega
      apply hne
      rw [← leadingCoeff_eq_zero, leadingCoeff, h3, coeff_sub, hsA, hcoeff, sub_self]
    have hss : s = s' := sub_eq_zero.mp hs0
    subst hss
    have hw : x * (w - w') = 0 := by linear_combination hsw - heq
    have hww : w = w' := sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left hx0)
    rw [hww]

theorem hasDerivAt_normSq {f : ℝ → ℂ} {df : ℂ} {t : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s => Complex.normSq (f s))
      (2 * ((f t).re * df.re + (f t).im * df.im)) t := by
  have h1 : HasDerivAt (fun s => (f s).re) df.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have h2 : HasDerivAt (fun s => (f s).im) df.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have h3 := (h1.fun_mul h1).fun_add (h2.fun_mul h2)
  simp only [Complex.normSq_apply]
  refine h3.congr_deriv ?_
  ring

theorem radicand_pos (a a₀ : ℂ) (b b₀ : ℝ) (h : a ≠ a₀) :
    0 < (b - b₀) ^ 2 + Complex.normSq (a - a₀) :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (Complex.normSq_pos.mpr (sub_ne_zero.mpr h))

theorem hasDerivAt_delta {a : ℝ → ℂ} {b : ℝ → ℝ} {da : ℂ} {db t : ℝ} (a₀ : ℂ) (b₀ : ℝ)
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (h : a t ≠ a₀) :
    HasDerivAt (fun s => delta (a s) a₀ (b s) b₀)
      (((b t - b₀) * db + ((a t - a₀).re * da.re + (a t - a₀).im * da.im)) /
        delta (a t) a₀ (b t) b₀) t := by
  have h1 := hasDerivAt_normSq (ha.sub_const a₀)
  have h2 := (hb.sub_const b₀).fun_pow 2
  have h3 := (h2.fun_add h1).sqrt (radicand_pos (a t) a₀ (b t) b₀ h).ne'
  have hpos : 0 < Real.sqrt ((b t - b₀) ^ 2 + Complex.normSq (a t - a₀)) :=
    Real.sqrt_pos.mpr (radicand_pos (a t) a₀ (b t) b₀ h)
  unfold delta
  refine h3.congr_deriv ?_
  field_simp
  push_cast
  ring

theorem delta_facts (a a₀ : ℂ) (b b₀ : ℝ) (h : a ≠ a₀) :
    0 < delta a a₀ b b₀ ∧ 0 < delta a a₀ b b₀ + (b - b₀) ∧ 0 < delta a a₀ b b₀ - (b - b₀) ∧
      Complex.normSq (a - a₀) =
        (delta a a₀ b b₀ - (b - b₀)) * (delta a a₀ b b₀ + (b - b₀)) := by
  have h0 := radicand_pos a a₀ b b₀ h
  have hn : 0 < Complex.normSq (a - a₀) := Complex.normSq_pos.mpr (sub_ne_zero.mpr h)
  have hpos : 0 < delta a a₀ b b₀ := Real.sqrt_pos.mpr h0
  have hsq : delta a a₀ b b₀ ^ 2 = (b - b₀) ^ 2 + Complex.normSq (a - a₀) := Real.sq_sqrt h0.le
  have habs : |b - b₀| < delta a a₀ b b₀ := by
    apply abs_lt_of_sq_lt_sq _ hpos.le
    rw [hsq]
    linarith
  obtain ⟨h1, h2⟩ := abs_lt.mp habs
  refine ⟨hpos, by linarith, by linarith, ?_⟩
  linear_combination -hsq

theorem re_div_mul (c : ℝ) (w z : ℂ) :
    ((c : ℂ) / w * z).re = c * (w.re * z.re + w.im * z.im) / Complex.normSq w := by
  rw [Complex.mul_re, Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem term_eq (a a₀ da : ℂ) (b b₀ db : ℝ) (h : a ≠ a₀) :
    (db + ((b - b₀) * db + ((a - a₀).re * da.re + (a - a₀).im * da.im)) / delta a a₀ b b₀) /
        (b - b₀ + delta a a₀ b b₀) =
      1 / delta a a₀ b b₀ * db +
        ((((delta a a₀ b b₀ - (b - b₀)) / delta a a₀ b b₀ : ℝ) : ℂ) / (a - a₀) * da).re := by
  obtain ⟨h1, h2, h3, h4⟩ := delta_facts a a₀ b b₀ h
  rw [re_div_mul, h4]
  generalize (a - a₀).re * da.re + (a - a₀).im * da.im = T
  generalize delta a a₀ b b₀ = D at h1 h2 h3
  generalize b - b₀ = β at h2 h3
  have h2' : β + D ≠ 0 := by linarith
  have h2'' : D + β ≠ 0 := by linarith
  have h3' : D - β ≠ 0 := h3.ne'
  have h1' : D ≠ 0 := h1.ne'
  rw [add_comm β D]
  field_simp
  ring

theorem main_aux :
    (∀ (k : ℕ) (hk : 0 < k) (p : Fin k → Polynomial ℂ)
      (a b c : ℂ) (x y : Polynomial ℂ),
      (∀ i, (p i).natDegree ≤ 2) →
      x.natDegree = k → y.natDegree = k → IsCoprime x y →
      x * y = ∏ i : Fin k, (quadratic a b c - p i) →
      ∀ da db dc dA : ℂ,
        ∃! dxy : Polynomial ℂ × Polynomial ℂ,
          dxy.1.natDegree ≤ k ∧ dxy.2.natDegree ≤ k ∧
          dxy.1.coeff k = dA ∧
          y * dxy.1 + x * dxy.2 =
            productVariation p (quadratic a b c) (quadratic da db dc)) ∧
    (∀ (k : ℕ) (a₀ : Fin k → ℂ) (b₀ : Fin k → ℝ)
      (a A : ℝ → ℂ) (b : ℝ → ℝ) (t : ℝ) (da dA : ℂ) (db : ℝ),
      HasDerivAt a da t → HasDerivAt A dA t → HasDerivAt b db t →
      (∀ i, a t ≠ a₀ i) →
      (∀ᶠ s in nhds t, Complex.normSq (A s) =
        ∏ i : Fin k, (b s - b₀ i + delta (a s) (a₀ i) (b s) (b₀ i))) →
      let sum := ∑ i : Fin k,
        (db + deriv (fun s => delta (a s) (a₀ i) (b s) (b₀ i)) t) /
          (b t - b₀ i + delta (a t) (a₀ i) (b t) (b₀ i))
      (2 * dA / A t).re = sum ∧
        sum = gamma a₀ b₀ (a t) (b t) * db + (deltaCoefficient a₀ b₀ (a t) (b t) * da).re) := by
  refine ⟨?_, ?_⟩
  · intro k hk p a b c x y hp hx hy hxy _ da db dc dA
    exact section_exists_unique k hk x y _ hx hy hxy
      (productVariation_natDegree p _ _ hp natDegree_quadratic_le natDegree_quadratic_le) dA
  · intro k a₀ b₀ a A b t da dA db ha hA hb hne hev
    have hd := fun i => hasDerivAt_delta (a₀ i) (b₀ i) ha hb (hne i)
    have hf : ∀ i, HasDerivAt (fun s => b s - b₀ i + delta (a s) (a₀ i) (b s) (b₀ i))
        (db + deriv (fun s => delta (a s) (a₀ i) (b s) (b₀ i)) t) t := by
      intro i
      rw [(hd i).deriv]
      exact (hb.sub_const (b₀ i)).fun_add (hd i)
    have hpos : ∀ i, 0 < b t - b₀ i + delta (a t) (a₀ i) (b t) (b₀ i) := by
      intro i
      have h := (delta_facts (a t) (a₀ i) (b t) (b₀ i) (hne i)).2.1
      linarith
    refine ⟨?_, ?_⟩
    · have h1 := logDeriv_prod (s := Finset.univ)
        (f := fun i s => b s - b₀ i + delta (a s) (a₀ i) (b s) (b₀ i)) (x := t)
        (fun i _ => (hpos i).ne') (fun i _ => (hf i).differentiableAt)
      have h2 : logDeriv (fun s => ∏ i, (b s - b₀ i + delta (a s) (a₀ i) (b s) (b₀ i))) t =
          (2 * ((A t).re * dA.re + (A t).im * dA.im)) / Complex.normSq (A t) := by
        rw [logDeriv_apply, ← Filter.EventuallyEq.deriv_eq hev, ← hev.self_of_nhds,
          (hasDerivAt_normSq hA).deriv]
      have h3 : (2 * dA / A t).re =
          (2 * ((A t).re * dA.re + (A t).im * dA.im)) / Complex.normSq (A t) := by
        have h := re_div_mul 2 (A t) dA
        rw [← h]
        congr 1
        push_cast
        ring
      rw [h3, ← h2]
      refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [logDeriv_apply, (hf i).deriv]
    · unfold gamma deltaCoefficient
      rw [Finset.sum_mul, Finset.sum_mul, Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hd i).deriv]
      exact term_eq (a t) (a₀ i) da (b t) (b₀ i) db (hne i)

end OMA.Sol_S_mo_241744

theorem OMA.solution : type_of% @OMA.S_mo_241744.main := OMA.Sol_S_mo_241744.main_aux

#print axioms OMA.solution
