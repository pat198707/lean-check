import Mathlib
/-! B3b+ step lemma, part 1 (Session 52, 6 Dec 2026). Pure Mathlib.
Vertical FTC for a primitive on the rectangle `Ioo A B ×ℂ Ioo 0 c`, the `y^(-α)` bound on the vertical
integral, the explicit rpow integral bounds for α > 1 and α < 1, and integrability of the vertical slice
down to `Im = 0` when α < 1 (the source of continuity up to the edge). Uniformity in `x` NOT here yet. -/
open Complex Set MeasureTheory intervalIntegral

namespace B3bplus

lemma mem_rect {A B c x t : ℝ} (hx : x ∈ Ioo A B) (ht : t ∈ Ioo 0 c) :
    (x : ℂ) + t * I ∈ Ioo A B ×ℂ Ioo 0 c := by
  rw [mem_reProdIm]; simpa using And.intro hx ht

/-- Vertical FTC: `G(x+iy) = G(x+ic') - i ∫_y^{c'} g(x+it) dt` for a primitive `G` of `g`. -/
theorem vertical_ftc {A B c x y c' : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hx : x ∈ Ioo A B) (hy : y ∈ Ioo 0 c) (hc' : c' ∈ Ioo 0 c) :
    G (x + y * I) = G (x + c' * I) - I * ∫ t in y..c', g (x + t * I) := by
  have hsub : uIcc y c' ⊆ Ioo 0 c := ordConnected_Ioo.uIcc_subset hy hc'
  have hderiv : ∀ t ∈ uIcc y c',
      HasDerivAt (fun s : ℝ => G (x + s * I)) (g (x + t * I) * I) t := by
    intro t ht
    have h1 : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (x : ℂ)
    have h2 := (hG _ (mem_rect hx (hsub ht))).comp (t : ℂ) h1
    exact h2.comp_ofReal
  have hint : IntervalIntegrable (fun t : ℝ => g (x + t * I) * I) volume y c' := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ continuousOn_const
    exact hgc.comp (by fun_prop) (fun t ht => mem_rect hx (hsub ht))
  have key := integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_mul_const] at key
  linear_combination key

/-- The vertical integral is bounded by `K ∫_y^{c'} t^(-α)`. -/
theorem norm_vertical_integral_le {x y c' α K : ℝ} {g : ℂ → ℂ} (hy0 : 0 < y) (hyc : y ≤ c')
    (hb : ∀ t ∈ Icc y c', ‖g (x + t * I)‖ ≤ K * t ^ (-α)) :
    ‖∫ t in y..c', g (x + t * I)‖ ≤ K * ∫ t in y..c', t ^ (-α) := by
  rw [← intervalIntegral.integral_const_mul]
  refine norm_integral_le_of_norm_le hyc (Filter.Eventually.of_forall fun t ht => ?_) ?_
  · exact hb t ⟨le_of_lt ht.1, ht.2⟩
  · apply IntervalIntegrable.const_mul
    apply intervalIntegral.intervalIntegrable_rpow
    right
    intro h0
    rw [uIcc_of_le hyc] at h0
    exact absurd h0.1 (not_le.mpr hy0)

/-- α > 1: `∫_y^{c'} t^(-α) ≤ y^(1-α)/(α-1)` (the exponent drops by one). -/
theorem integral_rpow_le_of_one_lt {y c' α : ℝ} (hy0 : 0 < y) (hyc : y ≤ c') (hα : 1 < α) :
    ∫ t in y..c', t ^ (-α) ≤ y ^ (1 - α) / (α - 1) := by
  have h0 : (0 : ℝ) ∉ uIcc y c' := by
    rw [uIcc_of_le hyc]; intro h; exact absurd h.1 (not_le.mpr hy0)
  rw [integral_rpow (Or.inr ⟨ne_of_lt (by linarith), h0⟩)]
  have hc0 : 0 < c' := lt_of_lt_of_le hy0 hyc
  have e1 : -α + 1 = -(α - 1) := by ring
  have e2 : 1 - α = -(α - 1) := by ring
  rw [e1, e2]
  have hpos : 0 ≤ c' ^ (-(α - 1)) := Real.rpow_nonneg hc0.le _
  have hd : 0 < α - 1 := by linarith
  rw [div_neg, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

/-- α < 1: `∫_y^{c'} t^(-α) ≤ c'^(1-α)/(1-α)` uniformly in `y > 0`. -/
theorem integral_rpow_le_of_lt_one {y c' α : ℝ} (hy0 : 0 < y) (hyc : y ≤ c') (hα : α < 1) :
    ∫ t in y..c', t ^ (-α) ≤ c' ^ (1 - α) / (1 - α) := by
  have h0 : (0 : ℝ) ∉ uIcc y c' := by
    rw [uIcc_of_le hyc]; intro h; exact absurd h.1 (not_le.mpr hy0)
  rw [integral_rpow (Or.inl (by linarith))]
  have e1 : -α + 1 = 1 - α := by ring
  rw [e1]
  have hd : 0 < 1 - α := by linarith
  have hy : 0 ≤ y ^ (1 - α) := Real.rpow_nonneg hy0.le _
  exact div_le_div_of_nonneg_right (by linarith) hd.le

/-- α < 1: the vertical slice is integrable on `(0, c')`, so `y ↦ ∫_y^{c'}` extends to `y = 0`. -/
theorem integrableOn_slice {A B c x c' α K : ℝ} {g : ℂ → ℂ}
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c)) (hx : x ∈ Ioo A B) (hc' : c' ∈ Ioo 0 c)
    (hα : α < 1) (hb : ∀ t ∈ Ioo 0 c', ‖g (x + t * I)‖ ≤ K * t ^ (-α)) :
    IntegrableOn (fun t : ℝ => g (x + t * I)) (Ioo 0 c') := by
  have hsub : Ioo 0 c' ⊆ Ioo 0 c := Ioo_subset_Ioo_right hc'.2.le
  have hmeas : AEStronglyMeasurable (fun t : ℝ => g (x + t * I)) (volume.restrict (Ioo 0 c')) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    exact hgc.comp (by fun_prop) (fun t ht => mem_rect hx (hsub ht))
  have hdom : IntegrableOn (fun t : ℝ => K * t ^ (-α)) (Ioo 0 c') :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hc'.1).2 (by linarith)).const_mul K
  refine hdom.mono' hmeas ?_
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hb)

/-- **Step lemma, α > 1**: a primitive of a `y^(-α)`-bounded function is `y^(-(α-1))`-bounded,
uniformly on `Icc A' B' × (0, c']` (A < A', B' < B, c' < c). -/
theorem step_bound {A B c A' B' c' α K : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hα : 1 < α) (hK : 0 ≤ K)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∃ K', 0 ≤ K' ∧ ∀ x ∈ Icc A' B', ∀ y ∈ Ioc 0 c', ‖G (x + y * I)‖ ≤ K' * y ^ (-(α - 1)) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn (fun x : ℝ => G (x + c' * I)) (Icc A' B') := by
    intro x hx
    have := (hG _ (mem_rect (hxR x hx) hc')).continuousAt
    exact ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (g := G) (f := fun x : ℝ => (x : ℂ) + c' * I) this (by fun_prop))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set C' := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hd : 0 < α - 1 := by linarith
  refine ⟨C' * c' ^ (α - 1) + K / (α - 1),
    add_nonneg (mul_nonneg hC'0 (Real.rpow_nonneg hc'.1.le _)) (div_nonneg hK hd.le), fun x hx y hy => ?_⟩
  have hy' : y ∈ Ioo 0 c := ⟨hy.1, lt_of_le_of_lt hy.2 hc'.2⟩
  set P := y ^ (-(α - 1)) with hPdef
  have hP1 : 1 ≤ c' ^ (α - 1) * P := by
    have h1 : c' ^ (-(α - 1)) ≤ P := Real.rpow_le_rpow_of_nonpos hy.1 hy.2 (by linarith)
    have h2 : c' ^ (α - 1) * c' ^ (-(α - 1)) = 1 := by
      rw [Real.rpow_neg hc'.1.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc'.1 _).ne']
    calc (1 : ℝ) = c' ^ (α - 1) * c' ^ (-(α - 1)) := h2.symm
      _ ≤ c' ^ (α - 1) * P := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc'.1.le _)
  have hftc := vertical_ftc hG hgc (hxR x hx) hy' hc'
  have hint : ‖∫ t in y..c', g (x + t * I)‖ ≤ K * ∫ t in y..c', t ^ (-α) := by
    apply norm_vertical_integral_le hy.1 hy.2
    intro t ht
    have ht' : t ∈ Ioo 0 c := ⟨lt_of_lt_of_le hy.1 ht.1, lt_of_le_of_lt ht.2 hc'.2⟩
    simpa using hb _ (mem_rect (hxR x hx) ht')
  have hrp : ∫ t in y..c', t ^ (-α) ≤ P / (α - 1) := by
    have := integral_rpow_le_of_one_lt hy.1 hy.2 hα
    rwa [show (1 : ℝ) - α = -(α - 1) by ring] at this
  have hGc : ‖G (x + c' * I)‖ ≤ C' := (hC x hx).trans (le_max_left _ _)
  rw [hftc]
  calc ‖G (x + c' * I) - I * ∫ t in y..c', g (x + t * I)‖
      ≤ ‖G (x + c' * I)‖ + ‖I * ∫ t in y..c', g (x + t * I)‖ := norm_sub_le _ _
    _ = ‖G (x + c' * I)‖ + ‖∫ t in y..c', g (x + t * I)‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ C' + K * (P / (α - 1)) := add_le_add hGc (hint.trans (mul_le_mul_of_nonneg_left hrp hK))
    _ ≤ C' * (c' ^ (α - 1) * P) + K * (P / (α - 1)) := by
        gcongr; exact le_mul_of_one_le_right hC'0 hP1
    _ = (C' * c' ^ (α - 1) + K / (α - 1)) * P := by ring

end B3bplus

#print axioms B3bplus.vertical_ftc
#print axioms B3bplus.norm_vertical_integral_le
#print axioms B3bplus.integral_rpow_le_of_one_lt
#print axioms B3bplus.integral_rpow_le_of_lt_one
#print axioms B3bplus.integrableOn_slice
#print axioms B3bplus.step_bound
