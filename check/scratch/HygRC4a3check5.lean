import Mathlib
/-! # C4a part 3: step bound with a constant linear in the edge constant (camp 3, pure Mathlib)

For a primitive `G` of `g` on `Ioo A B ×ℂ Ioo 0 c` with `‖g z‖ ≤ K * (Im z)^(-α)` (α > 1) and `G` vanishing at
one base point `x₀ + c' i` on the top line, we get `‖G (x + y i)‖ ≤ K * Γ * y^(-(α-1))` on `Icc A' B' × (0, c']`,
where `Γ` depends only on the geometry `(A', B', c', α)` and NOT on `g`. Applied for each parameter `a` with an
edge constant `K a`, the bound for the primitive is `K a * Γ` with one common `Γ`: the uniformity in the
parameter is inherited from the hypothesis. The basic lemmas (vertical FTC, rpow integral bound) are copied from
the B3b+ file unchanged. The strip form `step_bound_strip` and the N-fold iteration `iterate_bound` (one
common base point, shrinking rectangles, exponent dropping by one per step) keep the constant linear in `K`. -/
open Complex Set MeasureTheory intervalIntegral

namespace C4a3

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

/-- Horizontal FTC bound on the top line: if `G (x₀ + c' i) = 0` then
`‖G (x + c' i)‖ ≤ K * c'^(-α) * |x - x₀|`. -/
theorem norm_top_le {A B c x₀ x c' α K : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hx₀ : x₀ ∈ Ioo A B) (hx : x ∈ Ioo A B) (hc' : c' ∈ Ioo 0 c)
    (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ‖G (x + c' * I)‖ ≤ K * c' ^ (-α) * |x - x₀| := by
  have hsub : uIcc x₀ x ⊆ Ioo A B := ordConnected_Ioo.uIcc_subset hx₀ hx
  have hderiv : ∀ s ∈ uIcc x₀ x,
      HasDerivAt (fun r : ℝ => G (r + c' * I)) (g (s + c' * I)) s := by
    intro s hs
    have h1 : HasDerivAt (fun w : ℂ => w + c' * I) 1 (s : ℂ) := by
      simpa using (hasDerivAt_id (s : ℂ)).add_const ((c' : ℂ) * I)
    have h2 := (hG _ (mem_rect (hsub hs) hc')).comp (s : ℂ) h1
    simpa using h2.comp_ofReal
  have hint : IntervalIntegrable (fun s : ℝ => g (s + c' * I)) volume x₀ x := by
    apply ContinuousOn.intervalIntegrable
    exact hgc.comp (by fun_prop) (fun s hs => mem_rect (hsub hs) hc')
  have key := integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hG0, sub_zero] at key
  rw [← key]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  have hs' : s ∈ uIcc x₀ x := uIoc_subset_uIcc hs
  simpa using hb _ (mem_rect (hsub hs') hc')

/-- **Step bound with explicit constant** (α > 1): given a bound `M` on the top line `Im = c'`, the primitive
satisfies `‖G (x + y i)‖ ≤ (M * c'^(α-1) + K/(α-1)) * y^(-(α-1))` on `Icc A' B' × (0, c']`. -/
theorem step_bound_explicit {A B c A' B' c' α K M : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hα : 1 < α) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α))
    (htop : ∀ x ∈ Icc A' B', ‖G (x + c' * I)‖ ≤ M) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Ioc 0 c',
      ‖G (x + y * I)‖ ≤ (M * c' ^ (α - 1) + K / (α - 1)) * y ^ (-(α - 1)) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  intro x hx y hy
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
  have hGc : ‖G (x + c' * I)‖ ≤ M := htop x hx
  rw [hftc]
  calc ‖G (x + c' * I) - I * ∫ t in y..c', g (x + t * I)‖
      ≤ ‖G (x + c' * I)‖ + ‖I * ∫ t in y..c', g (x + t * I)‖ := norm_sub_le _ _
    _ = ‖G (x + c' * I)‖ + ‖∫ t in y..c', g (x + t * I)‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ M + K * (P / (α - 1)) := add_le_add hGc (hint.trans (mul_le_mul_of_nonneg_left hrp hK))
    _ ≤ M * (c' ^ (α - 1) * P) + K * (P / (α - 1)) := by
        gcongr; exact le_mul_of_one_le_right hM hP1
    _ = (M * c' ^ (α - 1) + K / (α - 1)) * P := by ring

/-- The geometric constant `Γ = (B' - A') / c' + 1/(α - 1)`; it does not depend on `g`. -/
noncomputable def gam (A' B' c' α : ℝ) : ℝ := (B' - A') / c' + 1 / (α - 1)

/-- **Step bound linear in K** (α > 1): if the primitive vanishes at a base point `x₀ + c' i` with
`x₀ ∈ Icc A' B'`, then `‖G (x + y i)‖ ≤ K * gam A' B' c' α * y^(-(α-1))` on `Icc A' B' × (0, c']`. -/
theorem step_bound_linear {A B c A' B' c' α K x₀ : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hα : 1 < α) (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ Icc A' B') (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Ioc 0 c',
      ‖G (x + y * I)‖ ≤ K * gam A' B' c' α * y ^ (-(α - 1)) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set M := K * c' ^ (-α) * (B' - A') with hMdef
  have hAB' : 0 ≤ B' - A' := by linarith [hx₀.1, hx₀.2]
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hc'.1.le _)) hAB'
  have htop : ∀ x ∈ Icc A' B', ‖G (x + c' * I)‖ ≤ M := by
    intro x hx
    refine (norm_top_le hG hgc (hxR x₀ hx₀) (hxR x hx) hc' hG0 hb).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (Real.rpow_nonneg hc'.1.le _))
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx₀.1, hx₀.2]
  have h := step_bound_explicit hG hgc hA hB hc' hα hK hM hb htop
  intro x hx y hy
  refine (h x hx y hy).trans (le_of_eq ?_)
  have hce : c' ^ (-α) * c' ^ (α - 1) = c'⁻¹ := by
    rw [← Real.rpow_add hc'.1, show -α + (α - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  have hMc : M * c' ^ (α - 1) = K * ((B' - A') / c') := by
    rw [hMdef, show K * c' ^ (-α) * (B' - A') * c' ^ (α - 1) = K * (B' - A') * (c' ^ (-α) * c' ^ (α - 1)) by ring,
      hce]
    ring
  rw [hMc, gam]
  ring

/-- Above the base line (`c' ≤ y ≤ c₂ < c`): `‖G (x + y i)‖ ≤ K * c'^(-α) * ((B' - A') + (c₂ - c'))`. -/
theorem norm_upper_le {A B c A' B' c' c₂ α K x₀ : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hc₂ : c₂ < c) (hα : 1 < α) (hK : 0 ≤ K)
    (hx₀ : x₀ ∈ Icc A' B') (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Icc c' c₂,
      ‖G (x + y * I)‖ ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) := by
  have hxR : ∀ x ∈ Icc A' B', x ∈ Ioo A B := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  intro x hx y hy
  have hy' : y ∈ Ioo 0 c := ⟨lt_of_lt_of_le hc'.1 hy.1, lt_of_le_of_lt hy.2 hc₂⟩
  have hftc := vertical_ftc hG hgc (hxR x hx) hy' hc'
  have hKc : 0 ≤ K * c' ^ (-α) := mul_nonneg hK (Real.rpow_nonneg hc'.1.le _)
  have htop : ‖G (x + c' * I)‖ ≤ K * c' ^ (-α) * (B' - A') := by
    refine (norm_top_le hG hgc (hxR x₀ hx₀) (hxR x hx) hc' hG0 hb).trans ?_
    apply mul_le_mul_of_nonneg_left _ hKc
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx₀.1, hx₀.2]
  have hint : ‖∫ t in y..c', g (x + t * I)‖ ≤ K * c' ^ (-α) * |c' - y| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht1 : t ∈ uIcc y c' := uIoc_subset_uIcc ht
    rw [uIcc_of_ge hy.1] at ht1
    have ht' : t ∈ Ioo 0 c := ⟨lt_of_lt_of_le hc'.1 ht1.1, lt_of_le_of_lt (ht1.2.trans hy.2) hc₂⟩
    have h1 := hb _ (mem_rect (hxR x hx) ht')
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact Real.rpow_le_rpow_of_nonpos hc'.1 ht1.1 (by linarith)
  have hcy : |c' - y| ≤ c₂ - c' := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  rw [hftc]
  calc ‖G (x + c' * I) - I * ∫ t in y..c', g (x + t * I)‖
      ≤ ‖G (x + c' * I)‖ + ‖I * ∫ t in y..c', g (x + t * I)‖ := norm_sub_le _ _
    _ = ‖G (x + c' * I)‖ + ‖∫ t in y..c', g (x + t * I)‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ K * c' ^ (-α) * (B' - A') + K * c' ^ (-α) * (c₂ - c') :=
        add_le_add htop (hint.trans (mul_le_mul_of_nonneg_left hcy hKc))
    _ = K * c' ^ (-α) * ((B' - A') + (c₂ - c')) := by ring

/-- Geometric constant for the whole strip `(0, c₂]`. -/
noncomputable def gam2 (A' B' c' c₂ α : ℝ) : ℝ :=
  gam A' B' c' α + c' ^ (-α) * ((B' - A') + (c₂ - c')) * c₂ ^ (α - 1)

/-- **Step bound linear in K on the whole strip** (α > 1, base point `x₀ + c' i`, `c' ≤ c₂ < c`):
`‖G (x + y i)‖ ≤ K * gam2 A' B' c' c₂ α * y^(-(α-1))` for `x ∈ Icc A' B'`, `y ∈ (0, c₂]`. This is the form
that can be iterated with one fixed base point. -/
theorem step_bound_strip {A B c A' B' c' c₂ α K x₀ : ℝ} {G g : ℂ → ℂ}
    (hG : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, HasDerivAt G (g z) z)
    (hgc : ContinuousOn g (Ioo A B ×ℂ Ioo 0 c))
    (hA : A < A') (hB : B' < B) (hc' : c' ∈ Ioo 0 c) (hcc : c' ≤ c₂) (hc₂ : c₂ < c) (hα : 1 < α)
    (hK : 0 ≤ K) (hx₀ : x₀ ∈ Icc A' B') (hG0 : G (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo A B ×ℂ Ioo 0 c, ‖g z‖ ≤ K * z.im ^ (-α)) :
    ∀ x ∈ Icc A' B', ∀ y ∈ Ioc 0 c₂,
      ‖G (x + y * I)‖ ≤ K * gam2 A' B' c' c₂ α * y ^ (-(α - 1)) := by
  intro x hx y hy
  have hP : 0 ≤ y ^ (-(α - 1)) := Real.rpow_nonneg hy.1.le _
  have hAB' : 0 ≤ B' - A' := by linarith [hx₀.1, hx₀.2]
  have hE : 0 ≤ c' ^ (-α) * ((B' - A') + (c₂ - c')) * c₂ ^ (α - 1) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hc'.1.le _) (by linarith))
      (Real.rpow_nonneg (hc'.1.le.trans hcc) _)
  have hgam : 0 ≤ gam A' B' c' α := by
    unfold gam
    exact add_nonneg (div_nonneg hAB' hc'.1.le) (div_nonneg zero_le_one (by linarith))
  rcases le_or_gt y c' with hyc | hyc
  · refine (step_bound_linear hG hgc hA hB hc' hα hK hx₀ hG0 hb x hx y ⟨hy.1, hyc⟩).trans ?_
    unfold gam2
    apply mul_le_mul_of_nonneg_right _ hP
    apply mul_le_mul_of_nonneg_left _ hK
    linarith
  · have hu := norm_upper_le hG hgc hA hB hc' hc₂ hα hK hx₀ hG0 hb x hx y ⟨hyc.le, hy.2⟩
    have hc₂0 : 0 < c₂ := lt_of_lt_of_le hc'.1 hcc
    have hP1 : 1 ≤ c₂ ^ (α - 1) * y ^ (-(α - 1)) := by
      have h1 : c₂ ^ (-(α - 1)) ≤ y ^ (-(α - 1)) := Real.rpow_le_rpow_of_nonpos hy.1 hy.2 (by linarith)
      have h2 : c₂ ^ (α - 1) * c₂ ^ (-(α - 1)) = 1 := by
        rw [Real.rpow_neg hc₂0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc₂0 _).ne']
      calc (1 : ℝ) = c₂ ^ (α - 1) * c₂ ^ (-(α - 1)) := h2.symm
        _ ≤ c₂ ^ (α - 1) * y ^ (-(α - 1)) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc₂0.le _)
    have hQ : 0 ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) :=
      mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hc'.1.le _)) (by linarith)
    calc ‖G (x + y * I)‖ ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) := hu
      _ ≤ K * c' ^ (-α) * ((B' - A') + (c₂ - c')) * (c₂ ^ (α - 1) * y ^ (-(α - 1))) :=
          le_mul_of_one_le_right hQ hP1
      _ = K * (c' ^ (-α) * ((B' - A') + (c₂ - c')) * c₂ ^ (α - 1)) * y ^ (-(α - 1)) := by ring
      _ ≤ K * gam2 A' B' c' c₂ α * y ^ (-(α - 1)) := by
          unfold gam2
          apply mul_le_mul_of_nonneg_right _ hP
          apply mul_le_mul_of_nonneg_left _ hK
          linarith

lemma gam2_nonneg {A' B' c' c₂ α : ℝ} (hAB : A' ≤ B') (hc' : 0 < c') (hcc : c' ≤ c₂) (hα : 1 < α) :
    0 ≤ gam2 A' B' c' c₂ α := by
  unfold gam2 gam
  have h1 : 0 ≤ (B' - A') / c' := div_nonneg (by linarith) hc'.le
  have h2 : 0 ≤ 1 / (α - 1) := div_nonneg zero_le_one (by linarith)
  have h3 : 0 ≤ c' ^ (-α) * ((B' - A') + (c₂ - c')) * c₂ ^ (α - 1) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hc'.le _) (by linarith))
      (Real.rpow_nonneg (hc'.le.trans hcc) _)
  linarith

/-- **N-fold iteration with one base point.** `G (k+1)` is a primitive of `G k` on the rectangle
`Ioo (A k) (B k) ×ℂ Ioo 0 (c k)` (rectangles shrink with `k`, all heights stay above `c'`), every `G (k+1)`
vanishes at the common base point `x₀ + c' i`, and `‖G 0 z‖ ≤ K * (Im z)^(-α₀)` with `α₀ - k > 1` for `k < N`.
Then for `k ≤ N`, `‖G k z‖ ≤ K * Π_{j<k} gam2_j * (Im z)^(-(α₀ - k))` on the `k`-th rectangle. The product
depends only on the geometry, so the bound is linear in `K` (uniform in any parameter on which only `K` depends). -/
theorem iterate_bound {N : ℕ} {A B c : ℕ → ℝ} {c' x₀ α₀ K : ℝ} {G : ℕ → ℂ → ℂ}
    (hA : ∀ k, A k < A (k + 1)) (hB : ∀ k, B (k + 1) < B k) (hc : ∀ k, c (k + 1) < c k)
    (hc'0 : 0 < c') (hc' : ∀ k, c' < c k) (hx₀ : ∀ k, x₀ ∈ Ioo (A k) (B k))
    (hα : ∀ k < N, 1 < α₀ - k) (hK : 0 ≤ K)
    (hG : ∀ k < N, ∀ z ∈ Ioo (A k) (B k) ×ℂ Ioo 0 (c k), HasDerivAt (G (k + 1)) (G k z) z)
    (hG0c : ContinuousOn (G 0) (Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0)))
    (hz : ∀ k, G (k + 1) (x₀ + c' * I) = 0)
    (hb : ∀ z ∈ Ioo (A 0) (B 0) ×ℂ Ioo 0 (c 0), ‖G 0 z‖ ≤ K * z.im ^ (-α₀)) :
    ∀ k ≤ N, ContinuousOn (G k) (Ioo (A k) (B k) ×ℂ Ioo 0 (c k)) ∧
      ∀ z ∈ Ioo (A k) (B k) ×ℂ Ioo 0 (c k),
        ‖G k z‖ ≤ K * (∏ j ∈ Finset.range k, gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j))
          * z.im ^ (-(α₀ - k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨hG0c, ?_⟩
    intro z hz
    simpa using hb z hz
  | succ k ih =>
    intro hk
    have hkN : k < N := Nat.lt_of_succ_le hk
    obtain ⟨hcont, hbd⟩ := ih hkN.le
    have hsub : Ioo (A (k + 1)) (B (k + 1)) ×ℂ Ioo 0 (c (k + 1)) ⊆ Ioo (A k) (B k) ×ℂ Ioo 0 (c k) := by
      intro z hz
      rw [mem_reProdIm] at hz ⊢
      exact ⟨⟨(hA k).trans hz.1.1, hz.1.2.trans (hB k)⟩, ⟨hz.2.1, hz.2.2.trans (hc k)⟩⟩
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (hG k hkN z (hsub hz)).continuousAt.continuousWithinAt
    · have hP : 0 ≤ ∏ j ∈ Finset.range k, gam2 (A (j + 1)) (B (j + 1)) c' (c (j + 1)) (α₀ - j) := by
        apply Finset.prod_nonneg
        intro j hj
        have hjN : j < N := (Finset.mem_range.mp hj).trans hkN
        exact gam2_nonneg ((hx₀ (j + 1)).1.le.trans (hx₀ (j + 1)).2.le) hc'0 (hc' (j + 1)).le (hα j hjN)
      have hst := step_bound_strip (G := G (k + 1)) (g := G k) (hG k hkN) hcont (hA k) (hB k)
        ⟨hc'0, hc' k⟩ (hc' (k + 1)).le (hc k) (hα k hkN) (mul_nonneg hK hP)
        ⟨(hx₀ (k + 1)).1.le, (hx₀ (k + 1)).2.le⟩ (hz k) hbd
      intro z hz
      rw [mem_reProdIm] at hz
      have h := hst z.re ⟨hz.1.1.le, hz.1.2.le⟩ z.im ⟨hz.2.1, hz.2.2.le⟩
      rw [re_add_im] at h
      rw [Finset.prod_range_succ]
      have he : -(α₀ - ((k + 1 : ℕ) : ℝ)) = -(α₀ - (k : ℝ) - 1) := by push_cast; ring
      rw [he]
      refine h.trans (le_of_eq ?_)
      ring

end C4a3

#print axioms C4a3.step_bound_strip
#print axioms C4a3.iterate_bound
