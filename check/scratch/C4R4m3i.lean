import Mathlib
/-! c4.M3 piece (Session 2 of c4.M3): L^1_a Minkowski/Tonelli bound for vertical averages
  (the shape of R(a,w) = ∫_{(0,1]} f(a, w+δI+sI) ρ(s+δ) ds). Pure Mathlib. -/
open MeasureTheory Set
open scoped ENNReal

namespace C4R4m3d

theorem l1_vertical_avg {S : Set ℝ} {g : ℝ → ℝ → ℂ} {B : ℝ≥0∞}
    (hg : AEMeasurable (Function.uncurry g) ((volume.restrict S).prod (volume.restrict (Ioc (0:ℝ) 1))))
    (hB : ∀ s ∈ Ioc (0:ℝ) 1, ∫⁻ a in S, ‖g a s‖ₑ ≤ B) :
    ∫⁻ a in S, ‖∫ s in Ioc (0:ℝ) 1, g a s‖ₑ ≤ B := by
  calc ∫⁻ a in S, ‖∫ s in Ioc (0:ℝ) 1, g a s‖ₑ
      ≤ ∫⁻ a in S, ∫⁻ s in Ioc (0:ℝ) 1, ‖g a s‖ₑ :=
        lintegral_mono fun a => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ s in Ioc (0:ℝ) 1, ∫⁻ a in S, ‖g a s‖ₑ :=
        lintegral_lintegral_swap (f := fun a s => ‖g a s‖ₑ) hg.enorm
    _ ≤ ∫⁻ _ in Ioc (0:ℝ) 1, B := setLIntegral_mono' measurableSet_Ioc hB
    _ = B := by simp [Real.volume_Ioc]

/-- Weighted form: |ρ| ≤ Cρ on (0,1] and a slice bound B for f at every height used. -/
theorem l1_vertical_avg_weighted {S : Set ℝ} {F : ℝ → ℝ → ℂ} {ρ : ℝ → ℂ} {B Cρ : ℝ≥0∞}
    (hF : AEMeasurable (Function.uncurry F) ((volume.restrict S).prod (volume.restrict (Ioc (0:ℝ) 1))))
    (hρm : Measurable ρ)
    (hρ : ∀ s ∈ Ioc (0:ℝ) 1, ‖ρ s‖ₑ ≤ Cρ)
    (hB : ∀ s ∈ Ioc (0:ℝ) 1, ∫⁻ a in S, ‖F a s‖ₑ ≤ B) :
    ∫⁻ a in S, ‖∫ s in Ioc (0:ℝ) 1, F a s * ρ s‖ₑ ≤ B * Cρ := by
  apply l1_vertical_avg
  · exact hF.mul ((hρm.comp measurable_snd).aemeasurable)
  · intro s hs
    calc ∫⁻ a in S, ‖F a s * ρ s‖ₑ = ∫⁻ a in S, ‖F a s‖ₑ * ‖ρ s‖ₑ := by simp [enorm_mul]
      _ = (∫⁻ a in S, ‖F a s‖ₑ) * ‖ρ s‖ₑ := lintegral_mul_const' _ _ enorm_ne_top
      _ ≤ B * Cρ := mul_le_mul' (hB s hs) (hρ s hs)

end C4R4m3d


namespace C4R4m3e
open MeasureTheory Set Complex
open scoped ENNReal

/-- hA (stuck-pack form) gives the lintegral slice bound. -/
theorem lint_of_hA {g : ℝ → ℂ} {S : Set ℝ} {B : ℝ} (hi : IntegrableOn g S)
    (hb : ∫ s in S, ‖g s‖ ≤ B) : ∫⁻ s in S, ‖g s‖ₑ ≤ ENNReal.ofReal B := by
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
  exact ENNReal.ofReal_le_ofReal hb

/-- L^1_a bound of R(a,w) = ∫_{(0,1]} f(a, w+(δ+s)I) ρ(s+δ) ds on the window
  |Re w| ≤ n+1, -δ/2 ≤ Im w ≤ 1, from the per-window slice bound at heights in [δ/2, 2]. -/
theorem R_l1_bound {f : ℝ → ℂ → ℂ} {ρ : ℝ → ℂ} {S : Set ℝ} {δ Cρ K0 n : ℝ} {M : ℕ} {w : ℂ}
    (hfm : StronglyMeasurable (Function.uncurry fun a w => {w : ℂ | 0 < w.im}.indicator (f a) w))
    (hδ0 : 0 < δ) (hρm : Measurable ρ) (hρ : ∀ t, ‖ρ t‖ ≤ Cρ) (hρ1 : ∀ t, 1 ≤ t → ρ t = 0)
    (hK0 : 0 ≤ K0)
    (hA : ∀ z : ℂ, -(n + 1) ≤ z.re → z.re ≤ n + 1 → 0 < z.im → z.im ≤ 2 →
      ∫⁻ a in S, ‖f a z‖ₑ ≤ ENNReal.ofReal (K0 * (z.im ^ M)⁻¹))
    (hw1 : -(n + 1) ≤ w.re) (hw2 : w.re ≤ n + 1) (hw3 : -(δ / 2) ≤ w.im) (hw4 : w.im ≤ 1) :
    ∫⁻ a in S, ‖∫ s in Ioc (0:ℝ) 1, f a (w + ((δ + s : ℝ) : ℂ) * I) * ρ (s + δ)‖ₑ
      ≤ ENNReal.ofReal (K0 * ((δ / 2) ^ M)⁻¹ * Cρ) := by
  set cut : ℝ → ℂ → ℂ := fun a w => {w : ℂ | 0 < w.im}.indicator (f a) w with hcut
  have him : ∀ s : ℝ, (w + ((δ + s : ℝ) : ℂ) * I).im = w.im + (δ + s) := by intro s; simp
  have hpos : ∀ s ∈ Ioc (0:ℝ) 1, 0 < (w + ((δ + s : ℝ) : ℂ) * I).im := by
    intro s hs; rw [him]; linarith [hs.1]
  have hcf : ∀ a, ∀ s ∈ Ioc (0:ℝ) 1,
      cut a (w + ((δ + s : ℝ) : ℂ) * I) = f a (w + ((δ + s : ℝ) : ℂ) * I) := by
    intro a s hs
    simp only [hcut]
    exact indicator_of_mem (show (w + ((δ + s : ℝ) : ℂ) * I) ∈ {w : ℂ | 0 < w.im} from hpos s hs) _
  have heq : ∀ a, ∫ s in Ioc (0:ℝ) 1, f a (w + ((δ + s : ℝ) : ℂ) * I) * ρ (s + δ)
      = ∫ s in Ioc (0:ℝ) 1, cut a (w + ((δ + s : ℝ) : ℂ) * I) * ρ (s + δ) := by
    intro a
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    simp only [hcf a s hs]
  simp_rw [heq]
  apply C4R4m3d.l1_vertical_avg
  · have hmap : Measurable (fun p : ℝ × ℝ => (p.1, w + ((δ + p.2 : ℝ) : ℂ) * I)) := by fun_prop
    exact ((hfm.measurable.comp hmap).mul (hρm.comp (measurable_snd.add_const δ))).aemeasurable
  · intro s hs
    by_cases hs1 : s + δ < 1
    · have hz := hpos s hs
      have hzle : (w + ((δ + s : ℝ) : ℂ) * I).im ≤ 2 := by rw [him]; linarith
      have hzlo : δ / 2 ≤ (w + ((δ + s : ℝ) : ℂ) * I).im := by rw [him]; linarith [hs.1]
      have hre : (w + ((δ + s : ℝ) : ℂ) * I).re = w.re := by simp
      calc ∫⁻ a in S, ‖cut a (w + ((δ + s : ℝ) : ℂ) * I) * ρ (s + δ)‖ₑ
          = ∫⁻ a in S, ‖f a (w + ((δ + s : ℝ) : ℂ) * I)‖ₑ * ‖ρ (s + δ)‖ₑ := by
            simp only [hcf _ s hs, enorm_mul]
        _ = (∫⁻ a in S, ‖f a (w + ((δ + s : ℝ) : ℂ) * I)‖ₑ) * ‖ρ (s + δ)‖ₑ :=
            lintegral_mul_const' _ _ enorm_ne_top
        _ ≤ ENNReal.ofReal (K0 * ((w + ((δ + s : ℝ) : ℂ) * I).im ^ M)⁻¹) * ENNReal.ofReal Cρ := by
            gcongr
            · exact hA _ (by rw [hre]; exact hw1) (by rw [hre]; exact hw2) hz hzle
            · rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hρ _)
        _ ≤ ENNReal.ofReal (K0 * ((δ / 2) ^ M)⁻¹) * ENNReal.ofReal Cρ := by
            gcongr
        _ = ENNReal.ofReal (K0 * ((δ / 2) ^ M)⁻¹ * Cρ) := by
            rw [ENNReal.ofReal_mul (mul_nonneg hK0 (inv_nonneg.mpr (pow_nonneg (by linarith) M)))]
    · have h0 : ρ (s + δ) = 0 := hρ1 _ (not_lt.mp hs1)
      simp [h0]

end C4R4m3e


namespace C4R4m3f
open MeasureTheory Set Complex
open scoped ENNReal Interval

/-- Minkowski/Tonelli over an oriented segment α..β (building block for the wedge-integral
  primitive H = wedgeIntegral c w R: one horizontal and one vertical segment). -/
theorem l1_segment {S : Set ℝ} {g : ℝ → ℝ → ℂ} {B : ℝ≥0∞} {α β : ℝ}
    (hg : AEMeasurable (Function.uncurry g) ((volume.restrict S).prod (volume.restrict (Ι α β))))
    (hB : ∀ x ∈ Ι α β, ∫⁻ a in S, ‖g a x‖ₑ ≤ B) :
    ∫⁻ a in S, ‖∫ x in α..β, g a x‖ₑ ≤ B * volume (Ι α β) := by
  calc ∫⁻ a in S, ‖∫ x in α..β, g a x‖ₑ
      ≤ ∫⁻ a in S, ∫⁻ x in Ι α β, ‖g a x‖ₑ := by
        refine lintegral_mono fun a => ?_
        rw [← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc, ofReal_norm]
        exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ x in Ι α β, ∫⁻ a in S, ‖g a x‖ₑ :=
        lintegral_lintegral_swap (f := fun a x => ‖g a x‖ₑ) hg.enorm
    _ ≤ ∫⁻ _ in Ι α β, B := setLIntegral_mono' measurableSet_uIoc hB
    _ = B * volume (Ι α β) := setLIntegral_const _ _

end C4R4m3f

section C4apaste
open Complex MeasureTheory Function

namespace C4a

variable {X : Type*} [MeasurableSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A parametric interval integral `a ↦ ∫ t in u..v, g a t` is strongly measurable in the
parameter when the integrand is jointly strongly measurable. -/
theorem stronglyMeasurable_intervalIntegral_param {g : X → ℝ → E}
    (hg : StronglyMeasurable (uncurry g)) (u v : ℝ) :
    StronglyMeasurable fun a => ∫ t in u..v, g a t := by
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact (hg.integral_prod_right (ν := volume.restrict (Set.uIoc u v))).const_smul _

/-- **Parametric wedge integral.** If `f : X → ℂ → E` is jointly strongly measurable, then for
fixed end points `z w` the wedge integral `wedgeIntegral z w (f a)` is strongly measurable in `a`. -/
theorem stronglyMeasurable_wedgeIntegral_param {f : X → ℂ → E}
    (hf : StronglyMeasurable (uncurry f)) (z w : ℂ) :
    StronglyMeasurable fun a => wedgeIntegral z w (f a) := by
  unfold wedgeIntegral
  have h1 : StronglyMeasurable (uncurry fun a (x : ℝ) => f a (x + z.im * I)) := by
    have hm : Measurable fun p : X × ℝ => (p.1, ((p.2 : ℂ) + z.im * I)) := by fun_prop
    exact hf.comp_measurable hm
  have h2 : StronglyMeasurable (uncurry fun a (y : ℝ) => f a (w.re + y * I)) := by
    have hm : Measurable fun p : X × ℝ => (p.1, ((w.re : ℂ) + (p.2 : ℂ) * I)) := by fun_prop
    exact hf.comp_measurable hm
  exact (stronglyMeasurable_intervalIntegral_param h1 _ _).add
    ((stronglyMeasurable_intervalIntegral_param h2 _ _).const_smul I)

/-- Measurable-function form (for `E` with its Borel structure), as used for `ℂ`-valued
integrands. -/
theorem measurable_wedgeIntegral_param {f : X → ℂ → ℂ}
    (hf : Measurable (uncurry f)) (z w : ℂ) :
    Measurable fun a => wedgeIntegral z w (f a) :=
  (stronglyMeasurable_wedgeIntegral_param hf.stronglyMeasurable z w).measurable

/-- For a globally continuous integrand the wedge integral is continuous in its end point. -/
theorem continuous_wedgeIntegral_right {g : ℂ → E} (hg : Continuous g) (z : ℂ) :
    Continuous fun w => wedgeIntegral z w g := by
  unfold wedgeIntegral
  have h1 : Continuous fun w : ℂ => ∫ x in z.re..w.re, g (x + z.im * I) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℂ) (x : ℝ) => g (x + z.im * I)) (by fun_prop) continuous_re
  have h2 : Continuous fun w : ℂ => ∫ y in z.im..w.im, g (w.re + y * I) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (w : ℂ) (y : ℝ) => g (w.re + y * I)) (by fun_prop) continuous_im
  exact h1.add (h2.const_smul I)

/-- **Joint measurability** (Carathéodory): if `f a` is continuous for every `a` and `f` is jointly
strongly measurable, then `(a, w) ↦ wedgeIntegral z w (f a)` is jointly strongly measurable. -/
theorem stronglyMeasurable_wedgeIntegral_joint {f : X → ℂ → E}
    (hf : StronglyMeasurable (uncurry f)) (hc : ∀ a, Continuous (f a)) (z : ℂ) :
    StronglyMeasurable (uncurry fun a w => wedgeIntegral z w (f a)) := by
  have h : StronglyMeasurable (uncurry fun (w : ℂ) (a : X) => wedgeIntegral z w (f a)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun a => continuous_wedgeIntegral_right (hc a) z)
      (fun w => stronglyMeasurable_wedgeIntegral_param hf z w)
  exact h.comp_measurable measurable_swap

/-- The explicit iterated wedge primitive with base point `z`: `P 0 = f`,
`P (k+1) a w = wedgeIntegral z w (P k a)`. Unlike a chosen primitive it is a definite formula. -/
noncomputable def iterPrim (f : X → ℂ → E) (z : ℂ) : ℕ → X → ℂ → E
  | 0 => f
  | k + 1 => fun a w => wedgeIntegral z w (iterPrim f z k a)

/-- Every explicit iterated primitive is jointly strongly measurable in `(a, w)` and continuous
in `w`, provided `f` is jointly strongly measurable and continuous in the point. -/
theorem iterPrim_measurable_continuous {f : X → ℂ → E}
    (hf : StronglyMeasurable (uncurry f)) (hc : ∀ a, Continuous (f a)) (z : ℂ) :
    ∀ k, StronglyMeasurable (uncurry (iterPrim f z k)) ∧ ∀ a, Continuous (iterPrim f z k a) := by
  intro k
  induction k with
  | zero => exact ⟨hf, hc⟩
  | succ k ih =>
    exact ⟨stronglyMeasurable_wedgeIntegral_joint ih.1 ih.2 z,
      fun a => continuous_wedgeIntegral_right (ih.2 a) z⟩

end C4a
end C4apaste

namespace C4R4m3g
open MeasureTheory Set Complex Function
open scoped ENNReal Interval

/-- L^1_a bound for one wedge-integral step (H-type primitive): the wedge path from `c` to `w`
  consists of the horizontal segment `x + c.im I` and the vertical segment `w.re + y I`. -/
theorem l1_wedge {S : Set ℝ} {F : ℝ → ℂ → ℂ} (hF : StronglyMeasurable (uncurry F)) (c w : ℂ)
    {B : ℝ≥0∞}
    (hB1 : ∀ x ∈ Ι c.re w.re, ∫⁻ a in S, ‖F a ((x : ℂ) + (c.im : ℂ) * I)‖ₑ ≤ B)
    (hB2 : ∀ y ∈ Ι c.im w.im, ∫⁻ a in S, ‖F a ((w.re : ℂ) + (y : ℂ) * I)‖ₑ ≤ B) :
    ∫⁻ a in S, ‖wedgeIntegral c w (F a)‖ₑ ≤
      B * volume (Ι c.re w.re) + B * volume (Ι c.im w.im) := by
  have h1 : StronglyMeasurable (uncurry fun a (x : ℝ) => F a (x + c.im * I)) := by
    have hm : Measurable fun p : ℝ × ℝ => (p.1, ((p.2 : ℂ) + c.im * I)) := by fun_prop
    exact hF.comp_measurable hm
  have h2 : StronglyMeasurable (uncurry fun a (y : ℝ) => F a (w.re + y * I)) := by
    have hm : Measurable fun p : ℝ × ℝ => (p.1, ((w.re : ℂ) + (p.2 : ℂ) * I)) := by fun_prop
    exact hF.comp_measurable hm
  have hsmul : ∀ v : ℂ, ‖I • v‖ₑ = ‖v‖ₑ := fun v => by
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, norm_smul, Complex.norm_I, one_mul]
  have hA : AEMeasurable (fun a => ‖∫ x in c.re..w.re, F a (x + c.im * I)‖ₑ) (volume.restrict S) :=
    (C4a.stronglyMeasurable_intervalIntegral_param h1 _ _).measurable.enorm.aemeasurable
  unfold wedgeIntegral
  calc ∫⁻ a in S, ‖(∫ x in c.re..w.re, F a (x + c.im * I)) +
          I • ∫ y in c.im..w.im, F a (w.re + y * I)‖ₑ
      ≤ ∫⁻ a in S, (‖∫ x in c.re..w.re, F a (x + c.im * I)‖ₑ +
          ‖∫ y in c.im..w.im, F a (w.re + y * I)‖ₑ) := by
        refine lintegral_mono fun a => ?_
        exact (enorm_add_le _ _).trans (le_of_eq (by rw [hsmul]))
    _ = (∫⁻ a in S, ‖∫ x in c.re..w.re, F a (x + c.im * I)‖ₑ) +
          ∫⁻ a in S, ‖∫ y in c.im..w.im, F a (w.re + y * I)‖ₑ := lintegral_add_left' hA _
    _ ≤ B * volume (Ι c.re w.re) + B * volume (Ι c.im w.im) := by
        gcongr
        · exact C4R4m3f.l1_segment h1.measurable.aemeasurable hB1
        · exact C4R4m3f.l1_segment h2.measurable.aemeasurable hB2

/-- L^1_a bound for every explicit iterated wedge primitive `C4a.iterPrim F c k` (so for H = step L
  and H' = step L-1) on a closed box Q = [A,B] ×ℂ [C,D] containing the base point `c`, from a
  uniform slice bound `B0` of `F` on Q: ∫⁻_S ‖P_k(a,p)‖ₑ ≤ B0 · ((B-A)+(D-C))^k for p ∈ Q. -/
theorem l1_iterPrim {S : Set ℝ} {F : ℝ → ℂ → ℂ} (hF : StronglyMeasurable (uncurry F))
    (hc : ∀ a, Continuous (F a)) {A B C D : ℝ} {c : ℂ} (hcQ : c ∈ Icc A B ×ℂ Icc C D)
    {B0 : ℝ≥0∞} (hB : ∀ p ∈ Icc A B ×ℂ Icc C D, ∫⁻ a in S, ‖F a p‖ₑ ≤ B0) :
    ∀ k : ℕ, ∀ p ∈ Icc A B ×ℂ Icc C D,
      ∫⁻ a in S, ‖C4a.iterPrim F c k a p‖ₑ ≤ B0 * (ENNReal.ofReal ((B - A) + (D - C))) ^ k := by
  have hmem : ∀ x y : ℝ, x ∈ Icc A B → y ∈ Icc C D → (x : ℂ) + (y : ℂ) * I ∈ Icc A B ×ℂ Icc C D :=
    fun x y hx hy => by rw [mem_reProdIm]; simpa using And.intro hx hy
  have hcre : c.re ∈ Icc A B := hcQ.1
  have hcim : c.im ∈ Icc C D := hcQ.2
  have hBA : 0 ≤ B - A := by linarith [hcre.1, hcre.2]
  have hDC : 0 ≤ D - C := by linarith [hcim.1, hcim.2]
  intro k
  induction k with
  | zero =>
    intro p hp
    show ∫⁻ a in S, ‖F a p‖ₑ ≤ _
    rw [pow_zero, mul_one]; exact hB p hp
  | succ k ih =>
    intro p hp
    have hpre : p.re ∈ Icc A B := hp.1
    have hpim : p.im ∈ Icc C D := hp.2
    have hsub1 : Ι c.re p.re ⊆ Icc A B := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hcre hpre)
    have hsub2 : Ι c.im p.im ⊆ Icc C D := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hcim hpim)
    show ∫⁻ a in S, ‖wedgeIntegral c p (C4a.iterPrim F c k a)‖ₑ ≤ _
    refine (l1_wedge (C4a.iterPrim_measurable_continuous hF hc c k).1 c p
      (fun x hx => ih _ (hmem _ _ (hsub1 hx) hcim))
      (fun y hy => ih _ (hmem _ _ hpre (hsub2 hy)))).trans ?_
    rw [← mul_add, pow_succ, ← mul_assoc]
    gcongr
    calc volume (Ι c.re p.re) + volume (Ι c.im p.im)
        ≤ volume (Icc A B) + volume (Icc C D) := add_le_add (measure_mono hsub1) (measure_mono hsub2)
      _ = ENNReal.ofReal ((B - A) + (D - C)) := by
        rw [Real.volume_Icc, Real.volume_Icc, ENNReal.ofReal_add hBA hDC]

end C4R4m3g



section B3bpart
open Complex Set Metric Filter Topology

namespace B3b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {s t : Set ℝ} {f : ℂ → E}

lemma mem_aux {x y : ℝ} : (x : ℂ) + y * I ∈ s ×ℂ t ↔ x ∈ s ∧ y ∈ t := by
  simp [mem_reProdIm]

/-- Additivity of the wedge integral inside `s ×ℂ t` (any base point `p` of the set). -/
lemma wedgeIntegral_sub_wedgeIntegral (hs : s.OrdConnected) (ht : t.OrdConnected)
    (f_cont : ContinuousOn f (s ×ℂ t)) (hf : IsConservativeOn f (s ×ℂ t))
    {p z w : ℂ} (hp : p ∈ s ×ℂ t) (hz : z ∈ s ×ℂ t) (hw : w ∈ s ×ℂ t) :
    wedgeIntegral p w f - wedgeIntegral p z f = wedgeIntegral z w f := by
  rw [mem_reProdIm] at hp hz hw
  set I₁ :=     ∫ x in p.re..w.re, f (x + p.im * I)
  set I₂ := I • ∫ y in p.im..w.im, f (w.re + y * I)
  set I₃ :=     ∫ x in p.re..z.re, f (x + p.im * I)
  set I₄ := I • ∫ y in p.im..z.im, f (z.re + y * I)
  set I₅ :=     ∫ x in z.re..w.re, f (x + z.im * I)
  set I₆ := I • ∫ y in z.im..w.im, f (w.re + y * I)
  set I₇ :=     ∫ x in z.re..w.re, f (x + p.im * I)
  set I₈ := I • ∫ y in p.im..z.im, f (w.re + y * I)
  have integrableHoriz (a₁ a₂ b : ℝ) (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) (hb : b ∈ t) :
      IntervalIntegrable (fun x : ℝ ↦ f (x + b * I)) MeasureTheory.volume a₁ a₂ := by
    apply ContinuousOn.intervalIntegrable
    refine f_cont.comp (by fun_prop) ?_
    intro x hx
    exact mem_aux.2 ⟨hs.uIcc_subset ha₁ ha₂ hx, hb⟩
  have integrableVert (a b₁ b₂ : ℝ) (ha : a ∈ s) (hb₁ : b₁ ∈ t) (hb₂ : b₂ ∈ t) :
      IntervalIntegrable (fun y : ℝ ↦ f (a + y * I)) MeasureTheory.volume b₁ b₂ := by
    apply ContinuousOn.intervalIntegrable
    refine f_cont.comp (by fun_prop) ?_
    intro y hy
    exact mem_aux.2 ⟨ha, ht.uIcc_subset hb₁ hb₂ hy⟩
  have hI₁ : I₁ = I₃ + I₇ := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (integrableHoriz _ _ _ hp.1 hz.1 hp.2) (integrableHoriz _ _ _ hz.1 hw.1 hp.2)]
  have hI₂ : I₂ = I₈ + I₆ := by
    rw [← smul_add, intervalIntegral.integral_add_adjacent_intervals
      (integrableVert _ _ _ hw.1 hp.2 hz.2) (integrableVert _ _ _ hw.1 hz.2 hw.2)]
  have hI₀ : I₇ - I₅ + I₈ - I₄ = 0 := by
    have hU : Rectangle (z.re + p.im * I) (w.re + z.im * I) ⊆ s ×ℂ t := by
      intro q hq
      simp only [Rectangle, mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add] at hq
      rw [mem_reProdIm]
      exact ⟨hs.uIcc_subset hz.1 hw.1 hq.1, ht.uIcc_subset hp.2 hz.2 hq.2⟩
    simpa [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq] using
      hf (z.re + p.im * I) (w.re + z.im * I) hU
  grind [wedgeIntegral]

/-- **Morera on rectangles**: on an open `s ×ℂ t` (`s`, `t` order-connected, e.g. an open rectangle
`Ioo a b ×ℂ Ioo c d`), the wedge integral from any base point is a primitive. -/
theorem hasDerivAt_wedgeIntegral (hs : s.OrdConnected) (ht : t.OrdConnected)
    (hU : IsOpen (s ×ℂ t)) (f_cont : ContinuousOn f (s ×ℂ t)) (hf : IsConservativeOn f (s ×ℂ t))
    {p z : ℂ} (hp : p ∈ s ×ℂ t) (hz : z ∈ s ×ℂ t) [CompleteSpace E] :
    HasDerivAt (fun w ↦ wedgeIntegral p w f) (f z) z := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU z hz
  have hloc : HasDerivAt (fun w ↦ wedgeIntegral z w f) (f z) z :=
    (hf.mono hball).hasDerivAt_wedgeIntegral (f_cont.mono hball) (mem_ball_self hρ)
  refine (hloc.const_add (wedgeIntegral p z f)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hz] with w hw
  rw [← wedgeIntegral_sub_wedgeIntegral hs ht f_cont hf hp hz hw]
  abel

end B3b
end B3bpart

section C4a2
open Complex Set MeasureTheory Function

namespace C4a2

variable {X : Type*} [MeasurableSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B c d : ℝ}

/-- The continuous retraction of `ℂ` onto the closed rectangle `[A, B] ×ℂ [c, d]`
(clamp the real part to `[A, B]` and the imaginary part to `[c, d]`). -/
noncomputable def clamp (A B c d : ℝ) (w : ℂ) : ℂ :=
  ((max A (min B w.re) : ℝ) : ℂ) + ((max c (min d w.im) : ℝ) : ℂ) * I

@[simp] lemma clamp_re (w : ℂ) : (clamp A B c d w).re = max A (min B w.re) := by simp [clamp]

@[simp] lemma clamp_im (w : ℂ) : (clamp A B c d w).im = max c (min d w.im) := by simp [clamp]

theorem continuous_clamp (A B c d : ℝ) : Continuous (clamp A B c d) := by
  have h1 : Continuous fun w : ℂ => max A (min B w.re) :=
    continuous_const.max (continuous_const.min continuous_re)
  have h2 : Continuous fun w : ℂ => max c (min d w.im) :=
    continuous_const.max (continuous_const.min continuous_im)
  exact (continuous_ofReal.comp h1).add ((continuous_ofReal.comp h2).mul continuous_const)

theorem clamp_mem (hAB : A ≤ B) (hcd : c ≤ d) (w : ℂ) :
    clamp A B c d w ∈ Icc A B ×ℂ Icc c d := by
  rw [mem_reProdIm, clamp_re, clamp_im]
  exact ⟨⟨le_max_left _ _, max_le hAB (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩⟩

theorem clamp_eq {w : ℂ} (hw : w ∈ Icc A B ×ℂ Icc c d) : clamp A B c d w = w := by
  rw [mem_reProdIm] at hw
  apply Complex.ext
  · rw [clamp_re, min_eq_right hw.1.2, max_eq_right hw.1.1]
  · rw [clamp_im, min_eq_right hw.2.2, max_eq_right hw.2.1]

omit [NormedSpace ℂ E] in
/-- A function continuous on the closed rectangle becomes globally continuous after clamping. -/
theorem continuous_comp_clamp {g : ℂ → E} (hAB : A ≤ B) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc A B ×ℂ Icc c d)) : Continuous (g ∘ clamp A B c d) :=
  hg.comp_continuous (continuous_clamp A B c d) (clamp_mem hAB hcd)

lemma mem_aux' {s t : Set ℝ} {x y : ℝ} : (x : ℂ) + y * I ∈ s ×ℂ t ↔ x ∈ s ∧ y ∈ t := by
  simp [mem_reProdIm]

/-- The wedge integral between two points of the closed rectangle only depends on the values of
the integrand on the rectangle. -/
theorem wedgeIntegral_congr_rect {g h : ℂ → E} (hgh : EqOn g h (Icc A B ×ℂ Icc c d)) {z w : ℂ}
    (hz : z ∈ Icc A B ×ℂ Icc c d) (hw : w ∈ Icc A B ×ℂ Icc c d) :
    wedgeIntegral z w g = wedgeIntegral z w h := by
  rw [mem_reProdIm] at hz hw
  unfold wedgeIntegral
  congr 1
  · refine intervalIntegral.integral_congr fun x hx => hgh ?_
    exact mem_aux'.2 ⟨ordConnected_Icc.uIcc_subset hz.1 hw.1 hx, hz.2⟩
  · congr 1
    refine intervalIntegral.integral_congr fun y hy => hgh ?_
    exact mem_aux'.2 ⟨hw.1, ordConnected_Icc.uIcc_subset hz.2 hw.2 hy⟩

theorem wedgeIntegral_eq_clamp {g : ℂ → E} {z w : ℂ}
    (hz : z ∈ Icc A B ×ℂ Icc c d) (hw : w ∈ Icc A B ×ℂ Icc c d) :
    wedgeIntegral z w g = wedgeIntegral z w (g ∘ clamp A B c d) :=
  wedgeIntegral_congr_rect (fun q hq => by simp only [comp_apply, clamp_eq hq]) hz hw

/-- **Continuity on the closed rectangle**: for an integrand continuous on `R` and a base point
in `R`, the wedge integral is continuous in its end point on `R`. -/
theorem continuousOn_wedgeIntegral_right {g : ℂ → E} (hAB : A ≤ B) (hcd : c ≤ d)
    (hg : ContinuousOn g (Icc A B ×ℂ Icc c d)) {z : ℂ} (hz : z ∈ Icc A B ×ℂ Icc c d) :
    ContinuousOn (fun w => wedgeIntegral z w g) (Icc A B ×ℂ Icc c d) :=
  (C4a.continuous_wedgeIntegral_right (continuous_comp_clamp hAB hcd hg) z).continuousOn.congr
    fun _ hw => wedgeIntegral_eq_clamp hz hw

omit [MeasurableSpace X] in
/-- The clamped integrand agrees with the original one on the closed rectangle. -/
theorem iterPrim_clamp_zero_eqOn (f : X → ℂ → E) (z : ℂ) (a : X) :
    EqOn (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z 0 a) (f a) (Icc A B ×ℂ Icc c d) :=
  fun w hw => by simp only [C4a.iterPrim, clamp_eq hw]

omit [MeasurableSpace X] in
/-- The clamped iterated primitive obeys the wedge recursion (by definition). Together with
`wedgeIntegral_congr_rect`, for `z, w ∈ R` each step only depends on the previous one on `R`. -/
theorem iterPrim_clamp_succ (f : X → ℂ → E) {z w : ℂ} (k : ℕ) (a : X) :
    C4a.iterPrim (fun a w => f a (clamp A B c d w)) z (k + 1) a w =
      wedgeIntegral z w (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k a) := rfl

/-- **Measurability and continuity, rectangle version.** If `f` is jointly strongly measurable and
each `f a` is continuous on the closed rectangle `R`, every iterated wedge primitive of the clamped
integrand is jointly strongly measurable in `(a, w)` and continuous in `w` on all of `ℂ`. -/
theorem iterPrim_clamp_measurable_continuous {f : X → ℂ → E} (hAB : A ≤ B) (hcd : c ≤ d)
    (hf : StronglyMeasurable (uncurry f)) (hc : ∀ a, ContinuousOn (f a) (Icc A B ×ℂ Icc c d))
    (z : ℂ) (k : ℕ) :
    StronglyMeasurable (uncurry (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k)) ∧
      ∀ a, Continuous (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k a) := by
  have hm : Measurable fun p : X × ℂ => (p.1, clamp A B c d p.2) :=
    measurable_fst.prodMk ((continuous_clamp A B c d).measurable.comp measurable_snd)
  have hf' : StronglyMeasurable (uncurry fun a w => f a (clamp A B c d w)) :=
    hf.comp_measurable hm
  exact C4a.iterPrim_measurable_continuous hf'
    (fun a => continuous_comp_clamp hAB hcd (hc a)) z k

omit [MeasurableSpace X] in
/-- **Iterated primitive on the open rectangle.** If `f a` is holomorphic on the open rectangle
`U = (A, B) ×ℂ (c, d)` and the base point lies in `U`, then on `U` every step of the clamped
iterated wedge primitive is holomorphic and is the complex derivative of the next step. -/
theorem iterPrim_clamp_hasDerivAt [CompleteSpace E] {f : X → ℂ → E} {z : ℂ} {a : X}
    (hf : DifferentiableOn ℂ (f a) (Ioo A B ×ℂ Ioo c d)) (hz : z ∈ Ioo A B ×ℂ Ioo c d) (k : ℕ) :
    DifferentiableOn ℂ (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k a)
        (Ioo A B ×ℂ Ioo c d) ∧
      ∀ w ∈ Ioo A B ×ℂ Ioo c d,
        HasDerivAt (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z (k + 1) a)
          (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z k a w) w := by
  have hU : IsOpen (Ioo A B ×ℂ Ioo c d) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hsub : Ioo A B ×ℂ Ioo c d ⊆ Icc A B ×ℂ Icc c d := by
    intro q hq
    rw [mem_reProdIm] at hq ⊢
    exact ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
  have hderiv : ∀ g : ℂ → E, DifferentiableOn ℂ g (Ioo A B ×ℂ Ioo c d) →
      ∀ w ∈ Ioo A B ×ℂ Ioo c d, HasDerivAt (fun w => wedgeIntegral z w g) (g w) w :=
    fun g hg w hw => B3b.hasDerivAt_wedgeIntegral ordConnected_Ioo ordConnected_Ioo hU
      hg.continuousOn hg.isConservativeOn hz hw
  have h0 : DifferentiableOn ℂ (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z 0 a)
      (Ioo A B ×ℂ Ioo c d) :=
    hf.congr fun w hw => iterPrim_clamp_zero_eqOn f z a (hsub hw)
  induction k with
  | zero => exact ⟨h0, hderiv _ h0⟩
  | succ k ih =>
    have hd : DifferentiableOn ℂ (C4a.iterPrim (fun a w => f a (clamp A B c d w)) z (k + 1) a)
        (Ioo A B ×ℂ Ioo c d) :=
      fun w hw => (ih.2 w hw).differentiableAt.differentiableWithinAt
    exact ⟨hd, hderiv _ hd⟩

end C4a2
end C4a2

namespace C4R4m3h
open MeasureTheory Set Complex Function
open scoped ENNReal Interval

/-- H-bundle for c4.M3 (per-window, no uniform exponent): for a parametric integrand `F` that is jointly
  strongly measurable, continuous on the closed box Q = [A,B] ×ℂ [C,D] and holomorphic on its interior,
  with a slice bound `∫⁻_S ‖F a p‖ₑ ≤ B0` on Q, the explicit clamped iterated wedge primitive
  H_k = C4a.iterPrim (F ∘ clamp_Q) c (base point c in the open box) is, for every k,
  (i) jointly strongly measurable in (a, w), (ii) continuous in w, (iii) a genuine primitive of H_{k-1}
  on the open box, (iv) L^1_a-bounded on Q by B0 · ((B-A)+(D-C))^k. -/
theorem H_bundle {S : Set ℝ} {F : ℝ → ℂ → ℂ} {A B C D : ℝ} (hAB : A ≤ B) (hCD : C ≤ D)
    (hF : StronglyMeasurable (uncurry F)) (hc : ∀ a, ContinuousOn (F a) (Icc A B ×ℂ Icc C D))
    (hd : ∀ a, DifferentiableOn ℂ (F a) (Ioo A B ×ℂ Ioo C D))
    {c : ℂ} (hz : c ∈ Ioo A B ×ℂ Ioo C D)
    {B0 : ℝ≥0∞} (hB : ∀ p ∈ Icc A B ×ℂ Icc C D, ∫⁻ a in S, ‖F a p‖ₑ ≤ B0) (k : ℕ) :
    StronglyMeasurable (uncurry (C4a.iterPrim (fun a w => F a (C4a2.clamp A B C D w)) c k)) ∧
    (∀ a, Continuous (C4a.iterPrim (fun a w => F a (C4a2.clamp A B C D w)) c k a)) ∧
    (∀ a, ∀ w ∈ Ioo A B ×ℂ Ioo C D,
      HasDerivAt (C4a.iterPrim (fun a w => F a (C4a2.clamp A B C D w)) c (k + 1) a)
        (C4a.iterPrim (fun a w => F a (C4a2.clamp A B C D w)) c k a w) w) ∧
    (∀ p ∈ Icc A B ×ℂ Icc C D,
      ∫⁻ a in S, ‖C4a.iterPrim (fun a w => F a (C4a2.clamp A B C D w)) c k a p‖ₑ ≤
        B0 * (ENNReal.ofReal ((B - A) + (D - C))) ^ k) := by
  have hcQ : c ∈ Icc A B ×ℂ Icc C D := by
    rw [mem_reProdIm] at hz ⊢
    exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have h0 := C4a2.iterPrim_clamp_measurable_continuous hAB hCD hF hc c 0
  have hk := C4a2.iterPrim_clamp_measurable_continuous hAB hCD hF hc c k
  have hB' : ∀ p ∈ Icc A B ×ℂ Icc C D,
      ∫⁻ a in S, ‖(fun a w => F a (C4a2.clamp A B C D w)) a p‖ₑ ≤ B0 := fun p hp => by
    simp only [C4a2.clamp_eq hp]; exact hB p hp
  refine ⟨hk.1, hk.2, fun a w hw => ?_, ?_⟩
  · exact (C4a2.iterPrim_clamp_hasDerivAt (f := F) (a := a) (hd a) hz k).2 w hw
  · exact C4R4m3g.l1_iterPrim (F := fun a w => F a (C4a2.clamp A B C D w)) h0.1 h0.2 hcQ hB' k

end C4R4m3h


section C4R4m3bpart
open MeasureTheory Filter Set Complex Topology Metric
open scoped Interval
namespace C4R4m3b

theorem primitive_hasDerivAt {f : ℂ → ℂ} {φ : ℝ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) (hφ : Continuous φ) :
    ∀ x₀ : ℂ, 0 < x₀.im → HasDerivAt (fun w => ∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * φ t)
      (∫ t in (0:ℝ)..1, deriv f (x₀ + (t:ℂ) * I) * φ t) x₀ := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hf' : ContinuousOn (deriv f) {z : ℂ | 0 < z.im} := (hf.deriv hU).continuousOn
  have him : ∀ (w : ℂ) (t : ℝ), (w + (t:ℂ) * I).im = w.im + t := by
    intro w t; simp
  intro x₀ hx₀
  have hx₀' : 0 < x₀.im := hx₀
  set ε := x₀.im / 2 with hε
  have εpos : 0 < ε := by positivity
  have hmem : ∀ w ∈ closedBall x₀ ε, ∀ t : ℝ, 0 ≤ t → w + (t:ℂ) * I ∈ {z : ℂ | 0 < z.im} := by
    intro w hw t ht
    have h1 : |(w - x₀).im| ≤ ‖w - x₀‖ := Complex.abs_im_le_norm _
    have h2 : ‖w - x₀‖ ≤ ε := by rw [← dist_eq_norm]; exact hw
    have h3 : (w - x₀).im = w.im - x₀.im := by simp
    rw [h3] at h1
    show 0 < (w + (t:ℂ) * I).im
    rw [him]
    have := (abs_le.mp (h1.trans h2)).1
    linarith
  -- compact set of shifted points
  set K : Set ℂ := (fun p : ℂ × ℝ => p.1 + (p.2:ℂ) * I) '' (closedBall x₀ ε ×ˢ Icc (0:ℝ) 1) with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall x₀ ε).prod isCompact_Icc).image (by fun_prop)
  have hKU : K ⊆ {z : ℂ | 0 < z.im} := by
    rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    exact hmem w hw t ht.1
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hf'.mono hKU)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hφ.continuousOn
  have hcontw : ∀ w ∈ closedBall x₀ ε,
      ContinuousOn (fun t : ℝ => f (w + (t:ℂ) * I) * φ t) (Icc (0:ℝ) 1) := by
    intro w hw
    refine ContinuousOn.mul ?_ hφ.continuousOn
    refine hf.continuousOn.comp (by fun_prop) ?_
    intro t ht; exact hmem w hw t ht.1
  have hsub : Ι (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0:ℝ)) (b := 1) (x₀ := x₀)
    (F := fun w t => f (w + (t:ℂ) * I) * φ t)
    (F' := fun w t => deriv f (w + (t:ℂ) * I) * φ t)
    (bound := fun _ => C * D) (closedBall_mem_nhds x₀ εpos) ?meas ?int ?meas' ?bd ?bint ?diff
  · exact key.2
  case meas =>
    filter_upwards [closedBall_mem_nhds x₀ εpos] with w hw
    exact ((hcontw w hw).mono hsub).aestronglyMeasurable measurableSet_uIoc
  case int =>
    exact (hcontw x₀ (mem_closedBall_self εpos.le)).intervalIntegrable_of_Icc zero_le_one
  case meas' =>
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine ContinuousOn.mul ?_ hφ.continuousOn
    refine hf'.comp (by fun_prop) ?_
    intro t ht; exact hmem x₀ (mem_closedBall_self εpos.le) t (hsub ht).1
  case bd =>
    refine Filter.Eventually.of_forall (fun t ht w hw => ?_)
    have hw' : w ∈ closedBall x₀ ε := hw
    have htI := hsub ht
    rw [norm_mul]
    have h1 : ‖deriv f (w + (t:ℂ) * I)‖ ≤ C := hC _ ⟨⟨w, t⟩, ⟨hw', htI⟩, rfl⟩
    have h2 : ‖φ t‖ ≤ D := hD t htI
    have hC0 : 0 ≤ C := (norm_nonneg _).trans h1
    exact mul_le_mul h1 h2 (norm_nonneg _) hC0
  case bint => exact intervalIntegrable_const
  case diff =>
    refine Filter.Eventually.of_forall (fun t ht w hw => ?_)
    have hw' : w ∈ closedBall x₀ ε := hw
    have hin := hmem w hw' t (hsub ht).1
    have hd : DifferentiableAt ℂ f (w + (t:ℂ) * I) := hf.differentiableAt (hU.mem_nhds hin)
    have h1 : HasDerivAt (fun x : ℂ => x + (t:ℂ) * I) 1 w := (hasDerivAt_id w).add_const _
    have h2 := hd.hasDerivAt.comp w h1
    simpa using h2.mul_const (φ t)


/-- Shift identity (step 3a). -/

theorem shift_eq {f : ℂ → ℂ} {ρ : ℝ → ℂ} {δ : ℝ} (hf : ContinuousOn f {z : ℂ | 0 < z.im})
    (hρ : Continuous ρ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hρ0 : ∀ t ≤ δ, ρ t = 0) (hρ1 : ∀ t ≥ 1, ρ t = 0) {u : ℂ} (hu : 0 < u.im) :
    (∫ t in (0:ℝ)..1, f (u - (δ:ℂ) * I + (t:ℂ) * I) * ρ t) =
      ∫ s in (0:ℝ)..1, f (u + (s:ℂ) * I) * ρ (s + δ) := by
  set g : ℝ → ℂ := fun s => f (u + ((max s 0 : ℝ):ℂ) * I) * ρ (s + δ) with hg
  have hgc : Continuous g := by
    refine Continuous.mul ?_ (hρ.comp (continuous_add_right δ))
    refine hf.comp_continuous (by fun_prop) (fun s => ?_)
    show 0 < (u + ((max s 0 : ℝ):ℂ) * I).im
    have h1 : (u + ((max s 0 : ℝ):ℂ) * I).im = u.im + max s 0 := by simp
    rw [h1]; have := le_max_right s 0; linarith
  have hgeq : ∀ s : ℝ, f (u + (s:ℂ) * I) * ρ (s + δ) = g s := by
    intro s
    simp only [hg]
    rcases le_or_gt s 0 with h | h
    · rw [hρ0 (s + δ) (by linarith), mul_zero, mul_zero]
    · rw [max_eq_left h.le]
  have e1 : (∫ t in (0:ℝ)..1, f (u - (δ:ℂ) * I + (t:ℂ) * I) * ρ t) =
      ∫ t in (0:ℝ)..1, g (t - δ) := by
    apply intervalIntegral.integral_congr
    intro t _
    have : u - (δ:ℂ) * I + (t:ℂ) * I = u + ((t - δ : ℝ):ℂ) * I := by push_cast; ring
    show f (u - (δ:ℂ) * I + (t:ℂ) * I) * ρ t = g (t - δ)
    rw [this, ← hgeq (t - δ), sub_add_cancel]
  have e2 : (∫ s in (0:ℝ)..1, f (u + (s:ℂ) * I) * ρ (s + δ)) = ∫ s in (0:ℝ)..1, g s := by
    apply intervalIntegral.integral_congr
    intro s _
    exact hgeq s
  rw [e1, e2, intervalIntegral.integral_comp_sub_right g δ]
  have hz1 : (∫ s in (0:ℝ) - δ..0, g s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℂ)), intervalIntegral.integral_const, smul_zero]
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    simp [hg, hρ0 (s + δ) (by linarith [hs.2])]
  have hz2 : (∫ s in (1:ℝ) - δ..1, g s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℂ)), intervalIntegral.integral_const, smul_zero]
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    simp [hg, hρ1 (s + δ) (by linarith [hs.1])]
  have a1 := intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable (μ := volume) ((0:ℝ) - δ) 0)
    (hgc.intervalIntegrable (μ := volume) 0 (1 - δ))
  have a2 := intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable (μ := volume) (0:ℝ) (1 - δ))
    (hgc.intervalIntegrable (μ := volume) (1 - δ) 1)
  rw [hz1, zero_add] at a1
  rw [hz2, add_zero] at a2
  rw [← a1, a2]

theorem R_ext {f : ℂ → ℂ} {ρ : ℝ → ℂ} {δ : ℝ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hρ : Continuous ρ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hρ0 : ∀ t ≤ δ, ρ t = 0) (hρ1 : ∀ t ≥ 1, ρ t = 0) :
    DifferentiableOn ℂ (fun w => ∫ s in (0:ℝ)..1, f (w + (δ:ℂ) * I + (s:ℂ) * I) * ρ (s + δ))
        {z : ℂ | -δ < z.im} ∧
      ∀ w : ℂ, 0 < w.im → (∫ t in (0:ℝ)..1, f (w + (t:ℂ) * I) * ρ t) =
        ∫ s in (0:ℝ)..1, f (w + (δ:ℂ) * I + (s:ℂ) * I) * ρ (s + δ) := by
  have him : ∀ w : ℂ, (w + (δ:ℂ) * I).im = w.im + δ := by intro w; simp
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hw' : -δ < w.im := hw
    have hu : 0 < (w + (δ:ℂ) * I).im := by rw [him]; linarith
    have h := primitive_hasDerivAt hf (hρ.comp (continuous_add_right δ)) (w + (δ:ℂ) * I) hu
    have hg : DifferentiableAt ℂ (fun x : ℂ => x + (δ:ℂ) * I) w := by fun_prop
    exact (h.differentiableAt.comp w hg).differentiableWithinAt
  · have hu : 0 < (w + (δ:ℂ) * I).im := by rw [him]; linarith
    have := shift_eq hf.continuousOn hρ hδ hδ1 hρ0 hρ1 hu
    simpa only [add_sub_cancel_right] using this

end C4R4m3b
end C4R4m3bpart

section C4R4m3ipart
namespace C4R4m3i
open MeasureTheory Set Complex Function
open scoped ENNReal Interval

variable {f : ℝ → ℂ → ℂ} {ρ : ℝ → ℂ} {δ : ℝ}

/-- R(a,w) = ∫_{(0,1]} 1_{Im>0}(w+(δ+s)I) · f(a, w+(δ+s)I) · ρ(s+δ) ds (the cut makes it globally
  jointly measurable; on Im w > -δ the cut is invisible, see `Rcut_eq_Ioc`, `Rcut_eq`). -/
noncomputable def Rcut (f : ℝ → ℂ → ℂ) (ρ : ℝ → ℂ) (δ : ℝ) (a : ℝ) (w : ℂ) : ℂ :=
  ∫ s in Ioc (0:ℝ) 1, {z : ℂ | 0 < z.im}.indicator (f a) (w + ((δ + s : ℝ) : ℂ) * I) * ρ (s + δ)

theorem Rcut_measurable
    (hfm : StronglyMeasurable (uncurry fun a w => {w : ℂ | 0 < w.im}.indicator (f a) w))
    (hρm : Measurable ρ) : StronglyMeasurable (uncurry (Rcut f ρ δ)) := by
  have hmap : Measurable (fun p : (ℝ × ℂ) × ℝ => (p.1.1, p.1.2 + ((δ + p.2 : ℝ) : ℂ) * I)) := by
    fun_prop
  have hg : StronglyMeasurable (fun p : (ℝ × ℂ) × ℝ =>
      {z : ℂ | 0 < z.im}.indicator (f p.1.1) (p.1.2 + ((δ + p.2 : ℝ) : ℂ) * I) * ρ (p.2 + δ)) :=
    ((hfm.measurable.comp hmap).mul (hρm.comp (measurable_snd.add_const δ))).stronglyMeasurable
  exact hg.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) 1))

theorem Rcut_eq_Ioc (a : ℝ) {w : ℂ} (hw : -δ < w.im) :
    Rcut f ρ δ a w = ∫ s in Ioc (0:ℝ) 1, f a (w + ((δ + s : ℝ) : ℂ) * I) * ρ (s + δ) := by
  simp only [Rcut]
  refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
  have him : (w + ((δ + s : ℝ) : ℂ) * I).im = w.im + (δ + s) := by simp
  have hpos : (w + ((δ + s : ℝ) : ℂ) * I) ∈ {z : ℂ | 0 < z.im} := by
    show 0 < (w + ((δ + s : ℝ) : ℂ) * I).im
    rw [him]; linarith [hs.1]
  simp only [indicator_of_mem hpos]

theorem Rcut_eq (a : ℝ) {w : ℂ} (hw : -δ < w.im) :
    Rcut f ρ δ a w = ∫ s in (0:ℝ)..1, f a (w + (δ:ℂ) * I + (s:ℂ) * I) * ρ (s + δ) := by
  rw [Rcut_eq_Ioc a hw, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_)
  have he : w + ((δ + s : ℝ) : ℂ) * I = w + (δ:ℂ) * I + (s:ℂ) * I := by push_cast; ring
  simp only [he]

/-- the clamped iterated primitive H_k of R on the window box Q_n = [-(n+1), n+1] ×ℂ [-δ/2, 1], base point 0. -/
noncomputable abbrev Hk (f : ℝ → ℂ → ℂ) (ρ : ℝ → ℂ) (δ n : ℝ) (k : ℕ) : ℝ → ℂ → ℂ :=
  C4a.iterPrim (fun a w => Rcut f ρ δ a (C4a2.clamp (-(n + 1)) (n + 1) (-(δ / 2)) 1 w)) 0 k

/-- c4.M3 (rest of Meta step 3), per-window exponent only (ONE window n with ONE exponent M):
  R = Rcut (the ρ-weighted vertical primitive, ρ = 0 off (δ,1)) is holomorphic in w on Im w > -δ, equals
  ∫_0^1 f(a, w+tI) ρ(t) dt for Im w > 0, is jointly strongly measurable in (a,w), and is L^1_a-bounded on the
  window box Q_n; and for EVERY k the iterated primitive H_k (so H = H_L and H' = H_{L-1}) is jointly strongly
  measurable in (a,w), continuous in w, a genuine primitive (H_{k+1})' = H_k on the open box, and L^1_a-bounded
  on Q_n by B0 · |Q_n-perimeter-part|^k with B0 = K0 (δ/2)^{-M} Cρ. -/
theorem c4_M3 {S : Set ℝ} {Cρ K0 n : ℝ} {M : ℕ}
    (hfm : StronglyMeasurable (uncurry fun a w => {w : ℂ | 0 < w.im}.indicator (f a) w))
    (hf : ∀ a, DifferentiableOn ℂ (f a) {z : ℂ | 0 < z.im})
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : Continuous ρ) (hρb : ∀ t, ‖ρ t‖ ≤ Cρ)
    (hρ0 : ∀ t ≤ δ, ρ t = 0) (hρ1 : ∀ t ≥ 1, ρ t = 0) (hK0 : 0 ≤ K0) (hn : 0 ≤ n)
    (hA : ∀ z : ℂ, -(n + 1) ≤ z.re → z.re ≤ n + 1 → 0 < z.im → z.im ≤ 2 →
      ∫⁻ a in S, ‖f a z‖ₑ ≤ ENNReal.ofReal (K0 * (z.im ^ M)⁻¹)) :
    (∀ a, DifferentiableOn ℂ (Rcut f ρ δ a) {z : ℂ | -δ < z.im}) ∧
    (∀ a, ∀ w : ℂ, 0 < w.im → (∫ t in (0:ℝ)..1, f a (w + (t:ℂ) * I) * ρ t) = Rcut f ρ δ a w) ∧
    StronglyMeasurable (uncurry (Rcut f ρ δ)) ∧
    (∀ w ∈ Icc (-(n + 1)) (n + 1) ×ℂ Icc (-(δ / 2)) 1,
      ∫⁻ a in S, ‖Rcut f ρ δ a w‖ₑ ≤ ENNReal.ofReal (K0 * ((δ / 2) ^ M)⁻¹ * Cρ)) ∧
    ∀ k : ℕ,
      StronglyMeasurable (uncurry (Hk f ρ δ n k)) ∧
      (∀ a, Continuous (Hk f ρ δ n k a)) ∧
      (∀ a, ∀ w ∈ Ioo (-(n + 1)) (n + 1) ×ℂ Ioo (-(δ / 2)) 1,
        HasDerivAt (Hk f ρ δ n (k + 1) a) (Hk f ρ δ n k a w) w) ∧
      (∀ p ∈ Icc (-(n + 1)) (n + 1) ×ℂ Icc (-(δ / 2)) 1,
        ∫⁻ a in S, ‖Hk f ρ δ n k a p‖ₑ ≤
          ENNReal.ofReal (K0 * ((δ / 2) ^ M)⁻¹ * Cρ) *
            (ENNReal.ofReal (((n + 1) - (-(n + 1))) + (1 - (-(δ / 2)))))  ^ k) := by
  have hRd : ∀ a, DifferentiableOn ℂ (Rcut f ρ δ a) {z : ℂ | -δ < z.im} := fun a =>
    (C4R4m3b.R_ext (hf a) hρ hδ0 hδ1 hρ0 hρ1).1.congr (fun w hw => Rcut_eq a hw)
  have hagree : ∀ a, ∀ w : ℂ, 0 < w.im →
      (∫ t in (0:ℝ)..1, f a (w + (t:ℂ) * I) * ρ t) = Rcut f ρ δ a w := fun a w hw =>
    ((C4R4m3b.R_ext (hf a) hρ hδ0 hδ1 hρ0 hρ1).2 w hw).trans (Rcut_eq a (by linarith)).symm
  have hmeas : StronglyMeasurable (uncurry (Rcut f ρ δ)) := Rcut_measurable hfm hρ.measurable
  have hbound : ∀ w ∈ Icc (-(n + 1)) (n + 1) ×ℂ Icc (-(δ / 2)) 1,
      ∫⁻ a in S, ‖Rcut f ρ δ a w‖ₑ ≤ ENNReal.ofReal (K0 * ((δ / 2) ^ M)⁻¹ * Cρ) := by
    intro w hw
    rw [mem_reProdIm] at hw
    have hwim : -δ < w.im := by linarith [hw.2.1]
    have hR : ∀ a, Rcut f ρ δ a w =
        ∫ s in Ioc (0:ℝ) 1, f a (w + ((δ + s : ℝ) : ℂ) * I) * ρ (s + δ) := fun a => Rcut_eq_Ioc a hwim
    simp_rw [hR]
    exact C4R4m3e.R_l1_bound hfm hδ0 hρ.measurable hρb (fun t ht => hρ1 t ht) hK0 hA
      hw.1.1 hw.1.2 hw.2.1 hw.2.2
  have hQsub : Icc (-(n + 1)) (n + 1) ×ℂ Icc (-(δ / 2)) 1 ⊆ {z : ℂ | -δ < z.im} := by
    intro z hz
    rw [mem_reProdIm] at hz
    show -δ < z.im
    linarith [hz.2.1]
  have hQsub' : Ioo (-(n + 1)) (n + 1) ×ℂ Ioo (-(δ / 2)) 1 ⊆ {z : ℂ | -δ < z.im} := by
    intro z hz
    rw [mem_reProdIm] at hz
    show -δ < z.im
    linarith [hz.2.1]
  have hc0 : (0:ℂ) ∈ Ioo (-(n + 1)) (n + 1) ×ℂ Ioo (-(δ / 2)) 1 := by
    rw [mem_reProdIm]
    simp only [zero_re, zero_im, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨hRd, hagree, hmeas, hbound, fun k => ?_⟩
  exact C4R4m3h.H_bundle (by linarith) (by linarith) hmeas
    (fun a => (hRd a).continuousOn.mono hQsub) (fun a => (hRd a).mono hQsub') hc0 hbound k

end C4R4m3i
end C4R4m3ipart

#print axioms C4R4m3i.c4_M3
