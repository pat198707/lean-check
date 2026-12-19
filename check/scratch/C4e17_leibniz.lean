import Mathlib
/-! # C4e17: S2's tensor-test vanishing gives `hzero` on the shear class (camp 3, pure Mathlib)

Standalone. Copied unchanged from the C4e16 file: the needed part of section C4e13 (shear, factorClass,
derivative closure, `deriv_shear`, `iteratedDeriv_add'`) and all of section C4e14 (change of variables
`(a, u) ↦ (a - u, a + u)`). New section C4e17:
* `C4e17.pairing_iteratedDeriv_shear`: if `E` is integrable against, and pairs to zero with, every shear test of
  two factor-class functions, then the same holds for every `u`-derivative `∂^m_u` of every shear test
  (induction on `m` with `∂_u shear f g = shear (-f') g + shear f g'`; no closed Leibniz sum needed).
* `C4e17.hzero_shearClass`: hence the `hzero` hypothesis of C4e13/C4e16 on `shearClass`.
* `C4e17.hzero_of_tensor`: in original coordinates: if `E` is integrable against and vanishes on every tensor test
  `t0(x0) t1(x1)` (factor class), then `E ∘ shear` satisfies `hzero` on `shearClass` for every `m`. -/

open MeasureTheory Set Filter
open scoped ContDiff

section C4e13part
namespace C4e13
/-- Shear tensor test: original-coordinate tensor test `t0(x0) t1(x1)` written in `(a, u)` with
`x0 = a - u`, `x1 = a + u`. -/
def shear (t0 t1 : ℝ → ℝ) : ℝ → ℝ → ℝ := fun a u => t0 (a - u) * t1 (a + u)

/-- A `u`-shifted shear tensor test is again a shear tensor test (with shifted factors). -/
lemma shear_shift (t0 t1 : ℝ → ℝ) (t : ℝ) :
    (fun a u => shear t0 t1 a (u + t)) = shear (fun x => t0 (x - t)) (fun x => t1 (x + t)) := by
  funext a u
  show t0 (a - (u + t)) * t1 (a + (u + t)) = t0 (a - u - t) * t1 (a + u + t)
  rw [show a - (u + t) = a - u - t by ring, show a + (u + t) = a + u + t by ring]

lemma contDiff_shear {t0 t1 : ℝ → ℝ} (h0 : ContDiff ℝ ∞ t0) (h1 : ContDiff ℝ ∞ t1) (a : ℝ) :
    ContDiff ℝ ∞ (shear t0 t1 a) :=
  (h0.comp (contDiff_const.sub contDiff_id)).mul (h1.comp (contDiff_const.add contDiff_id))

/-- Uniform `u`-support of a shear tensor test (independent of `a`). -/
lemma shear_eq_zero_of_notMem {t0 t1 : ℝ → ℝ} {R : ℝ}
    (h0 : ∀ x, x ∉ Icc (-R) R → t0 x = 0) (h1 : ∀ x, x ∉ Icc (-R) R → t1 x = 0)
    (a u : ℝ) (hu : u ∉ Icc (-R) R) : shear t0 t1 a u = 0 := by
  by_cases A : a - u ∈ Icc (-R) R
  · have B : a + u ∉ Icc (-R) R := by
      intro hB; apply hu
      exact ⟨by linarith [A.1, A.2, hB.1, hB.2], by linarith [A.1, A.2, hB.1, hB.2]⟩
    simp only [shear, h1 _ B, mul_zero]
  · simp only [shear, h0 _ A, zero_mul]

/-- Factor class: smooth, vanishing off some `Icc (-R) R`. Closed under translation. -/
def factorClass : Set (ℝ → ℝ) :=
  {f | ContDiff ℝ ∞ f ∧ ∃ R : ℝ, ∀ x, x ∉ Icc (-R) R → f x = 0}

/-- Shear tensor tests built from the factor class. -/
def shearClass : Set (ℝ → ℝ → ℝ) :=
  {Φ | ∃ t0 ∈ factorClass, ∃ t1 ∈ factorClass, Φ = shear t0 t1}

/-! ### C4e14: uniform bound and joint continuity of `∂^m_u shear` (last two conjuncts of testClass) -/

lemma factorClass_deriv {f : ℝ → ℝ} (hf : f ∈ factorClass) : deriv f ∈ factorClass := by
  obtain ⟨hs, R, hR⟩ := hf
  refine ⟨(contDiff_infty_iff_deriv.1 hs).2, R, fun x hx => ?_⟩
  have hopen : IsOpen (Icc (-R) R)ᶜ := isClosed_Icc.isOpen_compl
  have hev : f =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with y hy using hR y hy
  rw [hev.deriv_eq]; simp

lemma factorClass_neg {f : ℝ → ℝ} (hf : f ∈ factorClass) : (fun x => -f x) ∈ factorClass := by
  obtain ⟨hs, R, hR⟩ := hf
  exact ⟨hs.neg, R, fun x hx => by simp [hR x hx]⟩

lemma factorClass_bdd {f : ℝ → ℝ} (hf : f ∈ factorClass) : ∃ C, ∀ x, |f x| ≤ C := by
  obtain ⟨hs, R, hR⟩ := hf
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hs.continuous.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · have := hC x hx; rw [Real.norm_eq_abs] at this; exact le_trans this (le_max_left _ _)
  · rw [hR x hx, abs_zero]; exact le_max_right _ _

lemma deriv_shear {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (a : ℝ) :
    deriv (shear f g a) = fun u => shear (fun x => -deriv f x) g a u + shear f (deriv g) a u := by
  funext u
  have h1 : HasDerivAt (fun u => f (a - u)) (-deriv f (a - u)) u := by
    have := (hf (a - u)).hasDerivAt.comp u ((hasDerivAt_id u).const_sub a)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun u => g (a + u)) (deriv g (a + u)) u := by
    have := (hg (a + u)).hasDerivAt.comp u ((hasDerivAt_id u).const_add a)
    simpa [Function.comp_def] using this
  have hd : HasDerivAt (fun u => f (a - u) * g (a + u))
      (-deriv f (a - u) * g (a + u) + f (a - u) * deriv g (a + u)) u := h1.mul h2
  rw [show shear f g a = fun u => f (a - u) * g (a + u) from rfl, hd.deriv]
  simp only [shear]
  try ring

lemma iteratedDeriv_add' {F G : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun u => F u + G u) x = iteratedDeriv m F x + iteratedDeriv m G x := by
  have hF' : ContDiff ℝ m F := contDiff_infty.1 hF m
  have hG' : ContDiff ℝ m G := contDiff_infty.1 hG m
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [show (fun u => F u + G u) = F + G from rfl]
  first
    | rw [iteratedFDeriv_add_apply hF'.contDiffAt hG'.contDiffAt]; first | rfl | simp
    | rw [iteratedFDeriv_add_apply hF' hG']; first | rfl | simp
    | rw [iteratedFDeriv_add hF' hG']; first | rfl | simp

end C4e13
end C4e13part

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

/-- Vanishing on a tensor test gives vanishing on the corresponding shear test. -/
theorem shear_pairing_eq_zero {E : ℝ × ℝ → ℂ} {t0 t1 : ℝ → ℝ}
    (h : ∫ q : ℝ × ℝ, E q * ((t0 q.1 * t1 q.2 : ℝ) : ℂ) = 0) :
    ∫ p : ℝ × ℝ, E (p.1 - p.2, p.1 + p.2) * ((t0 (p.1 - p.2) * t1 (p.1 + p.2) : ℝ) : ℂ) = 0 := by
  rw [integral_shear_tensor, h, smul_zero]

end C4e14
end C4e14part

section C4e17part
open MeasureTheory Set
namespace C4e17
open C4e13

/-- Vanishing (with integrability) on shear tests of factor-class functions propagates to all `u`-derivatives. -/
theorem pairing_iteratedDeriv_shear {E : ℝ × ℝ → ℂ}
    (hI : ∀ f ∈ factorClass, ∀ g ∈ factorClass,
      Integrable (fun q : ℝ × ℝ => E q * ((shear f g q.1 q.2 : ℝ) : ℂ)))
    (h0 : ∀ f ∈ factorClass, ∀ g ∈ factorClass,
      ∫ q : ℝ × ℝ, E q * ((shear f g q.1 q.2 : ℝ) : ℂ) = 0) :
    ∀ m : ℕ, ∀ f ∈ factorClass, ∀ g ∈ factorClass,
      Integrable (fun q : ℝ × ℝ => E q * ((iteratedDeriv m (shear f g q.1) q.2 : ℝ) : ℂ)) ∧
      ∫ q : ℝ × ℝ, E q * ((iteratedDeriv m (shear f g q.1) q.2 : ℝ) : ℂ) = 0 := by
  intro m
  induction m with
  | zero =>
    intro f hf g hg
    simp only [iteratedDeriv_zero]
    exact ⟨hI f hf g hg, h0 f hf g hg⟩
  | succ m ih =>
    intro f hf g hg
    have hf' := factorClass_neg (factorClass_deriv hf)
    have hg' := factorClass_deriv hg
    have hs : ∀ a u : ℝ, iteratedDeriv (m + 1) (shear f g a) u =
        iteratedDeriv m (shear (fun x => -deriv f x) g a) u + iteratedDeriv m (shear f (deriv g) a) u := by
      intro a u
      rw [iteratedDeriv_succ', deriv_shear (contDiff_infty_iff_deriv.1 hf.1).1
        (contDiff_infty_iff_deriv.1 hg.1).1 a]
      exact iteratedDeriv_add' (contDiff_shear hf'.1 hg.1 a) (contDiff_shear hf.1 hg'.1 a) m u
    have e : (fun q : ℝ × ℝ => E q * ((iteratedDeriv (m + 1) (shear f g q.1) q.2 : ℝ) : ℂ)) =
        fun q : ℝ × ℝ => E q * ((iteratedDeriv m (shear (fun x => -deriv f x) g q.1) q.2 : ℝ) : ℂ) +
          E q * ((iteratedDeriv m (shear f (deriv g) q.1) q.2 : ℝ) : ℂ) := by
      funext q
      rw [hs q.1 q.2]
      push_cast
      ring
    obtain ⟨i1, z1⟩ := ih _ hf' _ hg
    obtain ⟨i2, z2⟩ := ih _ hf _ hg'
    refine ⟨?_, ?_⟩
    · rw [e]; exact i1.add i2
    · rw [e, integral_add i1 i2, z1, z2, add_zero]

/-- The `hzero` hypothesis of C4e13 / C4e16 on the whole shear class. -/
theorem hzero_shearClass {E : ℝ × ℝ → ℂ}
    (hI : ∀ f ∈ factorClass, ∀ g ∈ factorClass,
      Integrable (fun q : ℝ × ℝ => E q * ((shear f g q.1 q.2 : ℝ) : ℂ)))
    (h0 : ∀ f ∈ factorClass, ∀ g ∈ factorClass,
      ∫ q : ℝ × ℝ, E q * ((shear f g q.1 q.2 : ℝ) : ℂ) = 0)
    (m : ℕ) : ∀ Φ ∈ shearClass, ∫ q : ℝ × ℝ, E q * ((iteratedDeriv m (Φ q.1) q.2 : ℝ) : ℂ) = 0 := by
  rintro Φ ⟨t0, ht0, t1, ht1, rfl⟩
  exact (pairing_iteratedDeriv_shear hI h0 m t0 ht0 t1 ht1).2

/-- **Original coordinates.** If `E` is integrable against and vanishes on every tensor test `t0(x0) t1(x1)`
with factor-class `t0, t1` (what S2 gives), then `E ∘ shear` satisfies `hzero` on `shearClass`, for every `m`. -/
theorem hzero_of_tensor {E : ℝ × ℝ → ℂ}
    (hT : ∀ t0 ∈ factorClass, ∀ t1 ∈ factorClass,
      Integrable (fun q : ℝ × ℝ => E q * ((t0 q.1 * t1 q.2 : ℝ) : ℂ)) ∧
      ∫ q : ℝ × ℝ, E q * ((t0 q.1 * t1 q.2 : ℝ) : ℂ) = 0)
    (m : ℕ) : ∀ Φ ∈ shearClass,
      ∫ p : ℝ × ℝ, E (p.1 - p.2, p.1 + p.2) * ((iteratedDeriv m (Φ p.1) p.2 : ℝ) : ℂ) = 0 := by
  refine hzero_shearClass (E := fun p : ℝ × ℝ => E (p.1 - p.2, p.1 + p.2)) ?_ ?_ m
  · intro f hf g hg
    have := C4e14.integrable_comp_shear (hT f hf g hg).1
    first | exact this | simpa only [shear] using this
  · intro f hf g hg
    have := C4e14.shear_pairing_eq_zero (hT f hf g hg).2
    first | exact this | simpa only [shear] using this

end C4e17
end C4e17part

#print axioms C4e14.integral_comp_shear
#print axioms C4e14.shear_pairing_eq_zero
#print axioms C4e17.pairing_iteratedDeriv_shear
#print axioms C4e17.hzero_shearClass
#print axioms C4e17.hzero_of_tensor
