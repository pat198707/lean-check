import Mathlib
/-! Q7 step E (Session 30/31 scratch, NOT a reduction, not submitted): bridge `Points 1` ≃ ℝ × Space.
Local abbrevs are definitional copies of the statement's `Spacetime`, `Space`, `Points 1`, `time`, `spatial`. -/
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Q7E
abbrev S4 := EuclideanSpace ℝ (Fin 4)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev P1 := PiLp 2 (fun _ : Fin 1 => S4)
def time4 (y : S4) : ℝ := y.ofLp (Fin.last 3)
def spatial4 (y : S4) : E3 := WithLp.toLp 2 fun i : Fin 3 => y.ofLp i.castSucc

def p1Iso : P1 ≃ₗᵢ[ℝ] S4 :=
  { toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 1 → S4)).trans (LinearEquiv.funUnique (Fin 1) ℝ S4)
    norm_map' := by
      intro x
      first
        | simp [PiLp.norm_eq_of_L2, LinearEquiv.funUnique]
        | (rw [PiLp.norm_eq_of_L2]; simp [LinearEquiv.funUnique, Real.sqrt_sq (norm_nonneg _)]) }

theorem p1Iso_apply (x : P1) : p1Iso x = x.ofLp 0 := rfl

theorem p1_mp : MeasurePreserving (fun x : P1 => x.ofLp 0) := p1Iso.measurePreserving

def Φ : P1 ≃ᵐ ℝ × E3 :=
  (p1Iso.toHomeomorph.toMeasurableEquiv).trans
   (((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3))).trans
     (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))))

theorem Φ_mp : MeasurePreserving Φ := by
  have h0 : MeasurePreserving (p1Iso.toHomeomorph.toMeasurableEquiv) := p1Iso.measurePreserving
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))
  exact h3.comp (h2.comp (h1.comp h0))

theorem hsa3 (i : Fin 3) : (3 : Fin 4).succAbove i = i.castSucc := by
  first
    | exact Fin.succAbove_last_apply i
    | (rw [show (3 : Fin 4) = Fin.last 3 from rfl]; exact Fin.succAbove_last_apply i)
    | (ext; simp [Fin.succAbove, Fin.lt_def]; omega)

theorem Φ_apply (x : P1) : Φ x = (time4 (x.ofLp 0), spatial4 (x.ofLp 0)) := by
  refine Prod.ext rfl ?_
  first
    | (simp [Φ, spatial4, p1Iso, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr, Fin.removeNth, hsa3]; done)
    | (simp [Φ, spatial4, p1Iso, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr]
       first
         | (funext i; simp only [Fin.removeNth]; exact congrArg (x.ofLp 0).ofLp (Fin.succAbove_last_apply i))
         | (funext i; exact congrArg (x.ofLp 0).ofLp (hsa3 i))
         | (ext i; simp [Fin.removeNth, hsa3]))
    | (ext i; simp [Φ, spatial4, p1Iso, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr, Fin.removeNth, hsa3])

/-- E: integrals over `Points 1` against (time, spatial) of the single point are integrals over ℝ × Space. -/
theorem integral_P1 (f : ℝ × E3 → ℂ) :
    ∫ x : P1, f (time4 (x.ofLp 0), spatial4 (x.ofLp 0)) = ∫ p, f p := by
  rw [← Φ_mp.integral_comp' f]
  simp only [Φ_apply]

/-- E': a C_c^∞ function on ℝ × Space pulled back to spacetime is a Schwartz test. -/
def ψlin : S4 ≃ₗ[ℝ] ℝ × E3 where
  toFun y := (time4 y, spatial4 y)
  invFun p := WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => p.2.ofLp i) p.1)
  map_add' a b := Prod.ext (by simp [time4]) (by ext i; simp [spatial4])
  map_smul' c a := Prod.ext (by simp [time4]) (by ext i; simp [spatial4])
  left_inv y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · first
        | (simp only [time4, spatial4]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
        | (simp [time4, spatial4, Fin.snoc])
        | (simp [time4, spatial4]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
    · simp [time4, spatial4]
  right_inv p := Prod.ext (by
      first
        | (simp only [time4]; exact Fin.snoc_last (α := fun _ => ℝ) _ _)
        | (simp [time4, Fin.snoc])
        | (simp [time4]; exact Fin.snoc_last (α := fun _ => ℝ) _ _))
    (by ext i; simp [spatial4])

def ψL : S4 ≃L[ℝ] ℝ × E3 := ψlin.toContinuousLinearEquiv

theorem ψL_apply (y : S4) : ψL y = (time4 y, spatial4 y) := rfl

def pullTest (g : ℝ × E3 → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : SchwartzMap S4 ℂ :=
  HasCompactSupport.toSchwartzMap (f := g ∘ ψL) (hc.comp_homeomorph ψL.toHomeomorph)
    (hg.comp ψL.contDiff)

theorem pullTest_apply (g : ℝ × E3 → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (y : S4) :
    pullTest g hg hc y = g (time4 y, spatial4 y) := by
  rw [← ψL_apply]; rfl

end Q7E
#print axioms Q7E.integral_P1
#print axioms Q7E.pullTest_apply
#print axioms Q7E.Φ_mp
#print axioms Q7E.ψL
