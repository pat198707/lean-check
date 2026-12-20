import Mathlib
/-! # C4zr: regrouping a 2-point time × space integral (camp 3, pure Mathlib)

`((a, b), (c, d)) ↦ ((a, c), (b, d))` is measure preserving between products of s-finite measures, so
`∫ over (A × B) × (C × D)` = `∫ over (A × C)` of `∫ over (B × D)`. With `A = C = ℝ` (times τ0, τ1) and
`B = D = space` (s0, s1) this regroups the two-point integral into the outer time integral and the inner
spatial smearing (paper map item 4). The four-factor shuffle is not a `MeasurableEquiv` in the pin
(only `Equiv.prodProdProdComm` and its topological / algebraic versions exist). -/

open MeasureTheory

namespace C4zr

variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]

/-- `((a, b), (c, d)) ↦ ((a, c), (b, d))` as a measurable equivalence. -/
def shuffle : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) where
  toFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd)
  measurable_invFun :=
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd)

lemma shuffle_symm_apply (τ : A × C) (s : B × D) :
    (shuffle : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D)).symm (τ, s) = ((τ.1, s.1), (τ.2, s.2)) := rfl

/-- **The shuffle is measure preserving.** -/
theorem measurePreserving_shuffle (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (shuffle : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 : MeasurePreserving
      (Prod.map (id : A → A) (MeasurableEquiv.prodAssoc (α := B) (β := C) (γ := D)).symm)
      (μa.prod (μb.prod (μc.prod μd))) (μa.prod ((μb.prod μc).prod μd)) :=
    (MeasurePreserving.id μa).prod ((measurePreserving_prodAssoc μb μc μd).symm _)
  have h3 : MeasurePreserving
      (Prod.map (id : A → A) (Prod.map (Prod.swap : B × C → C × B) (id : D → D)))
      (μa.prod ((μb.prod μc).prod μd)) (μa.prod ((μc.prod μb).prod μd)) :=
    (MeasurePreserving.id μa).prod (Measure.measurePreserving_swap.prod (MeasurePreserving.id μd))
  have h4 : MeasurePreserving
      (Prod.map (id : A → A) (MeasurableEquiv.prodAssoc (α := C) (β := B) (γ := D)))
      (μa.prod ((μc.prod μb).prod μd)) (μa.prod (μc.prod (μb.prod μd))) :=
    (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h5 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := A) (β := C) (γ := B × D)).symm
      (μa.prod (μc.prod (μb.prod μd))) ((μa.prod μc).prod (μb.prod μd)) :=
    (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm _
  have h := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  first
    | exact h
    | (convert h using 1; funext q; rfl)

/-- **Regrouping:** a two-point integral over `(A × B) × (C × D)` is the `A × C` integral of the `B × D`
integral. -/
theorem integral_regroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μa : Measure A) (μb : Measure B) (μc : Measure C) (μd : Measure D)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd]
    (G : (A × B) × (C × D) → E) (hG : Integrable G ((μa.prod μb).prod (μc.prod μd))) :
    ∫ q, G q ∂((μa.prod μb).prod (μc.prod μd))
      = ∫ τ, ∫ s, G ((τ.1, s.1), (τ.2, s.2)) ∂(μb.prod μd) ∂(μa.prod μc) := by
  have hmp := (measurePreserving_shuffle μa μb μc μd).symm _
  have hint : Integrable (fun y => G ((shuffle : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D)).symm y))
      ((μa.prod μc).prod (μb.prod μd)) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hG
  rw [← hmp.integral_comp' G, integral_prod _ hint]
  rfl

end C4zr

#print axioms C4zr.measurePreserving_shuffle
#print axioms C4zr.integral_regroup
