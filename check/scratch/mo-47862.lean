import Mathlib

/-!
# Switching between consecutive iterates

Source: https://mathoverflow.net/questions/47862/functions-which-form-continuous-curve-with-its-own-iterations

For a continuous real function `f`, a graph that follows the `n`th iterate
to the left of `c` and the `(n+1)`st to the right is continuous at `c`
exactly when `f^[n] c` is a fixed point of `f`.

For the first example in the question, let
`f x = -2 cos (sqrt 2 * arccos ((x - 1) / 2)) + 1`.
At `c = 1 + 2 cos (π / sqrt 2)`, the fourth iterate on the left
and the third iterate on the right form a continuous graph, but the
joined graph as a function of the horizontal coordinate is not
differentiable at `c`. This is the switch examined in the second answer.
-/

namespace OMA.S_mo_47862

/-- Follow the graph of `g` before `c` and the graph of `h` from `c` onward. -/
noncomputable def splice (g h : ℝ → ℝ) (c x : ℝ) : ℝ :=
  if x < c then g x else h x

noncomputable def trigMap (x : ℝ) : ℝ :=
  -2 * Real.cos (Real.sqrt 2 * Real.arccos ((x - 1) / 2)) + 1

noncomputable def switchPoint : ℝ :=
  1 + 2 * Real.cos (Real.pi / Real.sqrt 2)

theorem main :
    (∀ (f : ℝ → ℝ), Continuous f → ∀ (n : ℕ) (c : ℝ),
      ContinuousAt (splice (f^[n]) (f^[n + 1]) c) c ↔ f (f^[n] c) = f^[n] c) ∧
    ContinuousAt (splice (trigMap^[4]) (trigMap^[3]) switchPoint) switchPoint ∧
    ¬ DifferentiableAt ℝ (splice (trigMap^[4]) (trigMap^[3]) switchPoint) switchPoint := by
  sorry


theorem splice_cont_aux (g h : ℝ → ℝ) (c : ℝ) (hg : ContinuousAt g c) (hh : ContinuousAt h c)
    (he : g c = h c) : ContinuousAt (splice g h c) c := by
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · refine hg.continuousWithinAt.congr (fun x hx => ?_) ?_
    · unfold splice
      rcases (Set.mem_Iic.mp hx).lt_or_eq with hlt | heq
      · rw [if_pos hlt]
      · rw [if_neg (by rw [heq]; exact lt_irrefl c), heq, he]
    · unfold splice
      rw [if_neg (lt_irrefl c), he]
  · refine hh.continuousWithinAt.congr (fun x hx => ?_) ?_
    · unfold splice
      rw [if_neg (not_lt.mpr (Set.mem_Ici.mp hx))]
    · unfold splice
      rw [if_neg (lt_irrefl c)]

theorem main_proof : type_of% @main := by
  have part1 : ∀ (f : ℝ → ℝ), Continuous f → ∀ (n : ℕ) (c : ℝ),
      ContinuousAt (splice (f^[n]) (f^[n + 1]) c) c ↔ f (f^[n] c) = f^[n] c := by
    intro f hf n c
    have hcn : ContinuousAt (f^[n]) c := (hf.iterate n).continuousAt
    have hcn1 : ContinuousAt (f^[n + 1]) c := (hf.iterate (n + 1)).continuousAt
    rw [← Function.iterate_succ_apply' f n c]
    constructor
    · intro hc
      have t1 : Filter.Tendsto (splice (f^[n]) (f^[n + 1]) c) (nhdsWithin c (Set.Iio c))
          (nhds (f^[n] c)) := by
        refine (hcn.continuousWithinAt (s := Set.Iio c)).tendsto.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        unfold splice
        rw [if_pos (Set.mem_Iio.mp hx)]
      have hval : splice (f^[n]) (f^[n + 1]) c c = f^[n + 1] c := by
        unfold splice
        rw [if_neg (lt_irrefl c)]
      have t2 := (hc.continuousWithinAt (s := Set.Iio c)).tendsto
      rw [hval] at t2
      exact tendsto_nhds_unique t2 t1
    · intro he
      exact splice_cont_aux _ _ c hcn hcn1 he.symm
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq0 := Real.sqrt_nonneg 2
  have hlo : (1.41:ℝ) < Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 < 1.42 := by nlinarith
  have hpl := Real.pi_gt_d2
  have hph := Real.pi_lt_d2
  have key : ∀ φ, 0 ≤ φ → φ ≤ Real.pi →
      trigMap (1 + 2 * Real.cos φ) = 1 - 2 * Real.cos (Real.sqrt 2 * φ) := by
    intro φ h0 h1
    unfold trigMap
    rw [show (1 + 2 * Real.cos φ - 1) / 2 = Real.cos φ by ring, Real.arccos_cos h0 h1]
    ring
  obtain ⟨θ0, hθ0def⟩ : ∃ θ0 : ℝ, θ0 = Real.pi / Real.sqrt 2 := ⟨_, rfl⟩
  have hθ0 : Real.sqrt 2 * θ0 = Real.pi := by
    rw [hθ0def]
    field_simp
  have hθ0pos : 0 < θ0 := by rw [hθ0def]; positivity
  have hθ0lo : 2.2 < θ0 := by nlinarith [mul_pos (sub_pos.2 hhi) hθ0pos]
  have hθ0hi : θ0 < 2.24 := by nlinarith [mul_pos (sub_pos.2 hlo) hθ0pos]
  obtain ⟨θs, hθs⟩ : ∃ θs : ℝ, θs = Real.sqrt 2 * Real.pi - Real.pi := ⟨_, rfl⟩
  have hθslo : 1.28 < θs := by
    rw [hθs]
    nlinarith [mul_pos (sub_pos.2 hlo) (sub_pos.2 hpl), mul_pos (sub_pos.2 hhi) (sub_pos.2 hph),
      mul_pos (sub_pos.2 hhi) (sub_pos.2 hpl), mul_pos (sub_pos.2 hlo) (sub_pos.2 hph)]
  have hθshi : θs < 1.34 := by
    rw [hθs]
    nlinarith [mul_pos (sub_pos.2 hlo) (sub_pos.2 hpl), mul_pos (sub_pos.2 hhi) (sub_pos.2 hph),
      mul_pos (sub_pos.2 hhi) (sub_pos.2 hpl), mul_pos (sub_pos.2 hlo) (sub_pos.2 hph)]
  have F : ∀ s : ℝ, |s| ≤ 1/4 →
      trigMap^[3] (1 + 2 * Real.cos (θ0 + s)) =
        1 + 2 * Real.cos (θs - 2 * Real.sqrt 2 * |s|) ∧
      trigMap^[4] (1 + 2 * Real.cos (θ0 + s)) = 1 + 2 * Real.cos (θs + 4 * |s|) := by
    intro s hs
    have ha0 := abs_nonneg s
    have hsl : -(1/4) ≤ s := by linarith [neg_abs_le s]
    have hsu : s ≤ 1/4 := by linarith [le_abs_self s]
    have hb := mul_le_mul_of_nonneg_right hhi.le ha0
    have hc : Real.cos (Real.sqrt 2 * |s|) = Real.cos (Real.sqrt 2 * s) := by
      rcases abs_choice s with h | h <;> rw [h]
      rw [mul_neg, Real.cos_neg]
    have h1 : trigMap (1 + 2 * Real.cos (θ0 + s)) = 1 + 2 * Real.cos (Real.sqrt 2 * |s|) := by
      rw [key _ (by linarith) (by linarith), mul_add, hθ0,
        show Real.pi + Real.sqrt 2 * s = Real.sqrt 2 * s + Real.pi by ring, Real.cos_add_pi, hc]
      ring
    have h2 : trigMap (1 + 2 * Real.cos (Real.sqrt 2 * |s|)) =
        1 + 2 * Real.cos (Real.pi - 2 * |s|) := by
      rw [key _ (by positivity) (by nlinarith), ← mul_assoc, hs2, Real.cos_pi_sub]
      ring
    have h3 : trigMap (1 + 2 * Real.cos (Real.pi - 2 * |s|)) =
        1 + 2 * Real.cos (θs - 2 * Real.sqrt 2 * |s|) := by
      rw [key _ (by linarith) (by linarith),
        show θs - 2 * Real.sqrt 2 * |s| = Real.sqrt 2 * (Real.pi - 2 * |s|) - Real.pi by
          rw [hθs]; ring, Real.cos_sub_pi]
      ring
    have h4 : trigMap (1 + 2 * Real.cos (θs - 2 * Real.sqrt 2 * |s|)) =
        1 + 2 * Real.cos (θs + 4 * |s|) := by
      rw [key _ (by nlinarith) (by nlinarith),
        show θs + 4 * |s| = Real.pi - Real.sqrt 2 * (θs - 2 * Real.sqrt 2 * |s|) by
          rw [hθs]; linear_combination (Real.pi - 2 * |s|) * hs2, Real.cos_pi_sub]
      ring
    refine ⟨?_, ?_⟩
    · show trigMap (trigMap (trigMap (1 + 2 * Real.cos (θ0 + s)))) = _
      rw [h1, h2, h3]
    · show trigMap (trigMap (trigMap (trigMap (1 + 2 * Real.cos (θ0 + s))))) = _
      rw [h1, h2, h3, h4]
  have hc : switchPoint = 1 + 2 * Real.cos (θ0 + 0) := by
    simp only [add_zero, hθ0def, switchPoint]
  have e3 : trigMap^[3] switchPoint = 1 + 2 * Real.cos θs := by
    rw [hc, (F 0 (by norm_num)).1]
    simp
  have e4 : trigMap^[4] switchPoint = 1 + 2 * Real.cos θs := by
    rw [hc, (F 0 (by norm_num)).2]
    simp
  have hcont : Continuous trigMap := by
    unfold trigMap
    first
    | fun_prop
    | exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
        (Real.continuous_arccos.comp ((continuous_id.sub continuous_const).div_const 2))))).add
        continuous_const
  have part2 : ContinuousAt (splice (trigMap^[4]) (trigMap^[3]) switchPoint) switchPoint :=
    splice_cont_aux _ _ _ (hcont.iterate 4).continuousAt (hcont.iterate 3).continuousAt
      (e4.trans e3.symm)
  have part3 : ¬ DifferentiableAt ℝ (splice (trigMap^[4]) (trigMap^[3]) switchPoint)
      switchPoint := by
    intro hd
    let x : ℝ → ℝ := fun s => 1 + 2 * Real.cos (θ0 + s)
    have hx0 : x 0 = switchPoint := hc.symm
    have hd' : DifferentiableAt ℝ (splice (trigMap^[4]) (trigMap^[3]) switchPoint) (x 0) := by
      rw [hx0]; exact hd
    have hxd : DifferentiableAt ℝ x 0 := by
      show DifferentiableAt ℝ (fun s => 1 + 2 * Real.cos (θ0 + s)) 0
      fun_prop
    have hG := (hd'.comp 0 hxd).hasDerivAt
    have hG0 : (splice (trigMap^[4]) (trigMap^[3]) switchPoint ∘ x) 0 =
        1 + 2 * Real.cos θs := by
      show splice (trigMap^[4]) (trigMap^[3]) switchPoint (x 0) = _
      rw [hx0]
      unfold splice
      rw [if_neg (lt_irrefl _), e3]
    have hA := ((((hasDerivAt_id' (0:ℝ)).const_mul 4).const_add θs).cos.const_mul 2).const_add 1
    have hB := ((((hasDerivAt_id' (0:ℝ)).const_mul (2 * Real.sqrt 2)).const_add θs).cos.const_mul
      2).const_add 1
    have hGA : HasDerivWithinAt (splice (trigMap^[4]) (trigMap^[3]) switchPoint ∘ x)
        (2 * (-Real.sin (θs + 4 * 0) * (4 * 1))) (Set.Ioi 0) 0 := by
      refine hA.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hG0]; simp)
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)] with s hs
      have hlt : x s < switchPoint := by
        rw [hc]
        show 1 + 2 * Real.cos (θ0 + s) < 1 + 2 * Real.cos (θ0 + 0)
        have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := θ0 + 0) (y := θ0 + s) (by linarith)
          (by linarith [hs.2]) (by linarith [hs.1])
        linarith
      show splice (trigMap^[4]) (trigMap^[3]) switchPoint (x s) = _
      unfold splice
      rw [if_pos hlt, (F s (by rw [abs_of_pos hs.1]; linarith [hs.2])).2, abs_of_pos hs.1]
    have hGB : HasDerivWithinAt (splice (trigMap^[4]) (trigMap^[3]) switchPoint ∘ x)
        (2 * (-Real.sin (θs + 2 * Real.sqrt 2 * 0) * (2 * Real.sqrt 2 * 1))) (Set.Iio 0) 0 := by
      refine hB.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hG0]; simp)
      filter_upwards [Ioo_mem_nhdsLT (show (-(1/4):ℝ) < 0 by norm_num)] with s hs
      have hgt : ¬ x s < switchPoint := by
        rw [hc, not_lt]
        show 1 + 2 * Real.cos (θ0 + 0) ≤ 1 + 2 * Real.cos (θ0 + s)
        have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := θ0 + s) (y := θ0 + 0) (by linarith [hs.1])
          (by linarith) (by linarith [hs.2])
        linarith
      show splice (trigMap^[4]) (trigMap^[3]) switchPoint (x s) = _
      unfold splice
      rw [if_neg hgt, (F s (by rw [abs_of_neg hs.2]; linarith [hs.1])).1, abs_of_neg hs.2,
        show θs - 2 * Real.sqrt 2 * -s = θs + 2 * Real.sqrt 2 * s by ring]
    have hL1 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi 0) hG.hasDerivWithinAt hGA
    have hL2 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iio 0) hG.hasDerivWithinAt hGB
    have hsa : Real.sin (θs + 4 * 0) = Real.sin θs := by simp
    have hsb : Real.sin (θs + 2 * Real.sqrt 2 * 0) = Real.sin θs := by simp
    rw [hsa] at hL1
    rw [hsb] at hL2
    have hsin : 0 < Real.sin θs := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hlt2 : Real.sqrt 2 < 2 := by linarith
    nlinarith [mul_pos (sub_pos.2 hlt2) hsin]
  exact ⟨part1, part2, part3⟩

#print axioms main_proof

end OMA.S_mo_47862
