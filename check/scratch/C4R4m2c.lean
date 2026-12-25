import Mathlib
open MeasureTheory Filter Set Complex Topology Metric
open scoped Interval

/-! R4, Meta step 2, weight facts for ψ = t^n/n!·η (η = 1 on Iio δ, η = 0 on Ioi s, s < 1):
  ψs k := iteratedDeriv k ψ satisfies the hypotheses of C4R4m2.iter_ibp_top, and
  the remainder weight ψs (n+1) vanishes on Iio δ (so R only sees f at height ≥ δ). -/
namespace C4R4m2c

theorem iteratedDeriv_eqOn_open {g₁ g₂ : ℝ → ℂ} {S : Set ℝ} (hS : IsOpen S) (h : EqOn g₁ g₂ S) :
    ∀ k : ℕ, EqOn (iteratedDeriv k g₁) (iteratedDeriv k g₂) S := by
  intro k
  induction k with
  | zero => simpa [iteratedDeriv_zero] using h
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv k g₁ =ᶠ[𝓝 t] iteratedDeriv k g₂ := by
      filter_upwards [hS.mem_nhds ht] with x hx using ih hx
    exact hev.deriv_eq

theorem pow_div_fact_hasDerivAt (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s:ℂ) ^ (m+1) / ((m+1).factorial : ℂ))
      ((t:ℂ) ^ m / (m.factorial : ℂ)) t := by
  have h := ((hasDerivAt_pow (m+1) (t:ℂ)).div_const (((m+1).factorial : ℕ) : ℂ)).comp_ofReal
  convert h using 1
  have h1 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2 : ((m:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

theorem iteratedDeriv_pow_div_fact (n : ℕ) :
    ∀ k ≤ n, iteratedDeriv k (fun s : ℝ => (s:ℂ) ^ n / (n.factorial : ℂ)) =
      fun s : ℝ => (s:ℂ) ^ (n-k) / ((n-k).factorial : ℂ) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [iteratedDeriv_succ, ih (by omega)]
    funext t
    have e : n - k = (n - (k+1)) + 1 := by omega
    rw [e]
    exact (pow_div_fact_hasDerivAt (n - (k+1)) t).deriv

theorem weight_facts {η : ℝ → ℂ} (hη : ContDiff ℝ ⊤ η) {δ s : ℝ}
    (hδ : 0 < δ) (hs : s < 1) (hη0 : EqOn η (fun _ => 1) (Iio δ)) (hη1 : EqOn η (fun _ => 0) (Ioi s))
    (n : ℕ) :
    let ψs : ℕ → ℝ → ℂ := fun k => iteratedDeriv k (fun t : ℝ => (t:ℂ) ^ n / (n.factorial : ℂ) * η t)
    (∀ k t, HasDerivAt (ψs k) (ψs (k+1) t) t) ∧ (∀ k, ψs k 1 = 0) ∧
      (∀ j < n, ψs j 0 = 0) ∧ ψs n 0 = 1 ∧ EqOn (ψs (n+1)) (fun _ => 0) (Iio δ) := by
  intro ψs
  set ψ : ℝ → ℂ := fun t : ℝ => (t:ℂ) ^ n / (n.factorial : ℂ) * η t with hψdef
  have hψc : ContDiff ℝ ⊤ ψ := by
    have : ContDiff ℝ ⊤ (fun t : ℝ => (t:ℂ) ^ n / (n.factorial : ℂ)) :=
      ((ofRealCLM.contDiff).pow n).div_const _
    exact this.mul hη
  have hpoly : EqOn ψ (fun t : ℝ => (t:ℂ) ^ n / (n.factorial : ℂ)) (Iio δ) := by
    intro t ht; simp [hψdef, hη0 ht]
  have hzero : EqOn ψ (fun _ => (0:ℂ)) (Ioi s) := by
    intro t ht; simp [hψdef, hη1 ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k t
    have hd : Differentiable ℝ (iteratedDeriv k ψ) :=
      hψc.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)
    have := (hd t).hasDerivAt
    rw [← iteratedDeriv_succ] at this
    exact this
  · intro k
    have h := iteratedDeriv_eqOn_open isOpen_Ioi hzero k (show (1:ℝ) ∈ Ioi s from hs)
    show iteratedDeriv k ψ 1 = 0
    rw [h]; simp [iteratedDeriv_const]
  · intro j hj
    have h := iteratedDeriv_eqOn_open isOpen_Iio hpoly j (show (0:ℝ) ∈ Iio δ from hδ)
    show iteratedDeriv j ψ 0 = 0
    rw [h, iteratedDeriv_pow_div_fact n j hj.le]
    have : n - j ≠ 0 := by omega
    simp [this]
  · have h := iteratedDeriv_eqOn_open isOpen_Iio hpoly n (show (0:ℝ) ∈ Iio δ from hδ)
    show iteratedDeriv n ψ 0 = 1
    rw [h, iteratedDeriv_pow_div_fact n n le_rfl]
    simp
  · intro t ht
    have h := iteratedDeriv_eqOn_open isOpen_Iio hpoly (n+1) ht
    show iteratedDeriv (n+1) ψ t = 0
    rw [h, iteratedDeriv_succ, iteratedDeriv_pow_div_fact n n le_rfl]
    simp

end C4R4m2c

#print axioms C4R4m2c.weight_facts
