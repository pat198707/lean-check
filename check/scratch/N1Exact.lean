import Mathlib
/-! Session 11 scratch: for n = 1 every height is StrictMono, so height = 0 is admissible in
`Reconstructed.boundary`; the shifted integral is then r-independent and the boundary limit is an
exact identity. Definitions copied from the statement (complexShift, l. 555-558), `time` abstracted. -/
open Filter Topology MeasureTheory

noncomputable section
abbrev P := EuclideanSpace ℝ (Fin 4)
abbrev Pts (n : ℕ) := PiLp 2 (fun _ : Fin n => P)

def complexShift (time : P → ℝ) {n : ℕ} (r : ℝ) (height : Fin n → ℝ) (x : Pts n) : Fin n → ℂ :=
  fun i ↦ (time (x.ofLp i) : ℂ) + ((r * height i : ℝ) : ℂ) * Complex.I

theorem strictMono_fin_one (h : Fin 1 → ℝ) : StrictMono h := Subsingleton.strictMono h

theorem complexShift_zero_height (time : P → ℝ) {n : ℕ} (r : ℝ) (x : Pts n) :
    complexShift time r (fun _ => 0) x = fun i => (time (x.ofLp i) : ℂ) := by
  funext i; simp [complexShift]

theorem n1_exact (time : P → ℝ) (μ : Measure (Pts 1)) (cont : (Fin 1 → ℂ) → Pts 1 → ℂ)
    (test : Pts 1 → ℂ) (L : ℂ)
    (hb : ∀ height : Fin 1 → ℝ, StrictMono height →
      Tendsto (fun r => ∫ x, cont (complexShift time r height x) x * test x ∂μ) (𝓝[>] 0) (𝓝 L)) :
    ∫ x, cont (fun i => (time (x.ofLp i) : ℂ)) x * test x ∂μ = L := by
  have h := hb (fun _ => 0) (strictMono_fin_one _)
  simp only [complexShift_zero_height] at h
  exact tendsto_const_nhds_iff.mp h

#print axioms n1_exact
