import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1

-- Step Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R1.H2.R1.H1: hypothesis H1 of reduction Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R1.H2.R1
-- Credit: @pat198707
-- Centres z i = -2 + i/n on the real axis; for x take i = floor(n*(x.re+2)), then
-- one gets |x.re - z i| <= 1/n and |x.im| <= 1/n, so dist x (z i) <= |re| + |im| <= 2/n.

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1.H1 := by
  intro n hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨fun i => (((-2 : ℝ) + ((i : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ), ?_⟩
  intro x hx
  obtain ⟨hre, him⟩ := hx
  have hre' := abs_le.mp hre
  have t0 : 0 ≤ (n:ℝ) * (x.re + 2) := mul_nonneg hnR.le (by linarith)
  have t4 : (n:ℝ) * (x.re + 2) ≤ 4 * n := by nlinarith
  have hk_le : ((⌊(n:ℝ) * (x.re + 2)⌋₊ : ℕ) : ℝ) ≤ (n:ℝ) * (x.re + 2) := Nat.floor_le t0
  have hk_lt : (n:ℝ) * (x.re + 2) < ((⌊(n:ℝ) * (x.re + 2)⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hk4 : ⌊(n:ℝ) * (x.re + 2)⌋₊ < 4 * n + 1 := by
    have h1 : ((⌊(n:ℝ) * (x.re + 2)⌋₊ : ℕ) : ℝ) ≤ ((4 * n : ℕ) : ℝ) := by
      push_cast; linarith
    have h2 : ⌊(n:ℝ) * (x.re + 2)⌋₊ ≤ 4 * n := by exact_mod_cast h1
    omega
  refine Set.mem_iUnion.mpr ⟨⟨⌊(n:ℝ) * (x.re + 2)⌋₊, hk4⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  have h1 : |x.re - ((-2 : ℝ) + ((⌊(n:ℝ) * (x.re + 2)⌋₊ : ℕ) : ℝ) / (n:ℝ))| ≤ 1 / (n:ℝ) := by
    have e : x.re - ((-2 : ℝ) + ((⌊(n:ℝ) * (x.re + 2)⌋₊ : ℕ) : ℝ) / (n:ℝ))
        = ((n:ℝ) * (x.re + 2) - ((⌊(n:ℝ) * (x.re + 2)⌋₊ : ℕ) : ℝ)) / (n:ℝ) := by
      field_simp
      ring
    rw [e, abs_le]
    constructor
    · have a1 : 0 ≤ ((n:ℝ) * (x.re + 2) - ((⌊(n:ℝ) * (x.re + 2)⌋₊ : ℕ) : ℝ)) / (n:ℝ) :=
        div_nonneg (by linarith) hnR.le
      have a2 : 0 < 1 / (n:ℝ) := one_div_pos.mpr hnR
      linarith
    · rw [div_le_div_iff_of_pos_right hnR]
      linarith
  have e2 : 2 / (n:ℝ) = 1 / n + 1 / n := by ring
  rw [e2]
  exact add_le_add (by simpa using h1) him
