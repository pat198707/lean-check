import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# An axiomatic derivation and a limit of the Born rule

Source: More Anonymous, MathOverflow 341612,
"What is the status of the Born Rule in axiomatic QM?"
https://mathoverflow.net/questions/341612/what-is-the-status-of-the-born-rule-in-axiomatic-qm

Whether a rule is redundant depends on the other axioms. We give an
explicit sufficient set and a countermodel to a smaller set. For a pure
state in an orthonormal measurement basis, suppose every outcome has
probability p(z) depending only on its complex amplitude z, with one and
the same function across outcomes, states, bases and numbers of outcomes.
This is a substantive measurement assumption. Unit norm of the state is
the Hilbert-space normalization, independent of the probability rule.

Nonnegativity and probability normalization for just two and three
outcomes are equivalent to the Born rule on the entire physical disk.
The proof deduces phase independence and additivity in the squared
modulus. It does not assume continuity, measurability, or a power law.
The conclusion applies to measurements of every finite size.
For the bounded additive function argument see Wright and Weigert,
"Gleason-Type Theorems from Cauchy's Functional Equation", Theorem 1,
doi:10.1007/s10701-019-00275-x. Our amplitude hypothesis differs from
Gleason's assumptions on projectors.

With only binary normalization, even continuity, phase independence,
and the correct probabilities at zero and one fail to force the rule.
Thus this derivation does not extract probabilities from dynamics alone.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_341612

def Nonnegative (p : ℂ → ℝ) : Prop := ∀ z, ‖z‖ ^ 2 ≤ 1 → 0 ≤ p z

def BinaryLaw (p : ℂ → ℝ) : Prop :=
  ∀ z w : ℂ, ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 → p z + p w = 1

def TernaryLaw (p : ℂ → ℝ) : Prop :=
  ∀ z w u : ℂ, ‖z‖ ^ 2 + ‖w‖ ^ 2 + ‖u‖ ^ 2 = 1 → p z + p w + p u = 1

def Born (p : ℂ → ℝ) : Prop := ∀ z, ‖z‖ ^ 2 ≤ 1 → p z = ‖z‖ ^ 2

theorem main :
    (∀ p : ℂ → ℝ, Nonnegative p ∧ BinaryLaw p ∧ TernaryLaw p ↔ Born p) ∧
    (∀ p : ℂ → ℝ, Nonnegative p → BinaryLaw p → TernaryLaw p →
      ∀ (n : ℕ) (z : Fin n → ℂ), ∑ i, ‖z i‖ ^ 2 = 1 →
        (∀ i, p (z i) = ‖z i‖ ^ 2) ∧ ∑ i, p (z i) = 1) ∧
    (∃ p : ℂ → ℝ, Continuous p ∧ Nonnegative p ∧ BinaryLaw p ∧
      p 0 = 0 ∧ p 1 = 1 ∧ (∀ z w : ℂ, ‖z‖ = ‖w‖ → p z = p w) ∧
      ¬ Born p ∧ ¬ TernaryLaw p) := by
  sorry

end OMA.S_mo_341612


open OMA.S_mo_341612

namespace OMA.P_mo_341612

lemma norm_sq_sqrt {t : ℝ} (ht : 0 ≤ t) : ‖((Real.sqrt t : ℝ) : ℂ)‖ ^ 2 = t := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]

/-- The probability as a function of the squared modulus. -/
noncomputable def G (p : ℂ → ℝ) (t : ℝ) : ℝ := p ((Real.sqrt t : ℝ) : ℂ)

theorem born_of (p : ℂ → ℝ) (hn : Nonnegative p) (hb : BinaryLaw p) (ht : TernaryLaw p) :
    Born p := by
  have h1 : p 1 + p 0 = 1 := hb 1 0 (by simp)
  have h0 : p 0 = 0 := by have := ht 1 0 0 (by simp); linarith
  have hp1 : p 1 = 1 := by linarith
  have hphase : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 1 → p z = G p (‖z‖ ^ 2) := by
    intro z hz
    have hw := norm_sq_sqrt (show (0:ℝ) ≤ 1 - ‖z‖ ^ 2 by linarith)
    have e1 := hb z ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) (by rw [hw]; ring)
    have e2 := hb ((Real.sqrt (‖z‖ ^ 2) : ℝ) : ℂ) ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ)
      (by rw [hw, norm_sq_sqrt (by positivity)]; ring)
    simp only [G]; linarith
  have gnn : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ G p t :=
    fun t h0 h1 => hn _ (by rw [norm_sq_sqrt h0]; exact h1)
  have gadd : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → G p (s + t) = G p s + G p t := by
    intro s t hs htt hst
    have e1 := ht ((Real.sqrt s : ℝ) : ℂ) ((Real.sqrt t : ℝ) : ℂ) ((Real.sqrt (1 - s - t) : ℝ) : ℂ)
      (by rw [norm_sq_sqrt hs, norm_sq_sqrt htt, norm_sq_sqrt (by linarith)]; ring)
    have e2 := hb ((Real.sqrt (s + t) : ℝ) : ℂ) ((Real.sqrt (1 - s - t) : ℝ) : ℂ)
      (by rw [norm_sq_sqrt (by linarith), norm_sq_sqrt (by linarith)]; ring)
    simp only [G]; linarith
  have g1 : G p 1 = 1 := by simp [G, hp1]
  have gmono : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → G p s ≤ G p t := by
    intro s t hs hst ht1
    have := gadd s (t - s) hs (by linarith) (by linarith)
    have e : s + (t - s) = t := by ring
    rw [e] at this
    linarith [gnn (t - s) (by linarith) (by linarith)]
  have gmul : ∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ n → G p (k / n) = k * G p (1 / n) := by
    intro n hn k
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    induction k with
    | zero => intro _; simp [G, h0]
    | succ k ih =>
      intro hk
      have e : ((k + 1 : ℕ) : ℝ) / n = k / n + 1 / n := by push_cast; ring
      have hle : (k:ℝ) / n + 1 / n ≤ 1 := by
        rw [← e, div_le_one hnr]; exact_mod_cast hk
      rw [e, gadd _ _ (by positivity) (by positivity) hle, ih (by omega)]
      push_cast; ring
  have ginv : ∀ n : ℕ, 0 < n → G p (1 / n) = 1 / n := by
    intro n hn
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have := gmul n hn n le_rfl
    rw [div_self hnr.ne', g1] at this
    rw [eq_div_iff hnr.ne']; linarith
  have glow : ∀ t, 0 ≤ t → t ≤ 1 → t ≤ G p t := by
    intro t h0t h1t
    by_contra hlt
    push_neg at hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = m + 1 := ⟨_, rfl⟩
    have hnm : (n:ℝ) = m + 1 := by rw [hn]; push_cast; ring
    have hnr : (0:ℝ) < n := by rw [hnm]; positivity
    have hk1 : ((⌊(n:ℝ) * t⌋₊ : ℕ) : ℝ) ≤ n * t := Nat.floor_le (by positivity)
    have hk2 : (n:ℝ) * t < ⌊(n:ℝ) * t⌋₊ + 1 := Nat.lt_floor_add_one _
    have hkn : ⌊(n:ℝ) * t⌋₊ ≤ n := by
      have : ((⌊(n:ℝ) * t⌋₊ : ℕ) : ℝ) ≤ n := le_trans hk1 (by nlinarith)
      exact_mod_cast this
    have hval : G p (⌊(n:ℝ) * t⌋₊ / n) = ⌊(n:ℝ) * t⌋₊ / n := by
      rw [gmul n (by omega) _ hkn, ginv n (by omega)]; ring
    have hmono := gmono (⌊(n:ℝ) * t⌋₊ / n) t (by positivity)
      (by rw [div_le_iff₀ hnr]; linarith) h1t
    have hlow : t - 1 / n < (⌊(n:ℝ) * t⌋₊ : ℝ) / n := by
      rw [sub_lt_iff_lt_add, div_add_div_same, lt_div_iff₀ hnr]; linarith
    rw [hnm] at hlow
    linarith
  intro z hz
  rw [hphase z hz]
  have hz0 : 0 ≤ ‖z‖ ^ 2 := by positivity
  have hup := glow (1 - ‖z‖ ^ 2) (by linarith) (by linarith)
  have hsum := gadd (‖z‖ ^ 2) (1 - ‖z‖ ^ 2) hz0 (by linarith) (by linarith)
  have e : ‖z‖ ^ 2 + (1 - ‖z‖ ^ 2) = 1 := by ring
  rw [e, g1] at hsum
  have hlo := glow (‖z‖ ^ 2) hz0 hz
  linarith

theorem of_born (p : ℂ → ℝ) (h : Born p) : Nonnegative p ∧ BinaryLaw p ∧ TernaryLaw p := by
  refine ⟨fun z hz => by rw [h z hz]; positivity, fun z w hzw => ?_, fun z w u h3 => ?_⟩
  · rw [h z (by linarith [sq_nonneg ‖w‖]), h w (by linarith [sq_nonneg ‖z‖]), hzw]
  · rw [h z (by linarith [sq_nonneg ‖w‖, sq_nonneg ‖u‖]),
      h w (by linarith [sq_nonneg ‖z‖, sq_nonneg ‖u‖]),
      h u (by linarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖]), h3]

end OMA.P_mo_341612

open OMA.P_mo_341612 in
theorem OMA.solution : type_of% @OMA.S_mo_341612.main := by
  refine ⟨fun p => ⟨fun ⟨hn, hb, ht⟩ => born_of p hn hb ht, of_born p⟩, ?_, ?_⟩
  · intro p hn hb ht n z hs
    have hB := born_of p hn hb ht
    have hle : ∀ i, ‖z i‖ ^ 2 ≤ 1 := by
      intro i
      have h : ‖z i‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ i)
      linarith
    refine ⟨fun i => hB _ (hle i), ?_⟩
    rw [Finset.sum_congr rfl (fun i _ => hB _ (hle i)), hs]
  · refine ⟨fun z => 3 * (‖z‖ ^ 2) ^ 2 - 2 * (‖z‖ ^ 2) ^ 3, by fun_prop, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      have ha : 0 ≤ ‖z‖ ^ 2 := by positivity
      dsimp only
      nlinarith [mul_nonneg (mul_nonneg ha ha) (by linarith : (0:ℝ) ≤ 3 - 2 * ‖z‖ ^ 2)]
    · intro z w h
      have hw : ‖w‖ ^ 2 = 1 - ‖z‖ ^ 2 := by linarith
      dsimp only
      rw [hw]; ring
    · simp
    · simp; norm_num
    · intro z w h
      dsimp only
      rw [h]
    · intro hB
      have := hB ((Real.sqrt (1 / 4) : ℝ) : ℂ) (by rw [norm_sq_sqrt (by norm_num)]; norm_num)
      dsimp only at this
      rw [norm_sq_sqrt (by norm_num)] at this
      norm_num at this
    · intro hT
      have := hT ((Real.sqrt (1 / 3) : ℝ) : ℂ) ((Real.sqrt (1 / 3) : ℝ) : ℂ)
        ((Real.sqrt (1 / 3) : ℝ) : ℂ) (by rw [norm_sq_sqrt (by norm_num)]; norm_num)
      dsimp only at this
      rw [norm_sq_sqrt (by norm_num)] at this
      norm_num at this

#print axioms OMA.solution
