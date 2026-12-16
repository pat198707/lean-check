import OMAStatements.S_mo_247019
import Mathlib.Tactic

-- Problem: mo-247019: Integer programming with binomial Groebner bases versus rounding.
-- Upstream: formal-conjectures statements/mo-247019.lean:0 (declaration OMA.S_mo_247019.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: P_s (x = s, u = m - s, rest 0) has a strictly better partner (y = 1), so some lead divides it;
-- a lead with a distinct same-fiber partner must have x + u >= m, which forces it to equal P_s.
-- The P_s cover every strict improvement. The cut y <= d_j / m and fill are checked by omega.
open OMA.S_mo_247019

lemma mo247019_ext {n : ℕ} {p q : Point n} (hx : p.x = q.x) (hz : p.z = q.z) (hu : p.u = q.u)
    (hv : p.v = q.v) (hy : p.y = q.y) : p = q := by
  cases p
  cases q
  simp only at hx hz hu hv hy
  subst hx hz hu hv hy
  rfl

/-- The (m+1)^n minimal leads: x = s, u = m - s, everything else zero. -/
def mo247019P {n : ℕ} (m : ℕ) (s : Fin n → Fin (m + 1)) : Point n :=
  ⟨fun i => s i, fun _ => 0, fun i => m - s i, fun _ => 0, 0⟩

/-- A strictly better partner of mo247019P m s. -/
def mo247019Q {n : ℕ} (m : ℕ) (s : Fin n → Fin (m + 1)) : Point n :=
  ⟨fun _ => 0, fun i => s i, fun _ => 0, fun i => m - s i, 1⟩

lemma mo247019_PQ {n : ℕ} (m : ℕ) (s : Fin n → Fin (m + 1)) :
    SameFiber m (mo247019P m s) (mo247019Q m s) := by
  intro i
  have := (s i).isLt
  simp only [mo247019P, mo247019Q]
  omega

lemma mo247019_inj {n : ℕ} (m : ℕ) : Function.Injective (mo247019P (n := n) m) := by
  intro s t h
  funext i
  exact Fin.ext (congrFun (congrArg Point.x h) i)

lemma mo247019_mem {n : ℕ} (m : ℕ) (G : Finset (Point n)) (hG : LeadCover m G)
    (s : Fin n → Fin (m + 1)) : mo247019P m s ∈ G := by
  obtain ⟨g, hg, hdiv⟩ := hG.2 (mo247019P m s) (mo247019Q m s) (mo247019_PQ m s)
    (by simp [mo247019P, mo247019Q])
  obtain ⟨h, hgh, hne⟩ := hG.1 g hg
  obtain ⟨hy, hdi⟩ := hdiv
  simp only [mo247019P] at hy hdi
  have hy0 : g.y = 0 := by omega
  simp only [SameFiber, hy0, mul_zero, add_zero] at hgh
  rcases Nat.eq_zero_or_pos h.y with hh | hh
  · exfalso
    simp only [hh, mul_zero, add_zero] at hgh
    apply hne
    apply mo247019_ext
    · funext i
      have := hgh i
      have := hdi i
      omega
    · funext i
      have := hgh i
      have := hdi i
      omega
    · funext i
      have := hgh i
      have := hdi i
      omega
    · funext i
      have := hgh i
      have := hdi i
      omega
    · omega
  · have hm : m ≤ m * h.y := Nat.le_mul_of_pos_right m hh
    have key : g = mo247019P m s := by
      apply mo247019_ext
      · funext i
        have := hgh i
        have := hdi i
        have := (s i).isLt
        simp only [mo247019P]
        omega
      · funext i
        have := hdi i
        simp only [mo247019P]
        omega
      · funext i
        have := hgh i
        have := hdi i
        have := (s i).isLt
        simp only [mo247019P]
        omega
      · funext i
        have := hdi i
        simp only [mo247019P]
        omega
      · simp only [mo247019P]
        omega
    rw [← key]
    exact hg

theorem OMA.solution : type_of% @OMA.S_mo_247019.main := by
  classical
  intro n m hn hm
  refine ⟨?_, ?_, ?_⟩
  · intro G hG
    calc (m + 1) ^ n = (Finset.univ : Finset (Fin n → Fin (m + 1))).card := by simp
      _ = (Finset.univ.image (mo247019P m)).card :=
          (Finset.card_image_of_injective _ (mo247019_inj m)).symm
      _ ≤ G.card := Finset.card_le_card (by
          intro g hg
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hg
          exact mo247019_mem m G hG s)
  · refine ⟨Finset.univ.image (mo247019P m), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro g hg
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hg
      refine ⟨mo247019Q m s, mo247019_PQ m s, ?_⟩
      intro h
      have := congrArg Point.y h
      simp [mo247019P, mo247019Q] at this
    · intro p q hpq hlt
      let s : Fin n → Fin (m + 1) := fun i => ⟨min (p.x i) m, by omega⟩
      refine ⟨mo247019P m s, Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
      · simp [mo247019P]
      · intro i
        have h1 := (hpq i).2.2
        have h2 : m * (p.y + 1) ≤ m * q.y := Nat.mul_le_mul_left m hlt
        rw [mul_add, mul_one] at h2
        simp only [mo247019P, s]
        omega
    · rw [Finset.card_image_of_injective _ (mo247019_inj m)]
      simp
    · intro g hg
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hg
      exact ⟨mo247019Q m s, mo247019_PQ m s, by simp [mo247019P, mo247019Q]⟩
  · intro b c d
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image d ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine ⟨j, fun i => hj i (Finset.mem_univ i), ?_⟩
    intro k
    have hk : k = d j / m := rfl
    have hmk : m * k ≤ d j := by
      rw [hk]
      exact Nat.mul_div_le (d j) m
    have hmk' : ∀ i, m * k ≤ d i := fun i => hmk.trans (hj i (Finset.mem_univ i))
    have hyk : ∀ p, Feasible m b c d p → p.y ≤ k := by
      intro p hp
      have h1 := (hp j).2.2
      have h2 : p.y * m ≤ d j := by rw [mul_comm]; omega
      rw [hk]
      exact (Nat.le_div_iff_mul_le hm).2 h2
    have hfill : (∀ i, d i ≤ b i + c i + m * k) →
        Feasible m b c d (fill m b c d k) ∧ (fill m b c d k).y = k := by
      intro hd
      refine ⟨fun i => ?_, rfl⟩
      have := hmk' i
      have := hd i
      dsimp only [fill]
      omega
    refine ⟨hyk, ⟨?_, fun hd => ⟨_, (hfill hd).1⟩⟩, hfill⟩
    rintro ⟨p, hp⟩ i
    have h1 := hp i
    have h2 : m * p.y ≤ m * k := Nat.mul_le_mul_left m (hyk p hp)
    omega
