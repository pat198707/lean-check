import Mathlib

namespace T
open Polynomial
def NoPolyCollision (a : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℚ) (S : Finset ℕ),
    P.natDegree ≤ k → S.card = k + 2 → ¬ ∀ i ∈ S, P.eval (i : ℚ) = (a i : ℚ)

def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 1 ≤ a n) ∧
  NoPolyCollision a ∧
  ∀ n m : ℕ, 1 ≤ m → m < a n →
    ∃ (k : ℕ) (P : Polynomial ℚ) (S : Finset ℕ),
      P.natDegree ≤ k ∧ S.card = k + 1 ∧ (∀ i ∈ S, i < n) ∧
      P.eval (n : ℚ) = (m : ℚ) ∧ ∀ i ∈ S, P.eval (i : ℚ) = (a i : ℚ)

theorem inj_of (a : ℕ → ℕ) (h : NoPolyCollision a) : Function.Injective a := by
  intro i j hij
  by_contra hne
  apply h 0 (C (a i : ℚ)) {i, j} (by simp) (Finset.card_pair hne)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [hij]

/-- Blocked y at n: some earlier points interpolate to y at n. -/
def Blocked (a : ℕ → ℕ) (n y : ℕ) : Prop :=
  ∃ (k : ℕ) (P : Polynomial ℚ) (S : Finset ℕ),
      P.natDegree ≤ k ∧ S.card = k + 1 ∧ (∀ i ∈ S, i < n) ∧
      P.eval (n : ℚ) = (y : ℚ) ∧ ∀ i ∈ S, P.eval (i : ℚ) = (a i : ℚ)

/-- Reformulation: y appears iff it is unblocked at infinitely many n. -/
theorem appears_of_frequently (a : ℕ → ℕ) (ha : IsLexEarliest a) (y : ℕ) (hy : 1 ≤ y)
    (H : ∀ N, ∃ n ≥ N, ¬ Blocked a n y) : ∃ n, a n = y := by
  by_contra hne
  push_neg at hne
  have hinj := inj_of a ha.2.1
  -- every unblocked n has a n < y
  have hlt : ∀ n, ¬ Blocked a n y → a n < y := by
    intro n hn
    rcases lt_trichotomy (a n) y with h | h | h
    · exact h
    · exact absurd h (hne n)
    · exact absurd (ha.2.2 n y hy h) hn
  -- infinitely many n with a n < y contradicts injectivity
  have hmaps : ∀ N, ∃ n ≥ N, a n < y := fun N => by
    obtain ⟨n, hn, hb⟩ := H N; exact ⟨n, hn, hlt n hb⟩
  -- pick y+1 distinct such n, pigeonhole into range y
  have : ∀ m : ℕ, ∃ s : Finset ℕ, s.card = m ∧ ∀ n ∈ s, a n < y := by
    intro m
    induction m with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨s, hs, hsa⟩ := ih
      obtain ⟨n, hn, hna⟩ := hmaps (s.sup id + 1)
      have hns : n ∉ s := fun h => by
        have := Finset.le_sup (f := id) h; simp at this; omega
      exact ⟨insert n s, by rw [Finset.card_insert_of_notMem hns, hs], by
        intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hna
        · exact hsa x hx⟩
  obtain ⟨s, hs, hsa⟩ := this (y + 1)
  have hcard := Finset.card_le_card_of_injOn a (t := Finset.range y)
    (fun n hn => by simpa using hsa n hn) hinj.injOn
  simp at hcard; omega

end T
