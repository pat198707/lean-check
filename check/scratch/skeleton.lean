import Mathlib

namespace OMA.S_oeis_a254337
def IsValid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧
  ∀ i j : ℕ, i ≤ j → ¬ Nat.Prime (∑ k ∈ Finset.Icc i j, a k)
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  IsValid a ∧
  ∀ n m : ℕ, m < a n →
    (∃ k < n, a k = m) ∨ ∃ i ≤ n, Nat.Prime ((∑ k ∈ Finset.Ico i n, a k) + m)
end OMA.S_oeis_a254337

namespace A254337Work
open OMA.S_oeis_a254337

/-- a(0) = 0: every m < a 0 would have to be prime (single-term sum), and 0 is not. -/
theorem a_zero (a : ℕ → ℕ) (ha : IsLexEarliest a) : a 0 = 0 := by
  sorry

/-- a(1) = 1. -/
theorem a_one (a : ℕ → ℕ) (ha : IsLexEarliest a) : a 1 = 1 := by
  sorry

/-- No term is prime (single-term sums), in particular 2 never occurs. -/
theorem ne_two (a : ℕ → ℕ) (ha : IsLexEarliest a) (n : ℕ) : a n ≠ 2 := by
  sorry

/-- OPEN CORE 1 (Hasler): no odd term after index 1. -/
theorem even_tail (a : ℕ → ℕ) (ha : IsLexEarliest a) (n : ℕ) (hn : 2 ≤ n) : Even (a n) := by
  sorry

/-- OPEN CORE 2: every even m > 2 occurs. -/
theorem evens_occur (a : ℕ → ℕ) (ha : IsLexEarliest a) (m : ℕ) (hm : 2 < m) (he : Even m) :
    ∃ n, a n = m := by
  sorry

theorem main' (a : ℕ → ℕ) (ha : IsLexEarliest a) :
    Set.range a = {0, 1} ∪ {m : ℕ | 2 < m ∧ Even m} := by
  ext m
  simp only [Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, rfl⟩
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · left; left; exact a_zero a ha
      · left; right; exact a_one a ha
    · right
      have he := even_tail a ha n h
      have h2 := ne_two a ha n
      have h0 : a n ≠ 0 := fun h0 => by
        have := ha.1.1 (h0.trans (a_zero a ha).symm); omega
      rcases he with ⟨k, hk⟩
      exact ⟨by omega, ⟨k, hk⟩⟩
  · rintro ((rfl | rfl) | ⟨hm, he⟩)
    · exact ⟨0, a_zero a ha⟩
    · exact ⟨1, a_one a ha⟩
    · exact evens_occur a ha m hm he

end A254337Work

theorem OMA.solution : ∀ a : ℕ → ℕ, OMA.S_oeis_a254337.IsLexEarliest a →
    Set.range a = {0, 1} ∪ {m : ℕ | 2 < m ∧ Even m} := A254337Work.main'
