import OMAStatements.S_oeis_a300002

open OMA.S_oeis_a300002 Polynomial

theorem inj_of (a : ℕ → ℕ) (h : NoPolyCollision a) : Function.Injective a := by
  intro i j hij
  by_contra hne
  apply h 0 (C (a i : ℚ)) {i, j} (by simp) (Finset.card_pair hne)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [hij]
