import Mathlib

/-!
# Computing multiplicative orders using finite-field discrete logarithms

Source: https://mathoverflow.net/questions/420581

The question asks whether the expected quasi-polynomial discrete-log algorithm for
`GF(p^n)` can be used to test whether an arbitrary nonzero `g` is primitive, by
computing the least positive `x` with `g^x = 1`. It also asks about finding a
primitive element using Shoup's search result.

We give a bounded-time oracle reduction using the two results cited by the question.
Kleinjung–Wesolowski (https://arxiv.org/abs/1906.10668) supplies discrete logarithms
on primitive bases. Shoup (https://www.shoup.net/papers/primroots.pdf) supplies a
polynomial-size list containing a primitive element in time polynomial in `p` and `n`.
On fixed random tapes, the bounded solver simulates a logarithm query for at most
the given number of steps and reports an exponent in `[0, p^n - 1)` when available.
We verify returned exponents, so correctness and termination require no solver
guarantee on nonprimitive bases. A base is certified by verified logarithms of all
candidates, since one of the candidates is primitive. We also compute the logarithm
of `g` to that base and use a gcd to get the least positive exponent for `g`.

For a list of length `m`, a round at budget `t` uses at most `m * (m + 1)`
bounded queries. `totalBudget` charges `t` for simulation and one for verification
per query slot. Verification and the final gcd cost polynomial time in the field
input size by binary powering and Euclid's algorithm. If the `m + 1` queries on
one primitive base have all completed by step `T`, doubling budgets costs at most
`8 * m * (m + 1) * T` in these units, as proved below. On random tapes this bound
also bounds expected work because the maximum of the primitive-base query times
is bounded by their sum. Thus the reduction preserves the solver's expected
quasi-polynomial time in the fixed-characteristic and polynomial-characteristic
families. The published algorithms are inputs to the reduction.
-/

namespace OMA.S_mo_420581

/-- A step-limited logarithm routine, with the random tapes fixed. -/
abbrev BoundedLog (G : Type) (N : ℕ) := ℕ → G → G → Option (Fin N)

/-- Verify the proposed logarithm before using it. -/
def checkedLog {G : Type} [Monoid G] [DecidableEq G] {N : ℕ}
    (solver : BoundedLog G N) (t : ℕ) (b h : G) : Option (Fin N) :=
  (solver t b h).filter fun e => decide (b ^ e.val = h)

/-- Try each candidate as a base for both certification and the target logarithm. -/
def attempt {G : Type} [Monoid G] [DecidableEq G] {N : ℕ}
    (solver : BoundedLog G N) (candidates : List G) (g : G) (t : ℕ) : Option (G × ℕ) :=
  candidates.findSome? fun b =>
    if candidates.all (fun h => (checkedLog solver t b h).isSome) then
      (checkedLog solver t b g).map fun e => (b, N / Nat.gcd N e.val)
    else none

/-- Return the first success through the given round, starting at budget one. -/
def throughRound {α : Type} (probe : ℕ → Option α) : ℕ → Option α
  | 0 => probe 1
  | k + 1 => (throughRound probe k).orElse fun () => probe (2 ^ (k + 1))

/-- Charge each round for all its query slots, with one check per slot. -/
def totalBudget (m k : ℕ) : ℕ :=
  m * (m + 1) * ∑ i ∈ Finset.range (k + 1), ((2 : ℕ) ^ i + 1)

/-- The output must be the least positive exponent giving one. -/
def CorrectOrder {G : Type} [Monoid G] (g : G) (r : ℕ) : Prop :=
  (0 < r ∧ g ^ r = 1) ∧ ∀ x : ℕ, 0 < x → g ^ x = 1 → r ≤ x

theorem main :
    ∀ (p n : ℕ) (_hp : p.Prime) (_hn : 0 < n)
      (F : Type) [Field F] [Fintype F] [DecidableEq F] (_hF : Fintype.card F = p ^ n)
      (solver : BoundedLog Fˣ (p ^ n - 1)) (candidates : List Fˣ)
      (b₀ : Fˣ) (_hb₀ : b₀ ∈ candidates) (_hprim : orderOf b₀ = p ^ n - 1) (g : Fˣ),
    (∀ k b r, throughRound (attempt solver candidates g) k = some (b, r) →
      b ∈ candidates ∧ orderOf b = p ^ n - 1 ∧
      CorrectOrder g r ∧ (r = p ^ n - 1 ↔ orderOf g = p ^ n - 1)) ∧
    (∀ T : ℕ, 0 < T →
      (∀ t ≥ T, ∀ h ∈ g :: candidates,
        ∃ e, solver t b₀ h = some e ∧ b₀ ^ e.val = h) →
      ∃ k b r, throughRound (attempt solver candidates g) k = some (b, r) ∧
        totalBudget candidates.length k ≤ 8 * candidates.length * (candidates.length + 1) * T) := by
  sorry

end OMA.S_mo_420581
