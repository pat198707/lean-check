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


-- Problem: mo-420581: Computing multiplicative orders using finite-field discrete logarithms
-- Upstream: formal-conjectures statements/mo-420581.lean:0 (declaration OMA.S_mo_420581.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: a returned base c has verified logs of all candidates, including the primitive b0, so
-- orderOf b0 divides orderOf c, which divides card F units = N; hence c is primitive. With c^e = g,
-- r = N / gcd N e = orderOf g (orderOf_pow). Termination: at k = clog 2 T the probe at budget 2^k >= T
-- succeeds through b0, and the budget sum is at most 2^(k+2) <= 8T.

open OMA.S_mo_420581

namespace OMA.Sol_S_mo_420581

theorem findSome_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {y : β}, l.findSome? f = some y → ∃ a ∈ l, f a = some y
  | [], y, h => by simp at h
  | a :: l, y, h => by
    rw [List.findSome?_cons] at h
    cases ha : f a with
    | none =>
      rw [ha] at h
      obtain ⟨c, hc, hc'⟩ := findSome_some h
      exact ⟨c, List.mem_cons_of_mem _ hc, hc'⟩
    | some z =>
      rw [ha] at h
      exact ⟨a, List.mem_cons_self .., by rw [ha]; exact h⟩

theorem findSome_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {a : α}, a ∈ l → (f a).isSome → ∃ y, l.findSome? f = some y
  | [], a, h, _ => by simp at h
  | c :: l, a, h, hs => by
    rw [List.findSome?_cons]
    cases hc : f c with
    | none =>
      simp only
      rcases List.mem_cons.mp h with rfl | h
      · rw [hc] at hs; simp at hs
      · exact findSome_isSome h hs
    | some z => exact ⟨z, rfl⟩

theorem filter_some_iff {α : Type} (p : α → Bool) (o : Option α) (e : α) :
    o.filter p = some e ↔ o = some e ∧ p e = true := by
  cases o with
  | none => simp [Option.filter]
  | some a =>
    simp only [Option.filter]
    by_cases hp : p a = true
    · simp only [hp, if_true, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, hp⟩
      · rintro ⟨rfl, -⟩; rfl
    · simp only [hp, Option.some.injEq]
      constructor
      · intro h; simp at h
      · rintro ⟨rfl, h⟩; exact absurd h hp

theorem throughRound_some {α : Type} (probe : ℕ → Option α) :
    ∀ k x, throughRound probe k = some x → ∃ t, probe t = some x
  | 0, x, h => ⟨1, h⟩
  | k + 1, x, h => by
    simp only [throughRound] at h
    cases hk : throughRound probe k with
    | none =>
      rw [hk] at h
      exact ⟨_, h⟩
    | some y =>
      rw [hk] at h
      simp only [Option.orElse, Option.some.injEq] at h
      subst h
      exact throughRound_some probe k y hk

theorem throughRound_of_probe {α : Type} (probe : ℕ → Option α) :
    ∀ k x, probe (2 ^ k) = some x → ∃ y, throughRound probe k = some y
  | 0, x, h => ⟨x, h⟩
  | k + 1, x, h => by
    simp only [throughRound]
    cases hk : throughRound probe k with
    | none => exact ⟨x, h⟩
    | some y => exact ⟨y, rfl⟩

theorem sum_le (k : ℕ) : ∑ i ∈ Finset.range (k + 1), ((2 : ℕ) ^ i + 1) ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : (2 : ℕ) ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by ring
    have h2 : (2 : ℕ) ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have h3 : 1 ≤ (2 : ℕ) ^ (k + 1) := Nat.one_le_two_pow
    omega

theorem main_aux :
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
  intro p n hp hn F _ _ _ hF solver candidates b₀ hb₀ hprim g
  have hcardU : Fintype.card Fˣ = p ^ n - 1 := by
    rw [Fintype.card_units, hF]
  have hN : 0 < p ^ n - 1 := by
    have : 2 ≤ p ^ n := le_trans hp.two_le (Nat.le_self_pow hn.ne' p)
    omega
  -- checkedLog facts
  have hcheck : ∀ t b h e, checkedLog solver t b h = some e → b ^ e.val = h := by
    intro t b h e he
    unfold checkedLog at he
    rw [filter_some_iff] at he
    simpa using he.2
  refine ⟨?_, ?_⟩
  · intro k b r hk
    obtain ⟨t, ht⟩ := throughRound_some _ k _ hk
    unfold attempt at ht
    obtain ⟨c, hc, hc'⟩ := findSome_some ht
    by_cases hall : candidates.all (fun h => (checkedLog solver t c h).isSome) = true
    · rw [if_pos hall] at hc'
      obtain ⟨e, he⟩ : ∃ e, checkedLog solver t c g = some e := by
        cases h' : checkedLog solver t c g with
        | none => rw [h'] at hc'; exact absurd hc' (by simp)
        | some e => exact ⟨e, rfl⟩
      rw [he] at hc'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      have hge : c ^ e.val = g := hcheck _ _ _ _ he
      have hb0s : (checkedLog solver t c b₀).isSome := by
        rw [List.all_eq_true] at hall
        simpa using hall b₀ hb₀
      obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp hb0s
      have hcb0 : c ^ e0.val = b₀ := hcheck _ _ _ _ he0
      have hordc : orderOf c = p ^ n - 1 := by
        apply Nat.dvd_antisymm
        · rw [← hcardU]; exact orderOf_dvd_card
        · rw [← hprim]
          apply orderOf_dvd_of_pow_eq_one
          rw [← hcb0, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
      have hrg : (p ^ n - 1) / Nat.gcd (p ^ n - 1) e.val = orderOf g := by
        rw [← hge, orderOf_pow, hordc]
      refine ⟨hc, hordc, ?_, ?_⟩
      · rw [hrg]
        refine ⟨⟨orderOf_pos g, pow_orderOf_eq_one g⟩, fun x hx hgx => ?_⟩
        exact Nat.le_of_dvd hx (orderOf_dvd_of_pow_eq_one hgx)
      · rw [hrg]
    · rw [if_neg hall] at hc'
      exact absurd hc' (by simp)
  · intro T hT H
    set m := candidates.length
    obtain ⟨k, hkdef⟩ : ∃ k, Nat.clog 2 T = k := ⟨_, rfl⟩
    have hTk : T ≤ 2 ^ k := hkdef ▸ Nat.le_pow_clog (by norm_num) T
    have hk2 : 2 ^ k ≤ 2 * T := by
      rcases Nat.lt_or_ge 1 T with h1 | h1
      · have h2 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
        rw [hkdef] at h2
        rcases k with _ | j
        · rw [pow_zero]; omega
        · have h3 : 2 ^ j < T := by simpa using h2
          rw [pow_succ]; omega
      · have hT1 : T = 1 := by omega
        subst hT1
        have : k = 0 := by rw [← hkdef]; simp
        subst this
        rw [pow_zero]; omega
    -- the probe at budget 2^k succeeds via b₀
    have hsome : ∃ x, attempt solver candidates g (2 ^ k) = some x := by
      unfold attempt
      have hlog : ∀ h ∈ g :: candidates, ∃ e, checkedLog solver (2 ^ k) b₀ h = some e := by
        intro h hh
        obtain ⟨e, he1, he2⟩ := H (2 ^ k) hTk h hh
        refine ⟨e, ?_⟩
        unfold checkedLog
        rw [filter_some_iff]
        exact ⟨he1, by simpa using he2⟩
      have hall : candidates.all (fun h => (checkedLog solver (2 ^ k) b₀ h).isSome) = true := by
        rw [List.all_eq_true]
        intro h hh
        obtain ⟨e, he⟩ := hlog h (List.mem_cons_of_mem _ hh)
        simp [he]
      obtain ⟨eg, heg⟩ := hlog g List.mem_cons_self
      apply findSome_isSome hb₀
      rw [if_pos hall, heg]
      rfl
    obtain ⟨x, hx⟩ := hsome
    obtain ⟨⟨b, r⟩, hy⟩ := throughRound_of_probe _ k x hx
    refine ⟨k, b, r, hy, ?_⟩
    unfold totalBudget
    have hs := sum_le k
    have h4 : (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k := by ring
    calc m * (m + 1) * ∑ i ∈ Finset.range (k + 1), ((2 : ℕ) ^ i + 1)
        ≤ m * (m + 1) * (8 * T) := by
          apply Nat.mul_le_mul_left
          omega
      _ = 8 * m * (m + 1) * T := by ring

end OMA.Sol_S_mo_420581

theorem OMA.solution : type_of% @OMA.S_mo_420581.main := OMA.Sol_S_mo_420581.main_aux

#print axioms OMA.solution
