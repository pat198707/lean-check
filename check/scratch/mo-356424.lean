import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Computing one standard polytabloid coordinate

Source: https://mathoverflow.net/questions/356424

Use integral tabloid coordinates. A filling T gives, for each letter,
the row T.1 and column T.2 in which the letter lies. Rows, columns and
letters are numbered from zero. Its tabloid is its row word. The coefficient
of a row word in the polytabloid is the signed column-permutation sum
called entry below (inverting each permutation does not change its sign).
For the standard filling of a row word, the column of a letter is the
number of smaller letters in the same row.

By the standard basis theorem (G. James, The Representation Theory of
the Symmetric Groups, Theorem 8.4), every polytabloid of a partition
shape expands in the standard polytabloids. Here we construct the dual
coordinate functions directly and prove them correct. We do not re-prove
the spanning theorem. In fact every tabloid vector has unique matching
coefficients on the standard rows, and the computation recovers the
coefficients of every linear combination of standard polytabloids.

For a query T,r use answer T r. Only strictly earlier row words can
contribute inside a recursive call. The recursion stops after at most
the number of standard tableaux, and common subproblems can be cached.
The triangular matrix depends only on the shape. This gives the requested
single-coordinate algorithm without a claim of optimal running time.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_356424

open Equiv

abbrev Word (n : ℕ) := Fin n → Fin n
abbrev Filling (n : ℕ) := Word n × (Fin n → ℕ)

variable {n : ℕ}

def column (r : Word n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => j < i ∧ r j = r i).card

def shape (r : Word n) (k : Fin n) : ℕ :=
  (Finset.univ.filter fun j => r j = k).card

def standards (T : Filling n) : Finset (Word n) :=
  Finset.univ.filter fun r =>
    (∀ k, shape r k = shape T.1 k) ∧
    ∀ i j, i < j → column r i = column r j → r i < r j

def entry (T : Filling n) (r : Word n) : ℤ :=
  ∑ p : Perm (Fin n),
    if ∀ i, T.2 (p i) = T.2 i ∧ T.1 (p i) = r i then (Perm.sign p).val else 0

def earlier (u v : Word n) : Prop :=
  ∃ i, (∀ j, j < i → u j = v j) ∧ u i < v i

instance (u v : Word n) : Decidable (earlier u v) := by unfold earlier; infer_instance

def prior (S : Finset (Word n)) (r : Word n) := S.filter fun u => earlier u r

def stage (S : Finset (Word n)) (b : Word n → ℤ) : ℕ → Word n → ℤ
  | 0, _ => 0
  | k + 1, r => b r - ∑ u ∈ prior S r, stage S b k u * entry (u, column u) r

def answer (T : Filling n) (r : Word n) : ℤ :=
  stage (standards T) (entry T) (standards T).card r

theorem main :
    ∀ (n : ℕ) (T : Filling n),
    (∀ (b c : Word n → ℤ),
      (∀ r ∈ standards T, b r = ∑ u ∈ standards T, c u * entry (u, column u) r) ↔
      ∀ r ∈ standards T, c r = stage (standards T) b (standards T).card r) ∧
    (∀ (c : Word n → ℤ),
      (∀ r, entry T r = ∑ u ∈ standards T, c u * entry (u, column u) r) →
      ∀ r ∈ standards T, answer T r = c r) := by
  sorry

end OMA.S_mo_356424

open OMA.S_mo_356424 Equiv

namespace OMA.P_mo_356424

variable {n : ℕ}

lemma earlier_irrefl (u : Word n) : ¬ earlier u u := by
  rintro ⟨i, -, h⟩; exact lt_irrefl _ h

lemma earlier_trans {u v w : Word n} (h1 : earlier u v) (h2 : earlier v w) : earlier u w := by
  obtain ⟨i, hi, hiu⟩ := h1
  obtain ⟨j, hj, hjv⟩ := h2
  rcases lt_trichotomy i j with hij | rfl | hij
  · refine ⟨i, fun k hk => (hi k hk).trans (hj k (hk.trans hij)), ?_⟩
    rw [← hj i hij]; exact hiu
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k hk), hiu.trans hjv⟩
  · refine ⟨j, fun k hk => (hi k (hk.trans hij)).trans (hj k hk), ?_⟩
    rw [hi j hij]; exact hjv

lemma col_lt (u : Word n) {i j : Fin n} (h : i < j) (hr : u i = u j) :
    column u i < column u j := by
  unfold column
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨i, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1.trans h, hk.2.trans hr⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h, hr⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, false_and,
      not_false_eq_true]

lemma col_inj (u : Word n) {i j : Fin n} (hr : u i = u j) (hc : column u i = column u j) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := col_lt u h hr; omega
  · have := col_lt u h hr.symm; omega

lemma entry_self (u : Word n) : entry (u, column u) u = 1 := by
  unfold entry
  rw [Finset.sum_eq_single (1 : Perm (Fin n))]
  · simp
  · intro p _ hp
    split_ifs with h
    · exfalso
      apply hp
      apply Equiv.Perm.ext
      intro i
      have hi := h i
      simp only at hi
      simpa using col_inj u hi.2 hi.1
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma entry_ne_zero {u r : Word n}
    (hstd : ∀ i j, i < j → column u i = column u j → u i < u j)
    (h : entry (u, column u) r ≠ 0) : r = u ∨ earlier u r := by
  unfold entry at h
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hc0 : ∀ i, (u, column u).2 (p i) = (u, column u).2 i ∧ (u, column u).1 (p i) = r i := by
    by_contra hn
    apply hp
    split_ifs with hC
    · exact absurd hC hn
    · rfl
  have hc : ∀ i, column u (p i) = column u i ∧ u (p i) = r i := hc0
  by_cases hid : p = 1
  · left
    subst hid
    funext i
    simpa using ((hc i).2).symm
  · right
    obtain ⟨i0, hi0⟩ : ∃ i, p i ≠ i := by
      by_contra hall
      apply hid
      apply Equiv.Perm.ext
      intro i
      by_contra h'
      exact hall ⟨i, h'⟩
    obtain ⟨i, hiS, himin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => p i ≠ i) id
      ⟨i0, by simp [hi0]⟩
    have hpi : p i ≠ i := (Finset.mem_filter.mp hiS).2
    have hlt : ∀ j, j < i → p j = j := by
      intro j hj
      by_contra hpj
      exact absurd (himin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩)) (not_le.mpr hj)
    have hgt : i < p i := by
      rcases lt_or_gt_of_ne hpi with h' | h'
      · exfalso
        have := hlt (p i) h'
        exact hpi (p.injective this)
      · exact h'
    refine ⟨i, fun j hj => ?_, ?_⟩
    · have := (hc j).2
      rw [hlt j hj] at this
      exact this
    · rw [← (hc i).2]
      exact hstd i (p i) hgt (hc i).1.symm

lemma sum_split (S : Finset (Word n))
    (hS : ∀ u ∈ S, ∀ i j, i < j → column u i = column u j → u i < u j)
    (c : Word n → ℤ) {r : Word n} (hr : r ∈ S) :
    ∑ u ∈ S, c u * entry (u, column u) r
      = c r + ∑ u ∈ prior S r, c u * entry (u, column u) r := by
  rw [← Finset.add_sum_erase S _ hr, entry_self, mul_one]
  congr 1
  symm
  apply Finset.sum_subset
  · intro u hu
    simp only [prior, Finset.mem_filter] at hu
    refine Finset.mem_erase.mpr ⟨fun h => ?_, hu.1⟩
    rw [h] at hu
    exact earlier_irrefl r hu.2
  · intro u hu hnot
    have hu' := Finset.mem_erase.mp hu
    by_contra hne
    have hne' : entry (u, column u) r ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    rcases entry_ne_zero (hS u hu'.2) hne' with h | h
    · exact hu'.1 h.symm
    · apply hnot
      simp only [prior, Finset.mem_filter]
      exact ⟨hu'.2, h⟩

lemma prior_card_lt (S : Finset (Word n)) {u r : Word n} (hu : u ∈ prior S r) :
    (prior S u).card < (prior S r).card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨u, hu, ?_⟩
  · intro w hw
    simp only [prior, Finset.mem_filter] at hw hu ⊢
    exact ⟨hw.1, earlier_trans hw.2 hu.2⟩
  · simp only [prior, Finset.mem_filter, not_and]
    intro _; exact earlier_irrefl u

lemma prior_card_lt_S (S : Finset (Word n)) {r : Word n} (hr : r ∈ S) :
    (prior S r).card < S.card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨r, hr, ?_⟩
  · intro w hw
    simp only [prior, Finset.mem_filter] at hw
    exact hw.1
  · simp only [prior, Finset.mem_filter, not_and]
    intro _; exact earlier_irrefl r

lemma stage_eq (S : Finset (Word n))
    (hS : ∀ u ∈ S, ∀ i j, i < j → column u i = column u j → u i < u j)
    (b c : Word n → ℤ) (hb : ∀ r ∈ S, b r = ∑ u ∈ S, c u * entry (u, column u) r) :
    ∀ k, ∀ r ∈ S, (prior S r).card < k → stage S b k r = c r := by
  intro k
  induction k with
  | zero => intro r _ h; omega
  | succ k ih =>
    intro r hr hk
    have e : stage S b (k + 1) r
        = b r - ∑ u ∈ prior S r, stage S b k u * entry (u, column u) r := rfl
    have hsum : ∑ u ∈ prior S r, stage S b k u * entry (u, column u) r
        = ∑ u ∈ prior S r, c u * entry (u, column u) r := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hu1 : u ∈ S := by
        simp only [prior, Finset.mem_filter] at hu
        exact hu.1
      rw [ih u hu1 (by have := prior_card_lt S hu; omega)]
    rw [e, hsum, hb r hr, sum_split S hS c hr]
    ring

lemma stage_succ (S : Finset (Word n)) (b : Word n → ℤ) :
    ∀ k, ∀ r, (prior S r).card < k → stage S b (k + 1) r = stage S b k r := by
  intro k
  induction k with
  | zero => intro r h; omega
  | succ k ih =>
    intro r hk
    have e1 : stage S b (k + 1 + 1) r
        = b r - ∑ u ∈ prior S r, stage S b (k + 1) u * entry (u, column u) r := rfl
    have e2 : stage S b (k + 1) r
        = b r - ∑ u ∈ prior S r, stage S b k u * entry (u, column u) r := rfl
    rw [e1, e2]
    congr 1
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [ih u (by have := prior_card_lt S hu; omega)]

lemma stage_solves (S : Finset (Word n))
    (hS : ∀ u ∈ S, ∀ i j, i < j → column u i = column u j → u i < u j)
    (b : Word n → ℤ) (r : Word n) (hr : r ∈ S) :
    b r = ∑ u ∈ S, stage S b S.card u * entry (u, column u) r := by
  rw [sum_split S hS _ hr]
  have h2 := prior_card_lt_S S hr
  obtain ⟨K, hK⟩ : ∃ K, S.card = K + 1 := ⟨S.card - 1, by omega⟩
  rw [hK]
  rw [hK] at h2
  have e : stage S b (K + 1) r
      = b r - ∑ u ∈ prior S r, stage S b K u * entry (u, column u) r := rfl
  have hsum : ∑ u ∈ prior S r, stage S b (K + 1) u * entry (u, column u) r
      = ∑ u ∈ prior S r, stage S b K u * entry (u, column u) r := by
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have h1 := prior_card_lt S hu
    rw [stage_succ S b K u (by omega)]
  rw [e, hsum]
  ring

end OMA.P_mo_356424

open OMA.P_mo_356424 in
theorem OMA.solution : type_of% @OMA.S_mo_356424.main := by
  intro n T
  have hS : ∀ u ∈ standards T, ∀ i j, i < j → column u i = column u j → u i < u j :=
    fun u hu => (Finset.mem_filter.mp hu).2.2
  refine ⟨fun b c => ⟨fun hb r hr => ?_, fun hc r hr => ?_⟩, fun c hc r hr => ?_⟩
  · exact (stage_eq _ hS b c hb _ r hr (prior_card_lt_S _ hr)).symm
  · rw [stage_solves _ hS b r hr]
    exact Finset.sum_congr rfl (fun u hu => by rw [hc u hu])
  · unfold answer
    exact stage_eq _ hS (entry T) c (fun r _ => hc r) _ r hr (prior_card_lt_S _ hr)

#print axioms OMA.solution
