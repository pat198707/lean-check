import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Option

/-!
# Three paired reading times: what can ranks and follow-up tests establish?

Source: Mark Bittman, MathOverflow 10958, "ANOVA analysis with no
homogeneity of variances".
https://mathoverflow.net/questions/10958/anova-analysis-with-no-homogeneity-of-variances

Use one prespecified time summary per user and interface. The three
observations from one user form a single block. The question has two
different answers depending on the null hypothesis.

* For arithmetic means, ranking, transforming, or switching to Friedman
  cannot give a powerful distribution-free finite-sample test based just
  on equality of means. Even on the class of arbitrary finitely supported
  nonnegative triplets, allowing unequal variances and no common time cap,
  ANY randomized test of n independent users controlling size at α on the
  equal-means null has power at most α at EVERY law in this class. This is
  a paired version of the contamination argument of Bahadur and Savage,
  "The Nonexistence of Certain Statistical Procedures in Nonparametric
  Problems" (1956). Each law here has finite moments of every order.
* For a randomization or exchangeability null, retain the user blocks.
  For example, use the sum of the squared column sums of within-user
  midranks (Friedman ordering), permuting the three labels within each
  user when the null permits those permutations. The result below holds
  for every statistic, includes ties, and permits repeated scores. Label
  each randomization orbit by a representative. Equal mass within each
  orbit gives an exact finite reference distribution. See Hemerik and
  Goeman, "Exact testing with random permutations", Theorem 1,
  doi:10.1007/s11749-017-0571-1. A variance discrepancy does not justify
  exchangeability. No preliminary transformation is required by this test.
* For follow-up comparisons compatible with unequal variances, a different
  target is whether either UI wins more often in a paired comparison.
  For each pair record only win, loss, or tie per user. Conditional on the
  tie positions, independent fair non-tied signs give equal probabilities
  within that pair's sign patterns. Use the absolute win-loss imbalance as
  score. Equivalently take the joint finite table of all signs and group
  outcomes for each test by its marginal sign pattern, using the marginal
  probabilities for that test. The second conclusion allows a different
  observation map and orbit partition per comparison. With three pairs use
  β = α/3. This controls the chance of any false rejection even if only
  some pair nulls hold, without independence between the comparisons.
  It also covers a single omnibus test at β = α.
-/

-- Credit: @fallen-blossom

open scoped Classical
open Finset

namespace OMA.S_mo_10958

abbrev Times := Fin 3 → ℝ

def Law {Ω : Type} [Fintype Ω] (w : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

noncomputable def power {n : ℕ} (test : (Fin n → Times) → ℝ)
    {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (t : Ω → Times) : ℝ :=
  ∑ s : Fin n → Ω, (∏ i, w (s i)) * test (fun i => t (s i))

noncomputable def mass {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (A : Ω → Prop) : ℝ :=
  ∑ x, if A x then w x else 0

def Reject {S : Type} [Fintype S] (block : S → S) (score : S → ℝ)
    (β : ℝ) (x : S) : Prop :=
  let B := univ.filter (fun y => block y = block x)
  ((B.filter fun y => score x ≤ score y).card : ℝ) ≤ β * B.card

theorem main :
    (∀ (n : ℕ) (test : (Fin n → Times) → ℝ) (α : ℝ), 0 ≤ α →
      (∀ s, 0 ≤ test s ∧ test s ≤ 1) →
      (∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (t : Ω → Times),
        Law w → (∀ x i, 0 ≤ t x i) →
        (∀ i j, ∑ x, w x * t x i = ∑ x, w x * t x j) → power test w t ≤ α) →
      ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (t : Ω → Times),
        Law w → (∀ x i, 0 ≤ t x i) → power test w t ≤ α) ∧
    (∀ (Ω S ι : Type) [Fintype Ω] [Fintype S] [Fintype ι]
      (w : Ω → ℝ) (obs : ι → Ω → S) (block : ι → S → S) (score : ι → S → ℝ)
      (I : Finset ι) (β : ℝ), Law w → 0 ≤ β →
      (∀ i ∈ I, ∀ x y, block i x = block i y →
        mass w (fun a => obs i a = x) = mass w (fun a => obs i a = y)) →
      mass w (fun a => ∃ i ∈ I, Reject (block i) (score i) β (obs i a)) ≤
        I.card * β) := by
  sorry

end OMA.S_mo_10958


open OMA.S_mo_10958
open scoped Classical
open Finset

lemma mo10958_sub {n : ℕ} {Ω : Type} [Fintype Ω] (f : (Fin n → Option Ω) → ℝ)
    (hf : ∀ s, 0 ≤ f s) : ∑ s : Fin n → Ω, f (fun i => some (s i)) ≤ ∑ s, f s := by
  let e : (Fin n → Ω) ↪ (Fin n → Option Ω) :=
    ⟨fun s i => some (s i), fun a b h => funext fun i => Option.some_injective _ (congrFun h i)⟩
  have hmap : ∑ s' ∈ Finset.univ.map e, f s' = ∑ s : Fin n → Ω, f (e s) :=
    Finset.sum_map Finset.univ e f
  calc ∑ s : Fin n → Ω, f (fun i => some (s i)) = ∑ s' ∈ Finset.univ.map e, f s' := hmap.symm
    _ ≤ ∑ s', f s' := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun s' _ _ => hf s')

lemma mo10958_contam {n : ℕ} (test : (Fin n → Times) → ℝ) (htest : ∀ s, 0 ≤ test s ∧ test s ≤ 1)
    {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (t : Ω → Times) (hw : Law w) (ht : ∀ x i, 0 ≤ t x i)
    (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (w' : Option Ω → ℝ) (t' : Option Ω → Times), Law w' ∧ (∀ x i, 0 ≤ t' x i) ∧
      (∀ i j, ∑ x, w' x * t' x i = ∑ x, w' x * t' x j) ∧
      (1 - ε) ^ n * power test w t ≤ power test w' t' := by
  set M : ℝ := ∑ i, ∑ x, w x * t x i with hM
  have hm : ∀ i, 0 ≤ ∑ x, w x * t x i := fun i =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hw.1 x) (ht x i)
  have hmM : ∀ i, ∑ x, w x * t x i ≤ M := fun i =>
    Finset.single_le_sum (f := fun i => ∑ x, w x * t x i) (fun j _ => hm j) (Finset.mem_univ i)
  let w' : Option Ω → ℝ := fun o => Option.elim o ε (fun x => (1 - ε) * w x)
  let t' : Option Ω → Times :=
    fun o => Option.elim o (fun i => (M - (1 - ε) * ∑ x, w x * t x i) / ε) t
  have hw'0 : ∀ o, 0 ≤ w' o := by
    rintro (_ | x)
    · exact h0.le
    · exact mul_nonneg (by linarith) (hw.1 x)
  refine ⟨w', t', ⟨hw'0, ?_⟩, ?_, ?_, ?_⟩
  · rw [Fintype.sum_option]
    simp only [w', Option.elim_none, Option.elim_some, ← Finset.mul_sum, hw.2]
    ring
  · rintro (_ | x) i
    · simp only [t', Option.elim_none]
      apply div_nonneg _ h0.le
      have := hmM i
      have := hm i
      nlinarith
    · exact ht x i
  · have hall : ∀ i, ∑ x, w' x * t' x i = M := by
      intro i
      rw [Fintype.sum_option]
      simp only [w', t', Option.elim_none, Option.elim_some]
      have e1 : ∑ x, (1 - ε) * w x * t x i = (1 - ε) * ∑ x, w x * t x i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      have e2 : ε * ((M - (1 - ε) * ∑ x, w x * t x i) / ε) = M - (1 - ε) * ∑ x, w x * t x i :=
        mul_div_cancel₀ _ h0.ne'
      rw [e1, e2]
      ring
    intro i j
    rw [hall i, hall j]
  · unfold power
    have hP : ∑ s : Fin n → Ω, (∏ i, w' (some (s i))) * test (fun i => t' (some (s i))) =
        (1 - ε) ^ n * ∑ s : Fin n → Ω, (∏ i, w (s i)) * test (fun i => t (s i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [w', t', Option.elim_some, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      ring
    rw [← hP]
    exact mo10958_sub (fun s' => (∏ i, w' (s' i)) * test (fun i => t' (s' i)))
      (fun s' => mul_nonneg (Finset.prod_nonneg fun i _ => hw'0 _) (htest _).1)

lemma mo10958_part1 : ∀ (n : ℕ) (test : (Fin n → Times) → ℝ) (α : ℝ), 0 ≤ α →
      (∀ s, 0 ≤ test s ∧ test s ≤ 1) →
      (∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (t : Ω → Times),
        Law w → (∀ x i, 0 ≤ t x i) →
        (∀ i j, ∑ x, w x * t x i = ∑ x, w x * t x j) → power test w t ≤ α) →
      ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (t : Ω → Times),
        Law w → (∀ x i, 0 ≤ t x i) → power test w t ≤ α := by
  intro n test α hα htest hsize Ω _ w t hw ht
  set P := power test w t with hPdef
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun s _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hw.1 _) (htest _).1
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 → P ≤ α + n * ε * P := by
    intro ε h0 h1
    obtain ⟨w', t', hw', ht', hm', hle⟩ := mo10958_contam test htest w t hw ht ε h0 h1
    have h2 := hle.trans (hsize _ w' t' hw' ht' hm')
    have hb := one_add_mul_le_pow (a := -ε) (by linarith) n
    rw [← sub_eq_add_neg] at hb
    have : (1 + n * -ε) * P ≤ (1 - ε) ^ n * P := mul_le_mul_of_nonneg_right hb hP0
    nlinarith
  apply le_of_forall_pos_lt_add
  intro δ hδ
  set ε : ℝ := δ / (δ + 2 * (n * P + 1)) with hε
  have hnP : 0 ≤ (n : ℝ) * P := mul_nonneg (Nat.cast_nonneg n) hP0
  have hden : 0 < δ + 2 * (n * P + 1) := by linarith
  have hεe : ε * (δ + 2 * (n * P + 1)) = δ := div_mul_cancel₀ _ hden.ne'
  have hε0 : 0 < ε := div_pos hδ hden
  have hε1 : ε < 1 := (div_lt_one hden).2 (by linarith)
  have h := key ε hε0 hε1
  have h3 : δ - n * ε * P = ε * (δ + n * P + 2) := by linear_combination (-1 : ℝ) * hεe
  have h4 : 0 < ε * (δ + n * P + 2) := mul_pos hε0 (by linarith)
  linarith

lemma mo10958_rej_card {S : Type} [Fintype S] (block : S → S) (score : S → ℝ) (β : ℝ)
    (hβ : 0 ≤ β) (y : S) :
    (((univ.filter fun x => block x = block y).filter fun x => Reject block score β x).card : ℝ)
      ≤ β * (univ.filter fun x => block x = block y).card := by
  set R := ((univ.filter fun x => block x = block y).filter fun x => Reject block score β x)
    with hRdef
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hR]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨x0, hx0R, hmin⟩ := R.exists_min_image score hR
    have hx0 := Finset.mem_filter.1 hx0R
    have hb : block x0 = block y := (Finset.mem_filter.1 hx0.1).2
    have hsub : R ⊆ (univ.filter fun z => block z = block x0).filter
        fun z => score x0 ≤ score z := by
      intro z hz
      have hz' := Finset.mem_filter.1 hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [hb]; exact (Finset.mem_filter.1 hz'.1).2, hmin z hz⟩
    have hBeq : (univ.filter fun z => block z = block x0) =
        (univ.filter fun z => block z = block y) := by rw [hb]
    calc (R.card : ℝ) ≤ (((univ.filter fun z => block z = block x0).filter
          fun z => score x0 ≤ score z).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ β * (univ.filter fun z => block z = block x0).card := hx0.2
      _ = β * (univ.filter fun z => block z = block y).card := by rw [hBeq]

lemma mo10958_single {Ω S : Type} [Fintype Ω] [Fintype S] (w : Ω → ℝ) (obs : Ω → S)
    (block : S → S) (score : S → ℝ) (β : ℝ) (hw : Law w) (hβ : 0 ≤ β)
    (hinv : ∀ x y, block x = block y →
      mass w (fun a => obs a = x) = mass w (fun a => obs a = y)) :
    mass w (fun a => Reject block score β (obs a)) ≤ β := by
  set μ : S → ℝ := fun x => mass w (fun a => obs a = x) with hμ
  have hpush : ∀ (A : S → Prop), mass w (fun a => A (obs a)) =
      ∑ x, μ x * (if A x then 1 else 0) := by
    intro A
    simp only [μ, mass, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (obs a)]
    · by_cases hA : A (obs a) <;> simp [hA]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => Finset.sum_nonneg fun a _ => by
    split_ifs <;> simp [hw.1 a]
  have hμ1 : ∑ x, μ x = 1 := by
    simp only [μ, mass]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq, hw.2]
  rw [hpush (Reject block score β)]
  set B : S → Finset S := fun x => univ.filter fun z => block z = block x with hB
  have hc : ∀ x, 0 < ((B x).card : ℝ) := fun x => by
    have : x ∈ B x := by simp [B]
    exact_mod_cast Finset.card_pos.2 ⟨x, this⟩
  have hBe : ∀ x y, x ∈ B y → B x = B y := by
    intro x y hx
    have : block x = block y := by simpa [B] using hx
    simp only [B, this]
  have hmemB : ∀ x y, x ∈ B y ↔ block x = block y := by
    intro x y; simp [B]
  set r : S → ℝ := fun x => if Reject block score β x then 1 else 0 with hr
  have step1 : ∀ x, μ x * r x = ∑ y ∈ B x, μ y * r x / (B x).card := by
    intro x
    rw [Finset.sum_congr rfl (fun y hy => by
      rw [show μ y = μ x from hinv y x ((hmemB y x).1 hy)])]
    rw [Finset.sum_const, nsmul_eq_mul]
    have := (hc x).ne'
    field_simp
  calc ∑ x, μ x * r x = ∑ x, ∑ y ∈ B x, μ y * r x / (B x).card :=
        Finset.sum_congr rfl fun x _ => step1 x
    _ = ∑ y, ∑ x ∈ B y, μ y * r x / (B x).card := by
        apply Finset.sum_comm'
        intro x y
        simp only [Finset.mem_univ, true_and, and_true, hmemB]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
    _ = ∑ y, ∑ x ∈ B y, μ y * r x / (B y).card :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => by rw [hBe x y hx]
    _ = ∑ y, μ y / (B y).card * ∑ x ∈ B y, r x := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ y, μ y / (B y).card * (β * (B y).card) := by
        refine Finset.sum_le_sum fun y _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hμ0 y) (hc y).le)
        simp only [r, Finset.sum_boole]
        exact mo10958_rej_card block score β hβ y
    _ = ∑ y, β * μ y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have := (hc y).ne'
        field_simp
    _ = β := by rw [← Finset.mul_sum, hμ1, mul_one]

lemma mo10958_part2 : ∀ (Ω S ι : Type) [Fintype Ω] [Fintype S] [Fintype ι]
      (w : Ω → ℝ) (obs : ι → Ω → S) (block : ι → S → S) (score : ι → S → ℝ)
      (I : Finset ι) (β : ℝ), Law w → 0 ≤ β →
      (∀ i ∈ I, ∀ x y, block i x = block i y →
        mass w (fun a => obs i a = x) = mass w (fun a => obs i a = y)) →
      mass w (fun a => ∃ i ∈ I, Reject (block i) (score i) β (obs i a)) ≤
        I.card * β := by
  intro Ω S ι _ _ _ w obs block score I β hw hβ hinv
  calc mass w (fun a => ∃ i ∈ I, Reject (block i) (score i) β (obs i a))
      ≤ ∑ i ∈ I, mass w (fun a => Reject (block i) (score i) β (obs i a)) := by
        simp only [mass]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro a _
        split_ifs with h
        · obtain ⟨i0, hi0, hr⟩ := h
          have := Finset.single_le_sum
            (f := fun i => if Reject (block i) (score i) β (obs i a) then w a else 0)
            (fun i _ => by split_ifs <;> simp [hw.1 a]) hi0
          simpa [hr] using this
        · exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hw.1 a]
    _ ≤ ∑ i ∈ I, β := Finset.sum_le_sum fun i hi =>
        mo10958_single w (obs i) (block i) (score i) β hw hβ (hinv i hi)
    _ = I.card * β := by simp [Finset.sum_const, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_10958.main :=
  ⟨mo10958_part1, mo10958_part2⟩

#print axioms OMA.solution
