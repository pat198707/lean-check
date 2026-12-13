import Mathlib

/-!
# Countable choice and program extraction

Source: https://mathoverflow.net/questions/258710

Countable choice takes `∀ n, ∃ x, P n x` to `∃ f, ∀ n, P n (f n)`.
The question asks what program this provides, and requests a practical example.
Senjak's answer gives a selector when each input includes its witness as data.
Bauer's comment distinguishes this input from existence in `Prop`. Senjak's
follow-up asks whether a classically total predicate can require a
noncomputable selector. We state both forms and exhibit a total Boolean-valued
relation with no computable selector.

For the Cauchy example in the question, a selector of tail indices gives a
modulus. We use precision `1/(n+1)` to index positive denominators by naturals.
The sequence `u(n) = 1/(n+1)` supplies a concrete modulus example.

For Bishop's lemma, a located distance `d` is a lower bound on the distances
from `x` to `A`, with an approximating point in `A` at every positive
precision. For complete `A`, there is `a ∈ A` with `0 < dist x a → 0 < d`.
We also state the witness-based construction: use the supplied approximating
points and a Boolean test at each scale. The test certifies either `0 < d`
or `d < 1/(n+1)`. The output is a modulated sequence in `A` whose limits
satisfy the implication. Supplying the approximating points as data accounts
for the choice used when locatedness supplies only their existence.
-/

namespace OMA.S_mo_258710

def ChoiceOperator :=
  (X : Type) → (P : ℕ → X → Prop) →
    ((n : ℕ) → {x : X // P n x}) → {f : ℕ → X // ∀ n, P n (f n)}

def reciprocal (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

def CauchyTail (u : ℕ → ℚ) (n N : ℕ) : Prop :=
  ∀ k m : ℕ, N ≤ k → N ≤ m → |u k - u m| ≤ reciprocal n

noncomputable def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def LocatedDistance {X : Type} [MetricSpace X] (A : Set X) (x : X) (d : ℝ) : Prop :=
  (∀ a ∈ A, d ≤ dist x a) ∧ (∀ ε > 0, ∃ a ∈ A, dist x a < d + ε)

def BishopSequence {X : Type} [MetricSpace X]
    (A : Set X) (x : X) (d : ℝ) (s : ℕ → X) : Prop :=
  (∀ n, s n ∈ A) ∧
    (∀ n k m : ℕ, n ≤ k → n ≤ m → dist (s k) (s m) ≤ 4 * scale n) ∧
    (∀ a : X, Filter.Tendsto s Filter.atTop (nhds a) → 0 < dist x a → 0 < d)

theorem main :
    (∀ (X : Type) (P : ℕ → X → Prop),
      (∀ n, ∃ x, P n x) → ∃ f : ℕ → X, ∀ n, P n (f n)) ∧
    (∃ select : ChoiceOperator,
      (∀ X P h n, (select X P h).val n = (h n).val) ∧
      (∀ u : ℕ → ℚ, (∀ n, ∃ N, CauchyTail u n N) →
        ∃ f : ℕ → ℕ, ∀ n, CauchyTail u n (f n)) ∧
      ∃ h : (n : ℕ) → {N : ℕ // CauchyTail reciprocal n N},
        ∀ n, (select ℕ (CauchyTail reciprocal) h).val n = n) ∧
    (∃ P : ℕ → Bool → Prop,
      (∀ n, ∃ b, P n b) ∧ (∀ f : ℕ → Bool, (∀ n, P n (f n)) → ¬Computable f)) ∧
    (∀ {X : Type} [MetricSpace X] (A : Set X) (x : X) (d : ℝ)
      (p : (n : ℕ) → {a : X // a ∈ A ∧ dist x a < d + scale n})
      (test : ℕ → Bool),
      (∀ n, test n = true → 0 < d) → (∀ n, test n = false → d < scale n) →
      ∃ s : ℕ → X, BishopSequence A x d s) ∧
    (∀ {X : Type} [MetricSpace X] (A : Set X) (x : X) (d : ℝ),
      IsComplete A → LocatedDistance A x d → ∃ a ∈ A, 0 < dist x a → 0 < d) := by
  sorry

theorem mo258710_rec (n k : ℕ) (hnk : n ≤ k) :
    0 ≤ reciprocal k ∧ reciprocal k ≤ reciprocal n := by
  unfold reciprocal
  have h1 : (n : ℚ) ≤ k := by exact_mod_cast hnk
  constructor
  · positivity
  · apply one_div_le_one_div_of_le (by positivity)
    linarith

theorem mo258710_tail (n : ℕ) : CauchyTail reciprocal n n := by
  intro k m hk hm
  obtain ⟨hk0, hk1⟩ := mo258710_rec n k hk
  obtain ⟨hm0, hm1⟩ := mo258710_rec n m hm
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem mo258710_halt : ∃ P : ℕ → Bool → Prop,
    (∀ n, ∃ b, P n b) ∧ (∀ f : ℕ → Bool, (∀ n, P n (f n)) → ¬Computable f) := by
  refine ⟨fun n b => (b = true ↔
    (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom), ?_, ?_⟩
  · intro n
    by_cases hd : (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom
    · exact ⟨true, by simp [hd]⟩
    · exact ⟨false, by simp [hd]⟩
  · intro f hf hc
    apply ComputablePred.halting_problem 0
    rw [ComputablePred.computable_iff]
    refine ⟨fun c => f (Encodable.encode c), hc.comp Computable.encode, ?_⟩
    funext c
    have := hf (Encodable.encode c)
    simp only [Denumerable.ofNat_encode] at this
    exact propext this.symm

theorem mo258710_scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

theorem mo258710_scale_anti (n k : ℕ) (hnk : n ≤ k) : scale k ≤ scale n := by
  unfold scale
  have h1 : (n : ℝ) ≤ k := by exact_mod_cast hnk
  apply one_div_le_one_div_of_le (by positivity)
  linarith

theorem mo258710_scale_tendsto : Filter.Tendsto scale Filter.atTop (nhds 0) := by
  unfold scale
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem mo258710_bishop {X : Type} [MetricSpace X] (A : Set X) (x : X) (d : ℝ)
    (p : (n : ℕ) → {a : X // a ∈ A ∧ dist x a < d + scale n}) :
    ∃ s : ℕ → X, BishopSequence A x d s := by
  by_cases hd : 0 < d
  · refine ⟨fun _ => (p 0).val, fun _ => (p 0).2.1, ?_, fun _ _ _ => hd⟩
    intro n k m _ _
    simp only [dist_self]
    have := mo258710_scale_pos n
    linarith
  · push_neg at hd
    have hp : ∀ n, dist x (p n).val < 2 * scale n := by
      intro n
      have h1 := (p n).2.2
      have h2 := mo258710_scale_pos n
      linarith
    refine ⟨fun n => (p n).val, fun n => (p n).2.1, ?_, ?_⟩
    · intro n k m hk hm
      have hk' := hp k
      have hm' := hp m
      have hk2 := mo258710_scale_anti n k hk
      have hm2 := mo258710_scale_anti n m hm
      have htri := dist_triangle_left (p k).val (p m).val x
      linarith
    · intro a ha hxa
      exfalso
      have hlim : Filter.Tendsto (fun n => (p n).val) Filter.atTop (nhds x) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have h2 : Filter.Tendsto (fun n => 2 * scale n) Filter.atTop (nhds 0) := by
          simpa using mo258710_scale_tendsto.const_mul 2
        refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h2
        rw [dist_comm]
        exact (hp n).le
      have := tendsto_nhds_unique ha hlim
      subst this
      simp at hxa

theorem mo258710_complete {X : Type} [MetricSpace X] (A : Set X) (x : X) (d : ℝ)
    (hA : IsComplete A) (hL : LocatedDistance A x d) : ∃ a ∈ A, 0 < dist x a → 0 < d := by
  by_cases hd : 0 < d
  · obtain ⟨a, ha, _⟩ := hL.2 1 one_pos
    exact ⟨a, ha, fun _ => hd⟩
  · push_neg at hd
    have hx : x ∈ closure A := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨a, ha, hda⟩ := hL.2 ε hε
      exact ⟨a, ha, by linarith⟩
    rw [hA.isClosed.closure_eq] at hx
    exact ⟨x, hx, fun h => by simp at h⟩

theorem main_proof :
    (∀ (X : Type) (P : ℕ → X → Prop),
      (∀ n, ∃ x, P n x) → ∃ f : ℕ → X, ∀ n, P n (f n)) ∧
    (∃ select : ChoiceOperator,
      (∀ X P h n, (select X P h).val n = (h n).val) ∧
      (∀ u : ℕ → ℚ, (∀ n, ∃ N, CauchyTail u n N) →
        ∃ f : ℕ → ℕ, ∀ n, CauchyTail u n (f n)) ∧
      ∃ h : (n : ℕ) → {N : ℕ // CauchyTail reciprocal n N},
        ∀ n, (select ℕ (CauchyTail reciprocal) h).val n = n) ∧
    (∃ P : ℕ → Bool → Prop,
      (∀ n, ∃ b, P n b) ∧ (∀ f : ℕ → Bool, (∀ n, P n (f n)) → ¬Computable f)) ∧
    (∀ {X : Type} [MetricSpace X] (A : Set X) (x : X) (d : ℝ)
      (p : (n : ℕ) → {a : X // a ∈ A ∧ dist x a < d + scale n})
      (test : ℕ → Bool),
      (∀ n, test n = true → 0 < d) → (∀ n, test n = false → d < scale n) →
      ∃ s : ℕ → X, BishopSequence A x d s) ∧
    (∀ {X : Type} [MetricSpace X] (A : Set X) (x : X) (d : ℝ),
      IsComplete A → LocatedDistance A x d → ∃ a ∈ A, 0 < dist x a → 0 < d) := by
  refine ⟨fun X P h => ⟨fun n => Classical.choose (h n), fun n => Classical.choose_spec (h n)⟩,
    ⟨fun X P h => ⟨fun n => (h n).val, fun n => (h n).2⟩, fun _ _ _ _ => rfl,
      fun u h => ⟨fun n => Classical.choose (h n), fun n => Classical.choose_spec (h n)⟩,
      ⟨fun n => ⟨n, mo258710_tail n⟩, fun _ => rfl⟩⟩,
    mo258710_halt,
    fun A x d p _ _ _ => mo258710_bishop A x d p,
    fun A x d hA hL => mo258710_complete A x d hA hL⟩

#print axioms main_proof

end OMA.S_mo_258710
