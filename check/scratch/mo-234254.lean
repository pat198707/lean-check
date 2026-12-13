import Mathlib

/-!
# An obstruction to tracking a single path for an overdetermined system

Source: https://mathoverflow.net/questions/234254

The question asks whether tracking a single homotopy path can suffice when the
target solutions differ only by permutation. In a comment, the author chooses
the start system (G(x)=F(x)-F(a)), where (a) is a known start solution,
and uses (tF(x)+(1-t)G(x)=0). Another comment asks whether the intermediate
overdetermined systems can have no solutions.

For this homotopy, a counterexample already has the degree profile in the
question with (n=7) and (k=2): nine unknowns and respectively (1,7,21,35)
equations of degrees (1,2,3,4). The target has exactly two distinct solutions
related by exchanging the first two coordinates. In particular, both solutions
are isolated. For every start point with nonzero third coordinate, the start
fiber contains that point, but every intermediate fiber is empty. The
emptiness holds even for complex parameters other than the two endpoints.
-/

namespace OMA.S_mo_234254

abbrev Point := Fin 9 → ℂ

inductive Equation
  | linear
  | quadratic (i : Fin 7)
  | cubic (i : Fin 21)
  | quartic (i : Fin 35)

def degree : Equation → ℕ
  | .linear => 1
  | .quadratic _ => 2
  | .cubic _ => 3
  | .quartic _ => 4

abbrev System := Equation → MvPolynomial (Fin 9) ℂ

def zeros (F : System) : Set Point :=
  {x | ∀ e, MvPolynomial.eval x (F e) = 0}

/-- The equation after expanding the straight-line homotopy with start system
(G(x)=F(x)-F(a)). -/
def fiber (F : System) (a : Point) (t : ℂ) : Set Point :=
  {x | ∀ e, MvPolynomial.eval x (F e) = (1 - t) * MvPolynomial.eval a (F e)}

theorem main :
    ∃ (F : System) (p : Point),
      (∀ e, (F e).totalDegree = degree e) ∧
      p ≠ p ∘ Equiv.swap (0 : Fin 9) 1 ∧
      zeros F = {p, p ∘ Equiv.swap (0 : Fin 9) 1} ∧
      ∀ a : Point, a ∈ fiber F a 0 ∧
        (a 2 ≠ 0 → ∀ t : ℂ, t ≠ 0 → t ≠ 1 → fiber F a t = ∅) := by
  sorry

end OMA.S_mo_234254

open OMA.S_mo_234254

open MvPolynomial in
noncomputable def mo234254F : System
  | .linear => X 0 + X 1 - 1
  | .quadratic i => ![X 2 ^ 2, X 0 * X 1, X 3 ^ 2, X 4 ^ 2, X 5 ^ 2, X 6 ^ 2, X 7 ^ 2] i
  | .cubic i => if i = 0 then X 8 ^ 3 else X 2 ^ 3
  | .quartic _ => X 2 ^ 4

def mo234254p : Point := ![1, 0, 0, 0, 0, 0, 0, 0, 0]

lemma mo234254_swap : mo234254p ∘ Equiv.swap (0 : Fin 9) 1 = ![0, 1, 0, 0, 0, 0, 0, 0, 0] := by
  funext i; fin_cases i <;> simp [mo234254p, Equiv.swap_apply_def]

open MvPolynomial in
lemma mo234254_deg_lin : (X 0 + X 1 - 1 : MvPolynomial (Fin 9) ℂ).totalDegree = 1 := by
  apply le_antisymm
  · refine (totalDegree_sub _ _).trans ?_
    refine max_le ((totalDegree_add _ _).trans ?_) (by simp)
    simp
  · by_contra h
    push_neg at h
    have h0 : (X 0 + X 1 - 1 : MvPolynomial (Fin 9) ℂ).totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have e1 := congrArg (eval (0 : Fin 9 → ℂ)) h0
    have e2 := congrArg (eval mo234254p) h0
    simp [mo234254p] at e1 e2

open MvPolynomial in
lemma mo234254_deg (e : Equation) : (mo234254F e).totalDegree = degree e := by
  cases e with
  | linear => exact mo234254_deg_lin
  | quadratic i =>
    fin_cases i <;> simp [mo234254F, degree, totalDegree_X_pow]
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _)]
    simp
  | cubic i =>
    simp only [mo234254F, degree]
    split_ifs <;> simp [totalDegree_X_pow]
  | quartic i => simp [mo234254F, degree, totalDegree_X_pow]

theorem OMA.solution : type_of% @OMA.S_mo_234254.main := by
  refine ⟨mo234254F, mo234254p, mo234254_deg, ?_, ?_, ?_⟩
  · rw [mo234254_swap]
    intro h
    have := congrFun h 0
    simp [mo234254p] at this
  · rw [mo234254_swap]
    ext x
    simp only [zeros, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have hl := h .linear
      have q0 := h (.quadratic 0)
      have q1 := h (.quadratic 1)
      have q2 := h (.quadratic 2)
      have q3 := h (.quadratic 3)
      have q4 := h (.quadratic 4)
      have q5 := h (.quadratic 5)
      have q6 := h (.quadratic 6)
      have c0 := h (.cubic 0)
      simp [mo234254F] at hl q0 q1 q2 q3 q4 q5 q6 c0
      rcases q1 with h0 | h1
      · right
        have h1 : x 1 = 1 := by linear_combination hl - h0
        funext i; fin_cases i <;> simp [h0, h1, q0, q2, q3, q4, q5, q6, c0]
      · left
        have h0 : x 0 = 1 := by linear_combination hl - h1
        funext i; fin_cases i <;> simp [mo234254p, h0, h1, q0, q2, q3, q4, q5, q6, c0]
    · rintro (rfl | rfl) e
      · cases e with
        | linear => simp [mo234254F, mo234254p]
        | quadratic i => fin_cases i <;> simp [mo234254F, mo234254p]
        | cubic i => simp only [mo234254F]; split_ifs <;> simp [mo234254p]
        | quartic i => simp [mo234254F, mo234254p]
      · cases e with
        | linear => simp [mo234254F]
        | quadratic i => fin_cases i <;> simp [mo234254F]
        | cubic i => simp only [mo234254F]; split_ifs <;> simp
        | quartic i => simp [mo234254F]
  · intro a
    refine ⟨fun e => by simp, ?_⟩
    intro ha t ht0 ht1
    ext x
    simp only [fiber, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h2 := h (.quadratic 0)
    have h3 := h (.cubic 1)
    simp [mo234254F] at h2 h3
    have key : (1 - t) ^ 2 * (1 - t - 1) * a 2 ^ 6 = 0 := by
      linear_combination (x 2 ^ 3 + (1 - t) * a 2 ^ 3) * h3 -
        (x 2 ^ 4 + x 2 ^ 2 * (1 - t) * a 2 ^ 2 + (1 - t) ^ 2 * a 2 ^ 4) * h2
    have hs : (1 - t) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
    have hs1 : (1 - t - 1) ≠ 0 := by
      intro h'; apply ht0; linear_combination -h'
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs) hs1) (pow_ne_zero _ ha)) key

#print axioms OMA.solution
