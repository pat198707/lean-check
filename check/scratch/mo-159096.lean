import Mathlib.Tactic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic

/-!
# An integer recurrence for the plethysm Symⁿ(Sym³)

Source: MathOverflow 159096, https://mathoverflow.net/questions/159096

For GL_d over ℂ use the usual character coordinates. Sym³ has one basis
monomial for each i ≤ j ≤ k. A multiset of n such monomials gives a basis
monomial of its n-th symmetric power. Hence its character is the coefficient
of t^n in ∏ (1 - t x_i x_j x_k)⁻¹. Truncating each factor at n suffices.

For a partition λ of 3n padded with zeros to d parts, the multiplicity of
the Schur module of highest weight λ is the coefficient at x^λ after
multiplication by ∏_{i<j}(1 - x_j/x_i). This is the bialternant formula:
after shifting by (d-1,...,0) only the identity permutation contributes a
strictly decreasing exponent. See Macdonald, Symmetric Functions and Hall
Polynomials, I §§3,8, and Kahle and Michałek, Plethysm and lattice point
counting, §2, https://arxiv.org/abs/1408.5708. We use the standard character
description of multiplicity, without formalizing Schur-Weyl theory itself.

For every d,n the answer is obtained by evaluating the same binary recurrence
at each such λ. No character values, decomposition tables or unspecified sums
are needed. The states are a suffix of the cubic weights, the remaining degree,
and an integer vector. At degree zero use the signed differences for the
remaining Weyl factors. Equal states can be memoized. We prove the recurrence
for every integer vector, including all dominant weights.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_159096

abbrev Weight (d : ℕ) := Fin d → ℤ
abbrev Poly (d : ℕ) := AddMonoidAlgebra ℤ (ℤ × Weight d)

variable {d : ℕ}

def unit (i : Fin d) : Weight d := fun j => if j = i then 1 else 0

def cubics (d : ℕ) : List (Weight d) :=
  (List.finRange d).flatMap fun i =>
    ((List.finRange d).filter (fun j => decide (i ≤ j))).flatMap fun j =>
      ((List.finRange d).filter (fun k => decide (j ≤ k))).map fun k =>
        unit i + unit j + unit k

def roots (d : ℕ) : List (Weight d) :=
  (List.finRange d).flatMap fun i =>
    ((List.finRange d).filter (fun j => decide (i < j))).map fun j => unit j - unit i

noncomputable def X (n : ℤ) (v : Weight d) : Poly d := AddMonoidAlgebra.single (n, v) 1

noncomputable def delta (r : List (Weight d)) : Poly d :=
  (r.map fun a => 1 - X 0 a).prod

noncomputable def series (N : ℕ) (w : List (Weight d)) : Poly d :=
  (w.map fun a => ∑ j ∈ Finset.range (N + 1), X 1 a ^ j).prod * delta (roots d)

def difference : List (Weight d) → Weight d → ℤ
  | [], u => if u = 0 then 1 else 0
  | a :: r, u => difference r u - difference r (u - a)

def includeWeight (a : Weight d) (F : ℕ → Weight d → ℤ) : ℕ → Weight d → ℤ
  | 0, u => F 0 u
  | n + 1, u => F (n + 1) u + includeWeight a F n (u - a)

def table : List (Weight d) → ℕ → Weight d → ℤ
  | [] => fun n u => if n = 0 then difference (roots d) u else 0
  | a :: w => includeWeight a (table w)

theorem main :
    ∀ (d n : ℕ) (u : Weight d),
      (series n (cubics d)).coeff ((n : ℤ), u) = table (cubics d) n u := by
  sorry

end OMA.S_mo_159096

open OMA.S_mo_159096

lemma mo159096_pw {d : ℕ} (a : Weight d) (j : ℕ) :
    (X 1 a : Poly d) ^ j = AddMonoidAlgebra.single ((j : ℤ), j • a) (1 : ℤ) := by
  unfold X
  rw [AddMonoidAlgebra.single_pow, one_pow]
  congr 1
  exact Prod.ext (by simp) (by simp)

lemma mo159096_cXmul {d : ℕ} (n : ℤ) (a : Weight d) (P : Poly d) (y : ℤ × Weight d) :
    (X n a * P).coeff y = P.coeff (y - (n, a)) := by
  unfold X
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

lemma mo159096_cpow {d : ℕ} (j : ℕ) (a : Weight d) (P : Poly d) (y : ℤ × Weight d) :
    (X 1 a ^ j * P).coeff y = P.coeff (y - ((j : ℤ), j • a)) := by
  rw [mo159096_pw, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

lemma mo159096_delta {d : ℕ} (r : List (Weight d)) (m : ℤ) (u : Weight d) :
    (delta r).coeff (m, u) = if m = 0 then difference r u else 0 := by
  induction r generalizing m u with
  | nil =>
    simp only [delta, List.map_nil, List.prod_nil, difference]
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hm : m = 0 <;> by_cases hu : u = 0 <;> simp [hm, hu, Prod.ext_iff, eq_comm]
  | cons a r ih =>
    have h : delta (a :: r) = (1 - X 0 a) * delta r := by
      simp only [delta, List.map_cons, List.prod_cons]
    rw [h, sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
      mo159096_cXmul, Prod.mk_sub_mk, sub_zero, ih, ih]
    by_cases hm : m = 0 <;> simp [hm, difference]

lemma mo159096_iw {d : ℕ} (a : Weight d) (F : ℕ → Weight d → ℤ) (k : ℕ) (u : Weight d) :
    includeWeight a F k u = ∑ j ∈ Finset.range (k + 1), F (k - j) (u - j • a) := by
  induction k generalizing u with
  | zero => simp [includeWeight]
  | succ k ih =>
    have h : includeWeight a F (k + 1) u = F (k + 1) u + includeWeight a F k (u - a) := rfl
    rw [h, ih, Finset.sum_range_succ' _ (k + 1)]
    simp only [Nat.sub_zero, zero_smul, sub_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show k + 1 - (j + 1) = k - j by omega, succ_nsmul, sub_add_eq_sub_sub, sub_right_comm]

lemma mo159096_gen {d : ℕ} (N : ℕ) (w : List (Weight d)) :
    (∀ m : ℤ, m < 0 → ∀ u, ((w.map fun a => ∑ j ∈ Finset.range (N + 1), X 1 a ^ j).prod *
        delta (roots d)).coeff (m, u) = 0) ∧
    (∀ k : ℕ, k ≤ N → ∀ u, ((w.map fun a => ∑ j ∈ Finset.range (N + 1), X 1 a ^ j).prod *
        delta (roots d)).coeff ((k : ℤ), u) = table w k u) := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    refine ⟨fun m hm u => ?_, fun k _ u => ?_⟩
    · rw [mo159096_delta, if_neg (by omega)]
    · rw [mo159096_delta]
      simp [table]
  | cons a w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set R := (w.map fun a => ∑ j ∈ Finset.range (N + 1), X 1 a ^ j).prod * delta (roots d)
      with hR
    have hexp : ∀ y, (((a :: w).map fun a => ∑ j ∈ Finset.range (N + 1), X 1 a ^ j).prod *
        delta (roots d)).coeff y = ∑ j ∈ Finset.range (N + 1), R.coeff (y - ((j : ℤ), j • a)) := by
      intro y
      rw [List.map_cons, List.prod_cons, mul_assoc, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun j _ => mo159096_cpow j a R y
    refine ⟨fun m hm u => ?_, fun k hk u => ?_⟩
    · rw [hexp]
      apply Finset.sum_eq_zero
      intro j _
      rw [Prod.mk_sub_mk]
      exact ih1 _ (by omega) _
    · rw [hexp, show table (a :: w) k u = includeWeight a (table w) k u from rfl, mo159096_iw]
      rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : k + 1 ≤ N + 1))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [Prod.mk_sub_mk, show (k : ℤ) - j = ((k - j : ℕ) : ℤ) by omega]
        exact ih2 _ (by omega) _
      · intro j hj hjk
        have : k < j := by simp at hj hjk; omega
        rw [Prod.mk_sub_mk]
        exact ih1 _ (by omega) _

theorem OMA.solution : type_of% @OMA.S_mo_159096.main := by
  intro d n u
  exact (mo159096_gen n (cubics d)).2 n le_rfl u

#print axioms OMA.solution
