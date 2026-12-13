import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# E₆ to D₅ with charge: a uniform branching rule with ten free counters

Source: https://mathoverflow.net/questions/303540

We use the compact simply connected E₆ convention. For the physics notation
"SO(10) × U(1)" the actual subgroup is (Spin(10) × U(1))/ℤ₄. Working upstairs
retains the spin representations. For the group see
https://projecteuclid.org/doi/10.3836/tjm/1270042401.
We use Kostant's branching theorem in the common maximal torus case
(Knapp, Lie Groups Beyond an Introduction, Theorem 9.20) as the standard
character-coordinate description of multiplicity. We do not re-prove that
Lie-theoretic theorem. For root coordinates see Appendix A of
https://doi.org/10.1007/JHEP11(2015)024.

Write a weight (x,q) for the vector (x/2,q/(2√3)). Take D₅ positives
e_i ± e_j for i < j. The 16 remaining positives have q = 3 and x a sign
vector with an even number of minuses. Thus twice the ordinary D₅ Weyl
vector is (8,6,4,2,0) and the E₆ Weyl vector has charge 24. The four
adjacent swaps, the negative last swap and reflection in (-,-,-,-,+;3)
are the six simple reflections. The shifted highest weight is regular,
so each Weyl translate occurs once with its sign. A breadth-first orbit
of depth 36 suffices (length is at most the number of positive roots).

For dominant integral λ and D₅-dominant ν with its requested charge, the
multiplicity is the signed sum of complementary-root partition numbers
P(w(λ+ρ) - ρ - ν). The theorem computes this for all inputs. It eliminates
six counters in every term and supplies finite bounds for all the others.

Index coordinates around a pentagon. The minus sets of the 16 roots are
the empty set (counter z), the five edges i,i+1 (counters e i), five
diagonals i,i+2 (counters u (false,i)) and five complements of a vertex
(counters u (true,i)). At each coordinate the signed sum is the total
number of roots minus twice the number of minus signs there.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_303540

abbrev I := Fin 5
abbrev Weight := (I → ℤ) × ℤ
abbrev Free := (Bool × I) → ℕ
abbrev Edges := I → ℕ
abbrev Signed := ℤ × Weight

def rho : Weight := (fun i => 8 - 2 * (i.val : ℤ), 24)

def reflect (p : Weight) : Weight :=
  let x := p.1
  let t := (-x 0 - x 1 - x 2 - x 3 + x 4 + p.2) / 4
  (fun i => if i = 4 then x i - t else x i + t, p.2 - 3*t)

def neighbors (a : Signed) : Finset Signed :=
  let s := -a.1
  let x := a.2.1
  let q := a.2.2
  let swap : I → I → Signed := fun i j => (s, (fun k => if k = i then x j else if k = j then x i else x k, q))
  let negSwap : Weight := (fun k => if k = 3 then -x 4 else if k = 4 then -x 3 else x k, q)
  {a, swap 0 1, swap 1 2, swap 2 3, swap 3 4, (s, negSwap), (s, reflect a.2)}

def orbit (p : Weight) : ℕ → Finset Signed
  | 0 => {(1, p)}
  | n + 1 => (orbit p n).biUnion neighbors

def size (p : Weight) := (p.2 / 3).toNat

def extra (u : Free) (i : I) : ℕ :=
  u (false, i) + u (false, i + 3) + ∑ j : I, if j = i then 0 else u (true, j)

def Matches (p : Weight) (u : Free) (e : Edges) (z : ℕ) : Prop :=
  p.2 = 3 * (size p : ℤ) ∧
  (∑ j, u j) + (∑ i, e i) + z = size p ∧
  ∀ i, p.1 i + 2 * ((extra u i : ℤ) + e i + e (i + 4)) = (size p : ℤ)

noncomputable def partitions (p : Weight) : ℕ :=
  Nat.card {a : Free × Edges × ℕ // Matches p a.1 a.2.1 a.2.2}

def gap (p : Weight) (u : Free) (i : I) : ℤ :=
  (size p : ℤ) - p.1 i - 2 * (extra u i : ℤ)

def recover (p : Weight) (u : Free) : Edges := fun i =>
  let g := gap p u
  ((g i - g (i + 4) + g (i + 3) - g (i + 2) + g (i + 1)) / 4).toNat

def residue (p : Weight) (u : Free) : ℕ :=
  size p - ((∑ j, u j) + ∑ i, recover p u i)

def candidates (p : Weight) : Finset Free :=
  Finset.univ.image fun c : Bool × I → Fin (size p + 1) => fun j => (c j).val

def reduced (p : Weight) : Finset Free :=
  (candidates p).filter fun u => p.2 = 3 * (size p : ℤ) ∧
    (∑ j, u j) + (∑ i, recover p u i) + residue p u = size p ∧
    ∀ i, p.1 i + 2 * ((extra u i : ℤ) + recover p u i + recover p u (i + 4)) = (size p : ℤ)

noncomputable def branch (a b : Weight) : ℤ :=
  ∑ t ∈ orbit (a + rho) 36, t.1 * (partitions (t.2 - rho - b) : ℤ)

theorem main :
    (∀ p : Weight, partitions p = (reduced p).card) ∧
    ∀ a b : Weight, branch a b =
      ∑ t ∈ orbit (a + rho) 36, t.1 * ((reduced (t.2 - rho - b)).card : ℤ) := by
  sorry

end OMA.S_mo_303540
open OMA.S_mo_303540

lemma l303540_recover (p : Weight) (u : Free) (e : Edges)
    (h : ∀ i, p.1 i + 2 * ((extra u i : ℤ) + e i + e (i + 4)) = (size p : ℤ)) :
    recover p u = e := by
  funext i
  have a1 : i + 4 + 4 = i + 3 := by fin_cases i <;> rfl
  have a2 : i + 3 + 4 = i + 2 := by fin_cases i <;> rfl
  have a3 : i + 2 + 4 = i + 1 := by fin_cases i <;> rfl
  have a4 : i + 1 + 4 = i := by fin_cases i <;> rfl
  have h0 := h i
  have h1 := h (i + 4)
  have h2 := h (i + 3)
  have h3 := h (i + 2)
  have h4 := h (i + 1)
  rw [a1] at h1
  rw [a2] at h2
  rw [a3] at h3
  rw [a4] at h4
  have hn : gap p u i - gap p u (i + 4) + gap p u (i + 3) - gap p u (i + 2) + gap p u (i + 1)
      = 4 * (e i : ℤ) := by
    simp only [gap]; linarith
  show ((gap p u i - gap p u (i + 4) + gap p u (i + 3) - gap p u (i + 2) +
    gap p u (i + 1)) / 4).toNat = e i
  rw [hn]
  first | omega | simp

lemma l303540_cand (p : Weight) (u : Free) (h : ∀ j, u j ≤ size p) : u ∈ candidates p := by
  simp only [candidates, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun j => ⟨u j, Nat.lt_succ_of_le (h j)⟩, rfl⟩

lemma l303540_iff (p : Weight) (u : Free) (e : Edges) (z : ℕ) :
    Matches p u e z ↔ (u ∈ reduced p ∧ e = recover p u ∧ z = residue p u) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hrec : recover p u = e := l303540_recover p u e h3
    have hres : residue p u = z := by
      simp only [residue, hrec]; omega
    refine ⟨?_, hrec.symm, hres.symm⟩
    rw [reduced, Finset.mem_filter]
    refine ⟨l303540_cand p u fun j => ?_, ?_⟩
    · have := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    · rw [hrec, hres]
      exact ⟨h1, h2, h3⟩
  · rintro ⟨hu, rfl, rfl⟩
    exact (Finset.mem_filter.1 hu).2

lemma l303540_part1 (p : Weight) : partitions p = (reduced p).card := by
  classical
  let eqv : {a : Free × Edges × ℕ // Matches p a.1 a.2.1 a.2.2} ≃ ↥(reduced p) :=
    { toFun := fun a => ⟨a.1.1, ((l303540_iff p a.1.1 a.1.2.1 a.1.2.2).1 a.2).1⟩
      invFun := fun u => ⟨(u.1, recover p u.1, residue p u.1),
        (l303540_iff p u.1 _ _).2 ⟨u.2, rfl, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨u, e, z⟩, hm⟩
        obtain ⟨-, he, hz⟩ := (l303540_iff p u e z).1 hm
        subst he
        subst hz
        rfl
      right_inv := by
        rintro ⟨u, hu⟩
        rfl }
  rw [partitions, Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem OMA.solution : type_of% @OMA.S_mo_303540.main := by
  refine ⟨l303540_part1, fun a b => ?_⟩
  simp only [branch, l303540_part1]

#print axioms OMA.solution
