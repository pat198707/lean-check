import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-!
# Integer programming with binomial Gröbner bases versus rounding

Source: teller, MathOverflow 247019, "Integer programming and Groebner basis".
https://mathoverflow.net/questions/247019/integer-programming-and-groebner-basis

The question asks for complexity literature or comparisons with classical
integer programming, and singles out binomials in a follow-up. A direct
reference is Diego Cifuentes and Shmuel Onn, "On the Complexity of Toric
Ideals", https://arxiv.org/pdf/1902.01484 . Section 3, Corollary 3.5 (p. 7)
gives strong NP-hardness for computing even a non-reduced basis for the
orders studied there. Section 5, Theorem 5.2 and the procedure just after it
(pp. 11–12) treat membership and construction with structural parameters.
For the connection to test sets see Hoşten and Thomas, "Gröbner Bases and
Integer Programming", §2, doi:10.1017/CBO9780511565847.008.

Here is an independent, explicit comparison. In 4n+1 nonnegative integer
variables, maximize the shared variable y subject to
  xᵢ + zᵢ = bᵢ,   uᵢ + vᵢ = cᵢ,   xᵢ + uᵢ + m y = dᵢ.
There are 3n rows. On each fiber this objective is equivalent to minimizing
the sum of all xᵢ and uᵢ, a nonnegative monomial weight. The exponent of a
monomial is a Point. Binomials of the toric ideal correspond to distinct
points in the same fiber. Divides is ordinary monomial divisibility.

Any binomial Gröbner basis for an order refining the weight has a set of
leading exponents satisfying LeadCover. Indeed, in every relation with a
strict cost improvement the worse term is leading, hence divisible by a
basis lead. We even allow the covering leads themselves to come from ties.
We prove a lower bound of (m+1)^n distinct leads. This is sharp for strict
improvement tests: the exhibited set has this size, each member has a
strictly better partner, and all strict comparisons are covered. A full
term order may additionally require reductions between equal-cost terms.

In contrast, one Chvátal–Gomory cut y ≤ floor(dⱼ/m) from a tightest row
suffices. The theorem gives a closed formula for the solution and an exact
feasibility test for every right-hand side. It needs a minimum scan and a
coordinatewise split. Thus even with m = 1 the explicit basis output is
exponential in n. This compares explicit full-basis preprocessing with
direct optimization, and makes no lower bound claim for truncated bases or
for algorithms accessing the moves implicitly.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_247019

structure Point (n : ℕ) where
  x : Fin n → ℕ
  z : Fin n → ℕ
  u : Fin n → ℕ
  v : Fin n → ℕ
  y : ℕ

variable {n : ℕ}

def Feasible (m : ℕ) (b c d : Fin n → ℕ) (p : Point n) : Prop :=
  ∀ i, p.x i + p.z i = b i ∧ p.u i + p.v i = c i ∧
    p.x i + p.u i + m * p.y = d i

def SameFiber (m : ℕ) (p q : Point n) : Prop :=
  ∀ i, p.x i + p.z i = q.x i + q.z i ∧ p.u i + p.v i = q.u i + q.v i ∧
    p.x i + p.u i + m * p.y = q.x i + q.u i + m * q.y

def Divides (p q : Point n) : Prop :=
  p.y ≤ q.y ∧ ∀ i, p.x i ≤ q.x i ∧ p.z i ≤ q.z i ∧ p.u i ≤ q.u i ∧ p.v i ≤ q.v i

def LeadCover (m : ℕ) (G : Finset (Point n)) : Prop :=
  (∀ g ∈ G, ∃ h, SameFiber m g h ∧ g ≠ h) ∧
  ∀ p q, SameFiber m p q → p.y < q.y → ∃ g ∈ G, Divides g p

def fill (m : ℕ) (b c d : Fin n → ℕ) (k : ℕ) : Point n :=
  let r i := d i - m * k
  let x i := min (b i) (r i)
  let u i := r i - x i
  ⟨x, fun i => b i - x i, u, fun i => c i - u i, k⟩

theorem main :
    ∀ n m : ℕ, 0 < n → 0 < m →
    (∀ G : Finset (Point n), LeadCover m G → (m + 1)^n ≤ G.card) ∧
    (∃ G : Finset (Point n), LeadCover m G ∧ G.card = (m + 1)^n ∧
      ∀ g ∈ G, ∃ h, SameFiber m g h ∧ g.y < h.y) ∧
    (∀ b c d : Fin n → ℕ, ∃ j : Fin n, (∀ i, d j ≤ d i) ∧
      let k := d j / m
      (∀ p, Feasible m b c d p → p.y ≤ k) ∧
      ((∃ p, Feasible m b c d p) ↔ ∀ i, d i ≤ b i + c i + m * k) ∧
      ((∀ i, d i ≤ b i + c i + m * k) →
        Feasible m b c d (fill m b c d k) ∧ (fill m b c d k).y = k)) := by
  sorry

end OMA.S_mo_247019


open OMA.S_mo_247019

lemma mo247019_ext {n : ℕ} {p q : Point n} (hx : p.x = q.x) (hz : p.z = q.z) (hu : p.u = q.u)
    (hv : p.v = q.v) (hy : p.y = q.y) : p = q := by
  cases p
  cases q
  simp only at hx hz hu hv hy
  subst hx hz hu hv hy
  rfl

/-- The (m+1)^n minimal leads: x = s, u = m - s, everything else zero. -/
def mo247019P {n : ℕ} (m : ℕ) (s : Fin n → Fin (m + 1)) : Point n :=
  ⟨fun i => s i, fun _ => 0, fun i => m - s i, fun _ => 0, 0⟩

/-- A strictly better partner of mo247019P m s. -/
def mo247019Q {n : ℕ} (m : ℕ) (s : Fin n → Fin (m + 1)) : Point n :=
  ⟨fun _ => 0, fun i => s i, fun _ => 0, fun i => m - s i, 1⟩

lemma mo247019_PQ {n : ℕ} (m : ℕ) (s : Fin n → Fin (m + 1)) :
    SameFiber m (mo247019P m s) (mo247019Q m s) := by
  intro i
  have := (s i).isLt
  simp only [mo247019P, mo247019Q]
  omega

lemma mo247019_inj {n : ℕ} (m : ℕ) : Function.Injective (mo247019P (n := n) m) := by
  intro s t h
  funext i
  exact Fin.ext (congrFun (congrArg Point.x h) i)

lemma mo247019_mem {n : ℕ} (m : ℕ) (G : Finset (Point n)) (hG : LeadCover m G)
    (s : Fin n → Fin (m + 1)) : mo247019P m s ∈ G := by
  obtain ⟨g, hg, hdiv⟩ := hG.2 (mo247019P m s) (mo247019Q m s) (mo247019_PQ m s)
    (by simp [mo247019P, mo247019Q])
  obtain ⟨h, hgh, hne⟩ := hG.1 g hg
  obtain ⟨hy, hdi⟩ := hdiv
  simp only [mo247019P] at hy hdi
  have hy0 : g.y = 0 := by omega
  simp only [SameFiber, hy0, mul_zero, add_zero] at hgh
  rcases Nat.eq_zero_or_pos h.y with hh | hh
  · exfalso
    simp only [hh, mul_zero, add_zero] at hgh
    apply hne
    apply mo247019_ext
    · funext i
      have := hgh i
      have := hdi i
      omega
    · funext i
      have := hgh i
      have := hdi i
      omega
    · funext i
      have := hgh i
      have := hdi i
      omega
    · funext i
      have := hgh i
      have := hdi i
      omega
    · omega
  · have hm : m ≤ m * h.y := Nat.le_mul_of_pos_right m hh
    have key : g = mo247019P m s := by
      apply mo247019_ext
      · funext i
        have := hgh i
        have := hdi i
        have := (s i).isLt
        simp only [mo247019P]
        omega
      · funext i
        have := hdi i
        simp only [mo247019P]
        omega
      · funext i
        have := hgh i
        have := hdi i
        have := (s i).isLt
        simp only [mo247019P]
        omega
      · funext i
        have := hdi i
        simp only [mo247019P]
        omega
      · simp only [mo247019P]
        omega
    rw [← key]
    exact hg

theorem OMA.solution : type_of% @OMA.S_mo_247019.main := by
  classical
  intro n m hn hm
  refine ⟨?_, ?_, ?_⟩
  · intro G hG
    calc (m + 1) ^ n = (Finset.univ : Finset (Fin n → Fin (m + 1))).card := by simp
      _ = (Finset.univ.image (mo247019P m)).card :=
          (Finset.card_image_of_injective _ (mo247019_inj m)).symm
      _ ≤ G.card := Finset.card_le_card (by
          intro g hg
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hg
          exact mo247019_mem m G hG s)
  · refine ⟨Finset.univ.image (mo247019P m), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro g hg
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hg
      refine ⟨mo247019Q m s, mo247019_PQ m s, ?_⟩
      intro h
      have := congrArg Point.y h
      simp [mo247019P, mo247019Q] at this
    · intro p q hpq hlt
      let s : Fin n → Fin (m + 1) := fun i => ⟨min (p.x i) m, by omega⟩
      refine ⟨mo247019P m s, Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
      · simp [mo247019P]
      · intro i
        have h1 := (hpq i).2.2
        have h2 : m * (p.y + 1) ≤ m * q.y := Nat.mul_le_mul_left m hlt
        rw [mul_add, mul_one] at h2
        simp only [mo247019P, s]
        omega
    · rw [Finset.card_image_of_injective _ (mo247019_inj m)]
      simp
    · intro g hg
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hg
      exact ⟨mo247019Q m s, mo247019_PQ m s, by simp [mo247019P, mo247019Q]⟩
  · intro b c d
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image d ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine ⟨j, fun i => hj i (Finset.mem_univ i), ?_⟩
    intro k
    have hk : k = d j / m := rfl
    have hmk : m * k ≤ d j := by
      rw [hk]
      first
        | exact Nat.mul_div_le (d j) m
        | exact Nat.mul_div_le m (d j)
        | (rw [mul_comm]; exact Nat.div_mul_le_self (d j) m)
    have hmk' : ∀ i, m * k ≤ d i := fun i => hmk.trans (hj i (Finset.mem_univ i))
    have hyk : ∀ p, Feasible m b c d p → p.y ≤ k := by
      intro p hp
      have h1 := (hp j).2.2
      have h2 : p.y * m ≤ d j := by rw [mul_comm]; omega
      rw [hk]
      exact (Nat.le_div_iff_mul_le hm).2 h2
    have hfill : (∀ i, d i ≤ b i + c i + m * k) →
        Feasible m b c d (fill m b c d k) ∧ (fill m b c d k).y = k := by
      intro hd
      refine ⟨fun i => ?_, rfl⟩
      have := hmk' i
      have := hd i
      dsimp only [fill]
      omega
    refine ⟨hyk, ⟨?_, fun hd => ⟨_, (hfill hd).1⟩⟩, hfill⟩
    rintro ⟨p, hp⟩ i
    have h1 := hp i
    have h2 : m * p.y ≤ m * k := Nat.mul_le_mul_left m (hyk p hp)
    omega

#print axioms OMA.solution
