import Mathlib
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots

/-!
# An affine quotient involving a tensor-square representation of GL

Source: Andres Collinucci, MathOverflow 260314,
"Generalizations of toric varieties".
https://mathoverflow.net/questions/260314/generalizations-of-toric-varieties

For V = ℂⁿ take n vectors (the columns of A) and a bilinear form S on V.
The second summand is V* ⊗ V*, with central weight -2, outside the
trivial, defining and dual defining representations. Its symmetric and
alternating parts are both allowed. The action uses ordinary transpose.
It is algebraic since inverse entries are regular on GL.

The affine quotient is the whole matrix space with quotient map
q(A,S) = Aᵀ S A. We prove the linear action laws, invariance, the section
B ↦ (1,B), and the full polynomial invariant-ring assertion: pullback
identifies polynomial functions on the matrix space bijectively with
invariant polynomial functions on the pair space. Over ℂ these functions
are the coordinate rings. Pullback respects ring operations pointwise.

On the principal open set where the columns form a basis, fibers are free
orbits, so one can also take the geometric quotient there. The invariant
ring computation includes singular A and does not assert orbit separation
at those points.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_260314

open Matrix MvPolynomial

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

noncomputable def act (g : (Mat n)ˣ) (x : Mat n × Mat n) : Mat n × Mat n :=
  ((g : Mat n) * x.1, (↑(g⁻¹) : Mat n)ᵀ * x.2 * (↑(g⁻¹) : Mat n))

noncomputable def gram (x : Mat n × Mat n) : Mat n :=
  x.1ᵀ * x.2 * x.1

def entry (B : Mat n) (i : Fin n × Fin n) := B i.1 i.2

def pairEntry (x : Mat n × Mat n) := Sum.elim (entry x.1) (entry x.2)

def Regular (F : Mat n → ℂ) : Prop :=
  ∃ p : MvPolynomial (Fin n × Fin n) ℂ, ∀ B, F B = aeval (entry B) p

def RegularPair (f : Mat n × Mat n → ℂ) : Prop :=
  ∃ p : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ,
    ∀ x, f x = aeval (pairEntry x) p

theorem main :
    ∀ n : ℕ,
    (∀ x : Mat n × Mat n, act 1 x = x) ∧
    (∀ (g h : (Mat n)ˣ) x, act (g * h) x = act g (act h x)) ∧
    (∀ (g : (Mat n)ˣ) x y, act g (x + y) = act g x + act g y) ∧
    (∀ (g : (Mat n)ˣ) (z : ℂ) x, act g (z • x) = z • act g x) ∧
    (∀ (g : (Mat n)ˣ) x, gram (act g x) = gram x) ∧
    (∀ B : Mat n, gram (1, B) = B) ∧
    (∀ f : Mat n × Mat n → ℂ,
      (RegularPair f ∧ ∀ (g : (Mat n)ˣ) x, f (act g x) = f x) ↔
      ∃! F : Mat n → ℂ, Regular F ∧ ∀ x, f x = F (gram x)) ∧
    (∀ x y : Mat n × Mat n, IsUnit x.1 → IsUnit y.1 →
      (gram x = gram y ↔ ∃! g : (Mat n)ˣ, act g x = y)) := by
  sorry

end OMA.S_mo_260314
open OMA.S_mo_260314
open Matrix

lemma l260314_gram_act {n : ℕ} (g : (Mat n)ˣ) (x : Mat n × Mat n) :
    gram (act g x) = gram x := by
  have h1 : (g : Mat n)ᵀ * (↑g⁻¹ : Mat n)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have h2 : (↑g⁻¹ : Mat n) * g = 1 := Units.inv_mul g
  calc gram (act g x)
      = x.1ᵀ * ((g : Mat n)ᵀ * (↑g⁻¹ : Mat n)ᵀ) * x.2 * ((↑g⁻¹ : Mat n) * g) * x.1 := by
        simp only [gram, act, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = gram x := by rw [h1, h2, Matrix.mul_one, Matrix.mul_one]; rfl

lemma l260314_gram_one {n : ℕ} (B : Mat n) : gram ((1 : Mat n), B) = B := by
  simp [gram]

lemma l260314_sub {n : ℕ} {f g : Mat n × Mat n → ℂ} (hf : RegularPair f) (hg : RegularPair g) :
    RegularPair (fun x => f x - g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun x => by rw [map_sub, hp x, hq x]⟩

lemma l260314_C {n : ℕ} (F : Mat n → ℂ) (hF : Regular F) :
    RegularPair (fun x => F (gram x)) := by
  obtain ⟨q, hq⟩ := hF
  let G : Fin n × Fin n → MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ := fun ij =>
    ∑ l, ∑ k, MvPolynomial.X (Sum.inl (k, ij.1)) * MvPolynomial.X (Sum.inr (k, l)) *
      MvPolynomial.X (Sum.inl (l, ij.2))
  refine ⟨MvPolynomial.bind₁ G q, fun x => ?_⟩
  rw [hq, MvPolynomial.aeval_bind₁]
  have : entry (gram x) = fun ij => MvPolynomial.aeval (pairEntry x) (G ij) := by
    funext ij
    obtain ⟨i, j⟩ := ij
    simp [G, gram, entry, pairEntry, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, map_sum, map_mul, MvPolynomial.aeval_X]
  rw [this]

lemma l260314_D {n : ℕ} (f : Mat n × Mat n → ℂ) (hf : RegularPair f) :
    Regular (fun B => f (1, B)) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨MvPolynomial.bind₁
    (Sum.elim (fun ij => MvPolynomial.C (entry (1 : Mat n) ij)) MvPolynomial.X) p, fun B => ?_⟩
  rw [hp, MvPolynomial.aeval_bind₁]
  have : pairEntry ((1 : Mat n), B) = fun v => MvPolynomial.aeval (entry B)
      (Sum.elim (fun ij => MvPolynomial.C (entry (1 : Mat n) ij)) MvPolynomial.X v) := by
    funext v
    rcases v with ij | ij <;> simp [pairEntry]
  rw [this]

lemma l260314_zero {n : ℕ} (h : Mat n × Mat n → ℂ) (hr : RegularPair h)
    (hu : ∀ x : Mat n × Mat n, IsUnit x.1 → h x = 0) (x : Mat n × Mat n) : h x = 0 := by
  obtain ⟨p, hp⟩ := hr
  let φ : ℂ → ℂ := fun t => h (x.1 + t • (1 : Mat n), x.2)
  have hφ : Continuous φ := by
    have e : φ = fun t => MvPolynomial.eval (pairEntry (x.1 + t • (1 : Mat n), x.2)) p := by
      funext t
      exact hp _
    rw [e]
    refine (MvPolynomial.continuous_eval p).comp (continuous_pi fun v => ?_)
    rcases v with ⟨i, j⟩ | ⟨i, j⟩
    · simp only [pairEntry, entry, Sum.elim_inl, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)
    · simp only [pairEntry, entry, Sum.elim_inr]
      exact continuous_const
  let S : Set ℂ := {t | (Matrix.charpoly (-x.1)).IsRoot t}
  have hS : S.Finite := Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero
  have hd : Dense Sᶜ := hS.countable.dense_compl ℂ
  have heq : φ = fun _ => 0 := by
    refine hφ.ext_on hd continuous_const fun t ht => ?_
    apply hu
    show IsUnit (x.1 + t • (1 : Mat n))
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    apply ht
    show Polynomial.IsRoot _ t
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    convert hdet using 2
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply, Matrix.diagonal_apply, add_comm]
  have := congrFun heq 0
  simpa [φ] using this

theorem OMA.solution : type_of% @OMA.S_mo_260314.main := by
  intro n
  refine ⟨fun x => ?_, fun g h x => ?_, fun g x y => ?_, fun g z x => ?_,
    l260314_gram_act, l260314_gram_one, fun f => ?_, fun x y hx hy => ?_⟩
  · simp [act]
  · simp only [act, mul_inv_rev, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  · refine Prod.ext ?_ ?_ <;> simp [act, Matrix.mul_add, Matrix.add_mul]
  · refine Prod.ext ?_ ?_ <;> simp [act, Matrix.mul_smul, Matrix.smul_mul]
  · constructor
    · rintro ⟨hr, hinvar⟩
      have hinv : ∀ x : Mat n × Mat n, IsUnit x.1 → f x = f (1, gram x) := by
        rintro x ⟨u, hu⟩
        have e : act u⁻¹ x = (1, gram x) := by
          refine Prod.ext ?_ ?_
          · show (↑u⁻¹ : Mat n) * x.1 = 1
            rw [← hu, Units.inv_mul]
          · show (↑(u⁻¹)⁻¹ : Mat n)ᵀ * x.2 * ↑(u⁻¹)⁻¹ = x.1ᵀ * x.2 * x.1
            rw [inv_inv, hu]
        rw [← e, hinvar]
      refine ⟨fun B => f (1, B), ⟨l260314_D f hr, fun x => ?_⟩, fun F' hF' => ?_⟩
      · have hdiff : RegularPair (fun x => f x - f (1, gram x)) :=
          l260314_sub hr (l260314_C (fun B => f (1, B)) (l260314_D f hr))
        have := l260314_zero _ hdiff (fun x hx => by show f x - f (1, gram x) = 0; rw [hinv x hx, sub_self]) x
        exact sub_eq_zero.1 this
      · funext B
        rw [hF'.2 (1, B), l260314_gram_one]
    · rintro ⟨F, ⟨hF, hfF⟩, -⟩
      have e : f = fun x => F (gram x) := funext hfF
      subst e
      exact ⟨l260314_C F hF, fun g x => by rw [l260314_gram_act]⟩
  · obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    constructor
    · intro hg
      refine ⟨v * u⁻¹, ?_, ?_⟩
      · refine Prod.ext ?_ ?_
        · show (↑(v * u⁻¹) : Mat n) * x.1 = y.1
          rw [Units.val_mul, ← hu, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, hv]
        · show (↑(v * u⁻¹)⁻¹ : Mat n)ᵀ * x.2 * ↑(v * u⁻¹)⁻¹ = y.2
          have hgx : (u : Mat n)ᵀ * x.2 * u = gram x := by rw [gram, hu]
          have hgy : (v : Mat n)ᵀ * y.2 * v = gram y := by rw [gram, hv]
          have h1 : (↑v⁻¹ : Mat n)ᵀ * (v : Mat n)ᵀ = 1 := by
            rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
          have h2 : (v : Mat n) * ↑v⁻¹ = 1 := Units.mul_inv v
          calc (↑(v * u⁻¹)⁻¹ : Mat n)ᵀ * x.2 * ↑(v * u⁻¹)⁻¹
              = (↑v⁻¹ : Mat n)ᵀ * ((u : Mat n)ᵀ * x.2 * u) * ↑v⁻¹ := by
                simp only [mul_inv_rev, inv_inv, Units.val_mul, Matrix.transpose_mul,
                  Matrix.mul_assoc]
            _ = (↑v⁻¹ : Mat n)ᵀ * ((v : Mat n)ᵀ * y.2 * v) * ↑v⁻¹ := by
                rw [hgx, hg, hgy]
            _ = ((↑v⁻¹ : Mat n)ᵀ * (v : Mat n)ᵀ) * y.2 * ((v : Mat n) * ↑v⁻¹) := by
                simp only [Matrix.mul_assoc]
            _ = y.2 := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      · intro g' hg'
        have h1 : (g' : Mat n) * x.1 = y.1 := congrArg Prod.fst hg'
        apply Units.ext
        rw [Units.val_mul, hv.trans h1.symm, ← hu, Matrix.mul_assoc, Units.mul_inv,
          Matrix.mul_one]
    · rintro ⟨g, hg, -⟩
      rw [← hg, l260314_gram_act]

#print axioms OMA.solution
