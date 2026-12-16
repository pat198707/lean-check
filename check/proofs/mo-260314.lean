import OMAStatements.S_mo_260314
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Module.Cardinality

-- Problem: mo-260314: An affine quotient involving a tensor-square representation of GL.
-- Upstream: formal-conjectures statements/mo-260314.lean:0 (declaration OMA.S_mo_260314.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: F(B) = f(1,B). For invertible A, acting by A^-1 sends (A,S) to (1, gram). For singular A,
-- t -> f(A + t, S) - f(1, gram(A + t, S)) is continuous and vanishes off the finitely many roots of
-- charpoly(-A), whose complement is dense in C. Pullback polynomials are built with bind1.
open OMA.S_mo_260314 Matrix MvPolynomial

lemma mo260314_cancel {n : ℕ} {A S T : Mat n} (hA : IsUnit A)
    (h : Aᵀ * S * A = Aᵀ * T * A) : S = T := by
  have hAt : IsUnit Aᵀ := (Matrix.isUnit_transpose A).2 hA
  exact hAt.mul_left_cancel (hA.mul_right_cancel h)

lemma mo260314_gram_act {n : ℕ} (g : (Mat n)ˣ) (x : Mat n × Mat n) :
    gram (act g x) = gram x := by
  have h1 : (↑g : Mat n)ᵀ * (↑g⁻¹ : Mat n)ᵀ = 1 := by
    rw [← transpose_mul, Units.inv_mul, transpose_one]
  have h2 : (↑g⁻¹ : Mat n) * ↑g = 1 := Units.inv_mul g
  calc gram (act g x)
      = x.1ᵀ * ((↑g : Mat n)ᵀ * (↑g⁻¹ : Mat n)ᵀ) * x.2 * ((↑g⁻¹ : Mat n) * ↑g) * x.1 := by
        simp only [gram, act, transpose_mul, Matrix.mul_assoc]
    _ = gram x := by rw [h1, h2, Matrix.mul_one, Matrix.mul_one]; rfl

lemma mo260314_unit_form {n : ℕ} (g : (Mat n)ˣ) (x : Mat n × Mat n) (h : (act g x).1 = 1) :
    act g x = (1, gram x) := by
  rw [← mo260314_gram_act g x]
  ext1
  · exact h
  · simp only [gram, h, transpose_one, Matrix.one_mul, Matrix.mul_one]

lemma mo260314_aeval_cont {σ : Type*} (p : MvPolynomial σ ℂ) :
    Continuous fun y : σ → ℂ => aeval y p :=
  MvPolynomial.continuous_eval p

lemma mo260314_pairEntry_cont {n : ℕ} : Continuous fun x : Mat n × Mat n => pairEntry x := by
  refine continuous_pi fun i => ?_
  cases i with
  | inl i => exact (continuous_fst.matrix_elem i.1 i.2)
  | inr i => exact (continuous_snd.matrix_elem i.1 i.2)

lemma mo260314_gram_cont {n : ℕ} : Continuous fun x : Mat n × Mat n => gram x :=
  (continuous_fst.matrix_transpose.matrix_mul continuous_snd).matrix_mul continuous_fst

lemma mo260314_key {n : ℕ} (f : Mat n × Mat n → ℂ) (hreg : RegularPair f)
    (hinv : ∀ (g : (Mat n)ˣ) x, f (act g x) = f x) (x : Mat n × Mat n) :
    f x = f (1, gram x) := by
  have hunit : ∀ y : Mat n × Mat n, IsUnit y.1 → f y = f (1, gram y) := by
    intro y hy
    have h1 : (act hy.unit⁻¹ y).1 = 1 := by
      show (↑hy.unit⁻¹ : Mat n) * y.1 = 1
      have h := hy.unit.inv_mul
      rwa [hy.unit_spec] at h
    rw [← hinv hy.unit⁻¹ y, mo260314_unit_form _ _ h1]
  obtain ⟨p, hp⟩ := hreg
  have hfc : Continuous f := by
    have : f = (fun y => aeval y p) ∘ (fun x : Mat n × Mat n => pairEntry x) := funext hp
    rw [this]
    exact (mo260314_aeval_cont p).comp mo260314_pairEntry_cont
  let φ : ℂ → ℂ := fun t => f (x.1 + t • (1 : Mat n), x.2) - f (1, gram (x.1 + t • (1 : Mat n), x.2))
  have hpath : Continuous fun t : ℂ => ((x.1 + t • (1 : Mat n), x.2) : Mat n × Mat n) := by
    fun_prop
  have hφ : Continuous φ :=
    (hfc.comp hpath).sub (hfc.comp (continuous_const.prodMk (mo260314_gram_cont.comp hpath)))
  have hroots : {t : ℂ | (charpoly (-x.1)).IsRoot t}.Finite :=
    Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero
  have hdense : Dense {t : ℂ | (charpoly (-x.1)).IsRoot t}ᶜ :=
    Set.Countable.dense_compl ℂ hroots.countable
  have hzero : Set.EqOn φ (fun _ => 0) {t : ℂ | (charpoly (-x.1)).IsRoot t}ᶜ := by
    intro t ht
    have hdet : (x.1 + t • (1 : Mat n)).det ≠ 0 := by
      intro h0
      apply ht
      show (charpoly (-x.1)).eval t = 0
      rw [eval_charpoly]
      convert h0 using 2
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, add_comm]
    have hu : IsUnit (x.1 + t • (1 : Mat n)) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    have := hunit (x.1 + t • (1 : Mat n), x.2) hu
    simp only [φ, this, sub_self]
  have h0 := congrFun (hφ.ext_on hdense continuous_const hzero) 0
  simp only [φ, zero_smul, add_zero] at h0
  exact sub_eq_zero.1 h0

theorem OMA.solution : type_of% @OMA.S_mo_260314.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_, mo260314_gram_act, ?_, ?_, ?_⟩
  · intro x
    simp [act]
  · intro g h x
    simp [act, _root_.mul_inv_rev, Units.val_mul, transpose_mul, Matrix.mul_assoc]
  · intro g x y
    simp [act, Matrix.mul_add, Matrix.add_mul]
  · intro g z x
    simp [act]
  · intro B
    simp [gram]
  · intro f
    constructor
    · rintro ⟨hreg, hinv⟩
      refine ⟨fun B => f (1, B), ⟨?_, fun x => mo260314_key f hreg hinv x⟩, ?_⟩
      · obtain ⟨p, hp⟩ := hreg
        refine ⟨bind₁ (Sum.elim (fun i => C (entry (1 : Mat n) i)) X) p, fun B => ?_⟩
        show f (1, B) = _
        rw [hp, aeval_bind₁]
        refine congrArg (fun v => aeval v p) (funext fun i => ?_)
        cases i <;> simp [pairEntry]
      · rintro F' ⟨-, hF'⟩
        funext B
        simp only [hF' (1, B), gram, transpose_one, Matrix.one_mul, Matrix.mul_one]
    · rintro ⟨F, ⟨⟨q, hq⟩, hF⟩, -⟩
      refine ⟨⟨bind₁ (fun ij : Fin n × Fin n => ∑ l : Fin n, ∑ k : Fin n,
          X (Sum.inl (k, ij.1)) * X (Sum.inr (k, l)) * X (Sum.inl (l, ij.2))) q, fun x => ?_⟩, ?_⟩
      · rw [hF, hq, aeval_bind₁]
        refine congrArg (fun v => aeval v q) (funext fun ij => ?_)
        simp [gram, entry, pairEntry, Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply]
      · intro g x
        rw [hF, hF, mo260314_gram_act]
  · intro x y hx hy
    constructor
    · intro hg
      let g : (Mat n)ˣ := hy.unit * hx.unit⁻¹
      have h1 : (act g x).1 = y.1 := by
        show (↑(hy.unit * hx.unit⁻¹) : Mat n) * x.1 = y.1
        rw [Units.val_mul, Matrix.mul_assoc]
        have : (↑hx.unit⁻¹ : Mat n) * x.1 = 1 := by
          have h := hx.unit.inv_mul
          rwa [hx.unit_spec] at h
        rw [this, Matrix.mul_one, hy.unit_spec]
      have h2 : (act g x).2 = y.2 := by
        have hgr : gram (act g x) = gram y := by rw [mo260314_gram_act, hg]
        simp only [gram, h1] at hgr
        exact mo260314_cancel hy hgr
      refine ⟨g, Prod.ext h1 h2, fun g' hg' => ?_⟩
      apply Units.ext
      have e1 : (↑g' : Mat n) * x.1 = y.1 := congrArg Prod.fst hg'
      exact hx.mul_right_cancel (e1.trans h1.symm)
    · rintro ⟨g, hg, -⟩
      rw [← hg, mo260314_gram_act]

