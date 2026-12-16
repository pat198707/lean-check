import OMAStatements.S_mo_499544
import Mathlib.Tactic

-- Problem: mo-499544: Fontaine-Laffaille realization commutes with reduction modulo p
-- Upstream: formal-conjectures statements/mo-499544.lean:0 (declaration OMA.S_mo_499544.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: a compatible system s_n in Hom(F,D) (p^(n+1) s_n = 0, p s_(n+1) = s_n) lifts to Hom(F,A)
-- pointwise by P.complete; linearity, filtration and Frobenius follow from P.separated and
-- P.fil_reflect. hExact builds such a system above every torsion element (surjectivity), and
-- j_(n+1) o f is one when j_0 o f = 0, giving f = p f' (kernel = p Hom(F,A)). Equivariance is hG 0.
open OMA.S_mo_499544

section aux
variable {R : Type} [CommRing R] {σ : R →+* R} {r : ℕ}
variable {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

theorem val_nsmul_apply_aux {F : FilteredFrobenius σ r X} {E : FilteredFrobenius σ r Y}
    (m : ℕ) (f : Hom F E) (x : X) : (m • f).val x = m • f.val x :=
  map_nsmul (homEval (F := F) (E := E) x) m f

theorem lift_system_aux {p : ℕ} {F : FilteredFrobenius σ r X} {A : FilteredFrobenius σ r Y}
    {D : FilteredFrobenius σ r Z} (P : PeriodMaps p A D) (s : ℕ → Hom F D)
    (hk : ∀ n, p ^ (n + 1) • s n = 0) (ht : ∀ n, p • s (n + 1) = s n) :
    ∃ f : Hom F A, ∀ n x, (P.j n).val (f.val x) = (s n).val x := by
  have hex : ∀ x : X, ∃ a, ∀ n, (P.j n).val a = (s n).val x := by
    intro x
    apply P.complete (fun n => (s n).val x)
    · intro n
      show p ^ (n + 1) • (s n).val x = 0
      rw [← val_nsmul_apply_aux, hk n]
      rfl
    · intro n
      show p • (s (n + 1)).val x = (s n).val x
      rw [← val_nsmul_apply_aux, ht n]
  choose g hg using hex
  have key : ∀ a b : Y, (∀ n, (P.j n).val a = (P.j n).val b) → a = b :=
    fun a b h => P.separated (funext h)
  let gl : X →ₗ[R] Y :=
    { toFun := g
      map_add' := fun x y => key _ _ fun n => by
        simp only [map_add, hg]
      map_smul' := fun c x => key _ _ fun n => by
        simp only [map_smul, hg, RingHom.id_apply] }
  refine ⟨⟨gl, ?_⟩, fun n x => hg x n⟩
  intro i x
  have hmem : gl x ∈ A.fil i := P.fil_reflect i (gl x) fun n => by
    show (P.j n).val (g x) ∈ D.fil i
    rw [hg]
    obtain ⟨h3, _⟩ := (s n).property i x
    exact h3
  refine ⟨hmem, key _ _ fun n => ?_⟩
  obtain ⟨h1, h2⟩ := (P.j n).property i ⟨gl x, hmem⟩
  obtain ⟨h3, h4⟩ := (s n).property i x
  calc (P.j n).val (A.phi i ⟨gl x, hmem⟩) = D.phi i ⟨(P.j n).val (gl x), h1⟩ := h2.symm
    _ = D.phi i ⟨(s n).val x, h3⟩ := congrArg (D.phi i) (Subtype.ext (hg x n))
    _ = (s n).val (F.phi i x) := h4
    _ = (P.j n).val (gl (F.phi i x)) := (hg _ n).symm

end aux

theorem OMA.solution : type_of% @OMA.S_mo_499544.main := by
  intro p _ k _ _ _ r _ M L V G _ _ _ _ _ _ _ _ _ F _ A D P gA gD hA hD hG hExact
  have hpow : ∀ n a, p ^ n • (P.j n).val a = (P.j 0).val a := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      rw [pow_succ, mul_smul, P.transition n a, ih]
  have step : ∀ n (f : Hom F D), p ^ (n + 1) • f = 0 →
      ∃ f' : Hom F D, p • f' = f ∧ p ^ (n + 1 + 1) • f' = 0 := by
    intro n f hf
    obtain ⟨f', hf'⟩ := hExact n f hf
    refine ⟨f', hf', ?_⟩
    rw [pow_succ, mul_smul, hf', hf]
  have hsurj : Function.Surjective (compare (F := F) P) := by
    intro t
    have ht0 : p ^ (0 + 1) • t.val = 0 := by
      rw [zero_add, pow_one]
      exact t.property
    let T : (n : ℕ) → {f : Hom F D // p ^ (n + 1) • f = 0} := fun n =>
      Nat.rec (motive := fun n => {f : Hom F D // p ^ (n + 1) • f = 0}) ⟨t.val, ht0⟩
        (fun n fn => ⟨(step n fn.1 fn.2).choose, (step n fn.1 fn.2).choose_spec.2⟩) n
    obtain ⟨f, hf⟩ := lift_system_aux P (fun n => (T n).1) (fun n => (T n).2)
      (fun n => (step n (T n).1 (T n).2).choose_spec.1)
    refine ⟨f, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact hf 0 x
  have hker : (timesNat p (Hom F A)).range = (compare (F := F) P).ker := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      show compare P (p • g) = 0
      apply Subtype.ext
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      show (P.j 0).val ((p • g).val x) = 0
      rw [val_nsmul_apply_aux, map_nsmul]
      simpa using P.killed 0 (g.val x)
    · intro hf
      have hf0 : compare P f = 0 := hf
      have h0 : ∀ x, (P.j 0).val (f.val x) = 0 := fun x =>
        congrArg (fun t : Torsion p F D => t.val.val x) hf0
      let s : ℕ → Hom F D := fun n => postcompose (P.j (n + 1)) f
      have hk : ∀ n, p ^ (n + 1) • s n = 0 := by
        intro n
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        show (p ^ (n + 1) • s n).val x = 0
        rw [val_nsmul_apply_aux]
        show p ^ (n + 1) • (P.j (n + 1)).val (f.val x) = 0
        rw [hpow, h0]
      have ht : ∀ n, p • s (n + 1) = s n := by
        intro n
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        show (p • s (n + 1)).val x = (s n).val x
        rw [val_nsmul_apply_aux]
        exact P.transition (n + 1) (f.val x)
      obtain ⟨f', hf'⟩ := lift_system_aux P s hk ht
      refine ⟨f', ?_⟩
      show p • f' = f
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      show (p • f').val x = f.val x
      rw [val_nsmul_apply_aux]
      refine P.separated (funext fun n => ?_)
      show (P.j n).val (p • f'.val x) = (P.j n).val (f.val x)
      rw [map_nsmul, hf' n x]
      exact P.transition n (f.val x)
  let e := (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj)
  have he : ∀ f, e (QuotientAddGroup.mk f) = compare P f := fun f => by
    first | rfl | simp [e]
  refine ⟨e, he, fun g f => ?_⟩
  rw [he, he]
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact hG 0 g (f.val x)
