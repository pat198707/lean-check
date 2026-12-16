import Mathlib

/-!
# Fontaine–Laffaille realization commutes with reduction modulo p

Source: https://mathoverflow.net/questions/499544

Let K be a finite unramified extension of ℚ_p with residue field k and let
0 ≤ r ≤ p − 2. For a finite free Fontaine–Laffaille module M of weights
in [0,r], the canonical comparison identifies T^{*,free}(M)/p with
T^{*,tors}(M/pM) as a G_K-representation over 𝔽_p.

We use W(k)-linear maps preserving the filtration and divided Frobenius for
both realizations. As period inputs we take the filtered modules
A = A_cris and D = A_cris ⊗ (ℚ_p/ℤ_p), with maps j_n(a) = a/p^{n+1} mod A.
The period assumptions express the filtered inverse-limit description of
A by D[p^{n+1}] (Wach, *Représentations cristallines de torsion*, §§2.1, 2.3).
They are conditions on the period modules, independent of M. The action
parameter takes G_K acting on those modules.

Maps from M/p^{n+1}M to D are written as maps from M killed by p^{n+1}.
The induced quotient filtration and Frobenius give the same preservation
conditions under this identification. The torsion exactness input is the
surjectivity obtained by applying the torsion realization to
0 → M/p^{n+1}M → M/p^{n+2}M → M/pM → 0, with first map multiplication by p
(Gao, https://arxiv.org/abs/1905.08018, Theorem 2.8(1)(a)).
It is a lifting hypothesis between finite torsion levels.

The conclusion specifies the comparison on every representative, as well as
its equivariance. The two groups are killed by p, so an additive equivalence
is also linear for their canonical 𝔽_p-actions.
-/

namespace OMA.S_mo_499544

structure FilteredFrobenius {R : Type} [CommRing R] (σ : R →+* R) (r : ℕ)
    (X : Type) [AddCommGroup X] [Module R X] where
  fil : Fin (r + 1) → Submodule R X
  phi : ∀ i, fil i →ₛₗ[σ] X

variable {R : Type} [CommRing R] {σ : R →+* R} {r : ℕ}
variable {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

def Preserves (F : FilteredFrobenius σ r X) (E : FilteredFrobenius σ r Y)
    (f : X →ₗ[R] Y) : Prop :=
  ∀ (i : Fin (r + 1)) (x : F.fil i), ∃ h : f x ∈ E.fil i,
    E.phi i ⟨f x, h⟩ = f (F.phi i x)

def homGroup (F : FilteredFrobenius σ r X) (E : FilteredFrobenius σ r Y) :
    AddSubgroup (X →ₗ[R] Y) where
  carrier := {f | Preserves F E f}
  zero_mem' := by
    intro i x
    exact ⟨(E.fil i).zero_mem, map_zero _⟩
  add_mem' := by
    intro f g hf hg i x
    obtain ⟨hfmem, hfphi⟩ := hf i x
    obtain ⟨hgmem, hgphi⟩ := hg i x
    refine ⟨(E.fil i).add_mem hfmem hgmem, ?_⟩
    change E.phi i (⟨f x, hfmem⟩ + ⟨g x, hgmem⟩) = f (F.phi i x) + g (F.phi i x)
    rw [map_add, hfphi, hgphi]
  neg_mem' := by
    intro f hf i x
    obtain ⟨hfmem, hfphi⟩ := hf i x
    refine ⟨(E.fil i).neg_mem hfmem, ?_⟩
    change E.phi i (-⟨f x, hfmem⟩) = -f (F.phi i x)
    rw [map_neg, hfphi]

abbrev Hom (F : FilteredFrobenius σ r X) (E : FilteredFrobenius σ r Y) :=
  ↥(homGroup F E)

def homEval {F : FilteredFrobenius σ r X} {E : FilteredFrobenius σ r Y}
    (x : X) : Hom F E →+ Y where
  toFun f := f.val x
  map_zero' := rfl
  map_add' _ _ := rfl

def postcompose {F : FilteredFrobenius σ r X} {E : FilteredFrobenius σ r Y}
    {B : FilteredFrobenius σ r Z} (g : Hom E B) : Hom F E →+ Hom F B where
  toFun f := ⟨g.val.comp f.val, by
    intro i x
    obtain ⟨hx, hφx⟩ := f.property i x
    obtain ⟨hy, hφy⟩ := g.property i ⟨f.val x, hx⟩
    exact ⟨hy, hφy.trans (congrArg g.val hφx)⟩⟩
  map_zero' := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change g.val 0 = 0
    exact map_zero g.val
  map_add' f h := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change g.val (f.val x + h.val x) = g.val (f.val x) + g.val (h.val x)
    exact map_add g.val _ _

def timesNat (m : ℕ) (H : Type) [AddCommGroup H] : H →+ H :=
  m • AddMonoidHom.id H

structure IsFontaineLaffaille (p : ℕ) (F : FilteredFrobenius σ r X) : Prop where
  fil_zero : F.fil 0 = ⊤
  decreasing : Antitone F.fil
  split : ∀ i, ∃ C : Submodule R X, IsCompl (F.fil i) C
  phi_step : ∀ i j (h : i.val + 1 = j.val) (x : F.fil j),
    F.phi i ⟨x, decreasing (show i ≤ j by change i.val ≤ j.val; omega) x.property⟩ =
      p • F.phi j x
  generates : (⨆ i, Submodule.span R (Set.range (F.phi i))) = ⊤

structure PeriodMaps (p : ℕ) (A : FilteredFrobenius σ r Y)
    (D : FilteredFrobenius σ r Z) where
  j : ℕ → Hom A D
  killed : ∀ n a, p ^ (n + 1) • (j n).val a = 0
  transition : ∀ n a, p • (j (n + 1)).val a = (j n).val a
  separated : Function.Injective (fun a n => (j n).val a)
  complete : ∀ z : ℕ → Z, (∀ n, p ^ (n + 1) • z n = 0) →
    (∀ n, p • z (n + 1) = z n) → ∃ a, ∀ n, (j n).val a = z n
  fil_reflect : ∀ i a, (∀ n, (j n).val a ∈ D.fil i) → a ∈ A.fil i

def Torsion (p : ℕ) (F : FilteredFrobenius σ r X) (D : FilteredFrobenius σ r Z) :=
  (timesNat p (Hom F D)).ker

def compare {p : ℕ} {F : FilteredFrobenius σ r X} {A : FilteredFrobenius σ r Y}
    {D : FilteredFrobenius σ r Z} (P : PeriodMaps p A D) : Hom F A →+ Torsion p F D :=
  (postcompose (F := F) (P.j 0)).codRestrict _ (fun f => by
    change p • postcompose (P.j 0) f = 0
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change homEval x (p • postcompose (P.j 0) f)  = homEval (F := F) (E := D) x 0
    rw [map_nsmul, map_zero]
    change p • (P.j 0).val (f.val x) = 0
    simpa using P.killed 0 (f.val x))

def torsionPostcompose {p : ℕ} {F : FilteredFrobenius σ r X}
    {D : FilteredFrobenius σ r Z} (g : Hom D D) :
    Torsion p F D →+ Torsion p F D where
  toFun f := ⟨postcompose g f.val, by
    change p • postcompose g f.val = 0
    have h : p • f.val = 0 := f.property
    rw [← map_nsmul, h, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (postcompose g))
  map_add' f h := Subtype.ext (map_add (postcompose g) f.val h.val)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p]
    (r : ℕ) (_weightBound : r ≤ p - 2)
    (M L V G : Type) [AddCommGroup M] [AddCommGroup L] [AddCommGroup V]
    [Module (WittVector p k) M] [Module (WittVector p k) L] [Module (WittVector p k) V]
    [Module.Free (WittVector p k) M] [Module.Finite (WittVector p k) M] [Group G]
    (F : FilteredFrobenius (WittVector.frobenius (p := p) (R := k)) r M)
    (_fontaineLaffaille : IsFontaineLaffaille p F)
    (A : FilteredFrobenius (WittVector.frobenius (p := p) (R := k)) r L)
    (D : FilteredFrobenius (WittVector.frobenius (p := p) (R := k)) r V)
    (P : PeriodMaps p A D)
    (gA : G →* (L ≃ₗ[WittVector p k] L)) (gD : G →* (V ≃ₗ[WittVector p k] V))
    (hA : ∀ g, Preserves A A (gA g).toLinearMap)
    (hD : ∀ g, Preserves D D (gD g).toLinearMap)
    (hG : ∀ n g a, (P.j n).val (gA g a) = gD g ((P.j n).val a))
    (hExact : ∀ (n : ℕ) (f : Hom F D), p ^ (n + 1) • f = 0 →
      ∃ f' : Hom F D, p • f' = f),
    ∃ e : Hom F A ⧸ (timesNat p (Hom F A)).range ≃+ Torsion p F D,
      (∀ f : Hom F A, e (QuotientAddGroup.mk f) = compare P f) ∧
      ∀ (g : G) (f : Hom F A),
        e (QuotientAddGroup.mk (postcompose ⟨(gA g).toLinearMap, hA g⟩ f)) =
          torsionPostcompose ⟨(gD g).toLinearMap, hD g⟩ (e (QuotientAddGroup.mk f)) := by
  sorry

end OMA.S_mo_499544
