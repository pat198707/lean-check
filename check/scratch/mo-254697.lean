import Mathlib

/-!
Source: https://mathoverflow.net/questions/254697

For one fixed dg category A that is not quasi-equivalent to the empty category,
does an isomorphism RHom(A,B) ≅ RHom(A,C) in Hqe imply B ≅ C in Hqe?
The author's comment confirms that A is fixed. The statement gives a counterexample
over ℤ, with A the one-object dg category whose Hom complex is zero.

We define small dg categories and localize at quasi-equivalences. For this A,
the derived tensor X ⊗ᴸ A is the dg category with object type X.Obj and zero
Hom complexes. Indeed A is Homwise flat (all its Hom complexes are zero).
The ordinary tensor with A has zero Hom complexes, and tensoring with A
preserves quasi-equivalences. The identification on objects uses X.Obj × Unit ≃ X.Obj.

RHom(A,B) is expressed by its defining natural bijection on Hqe Hom sets.
-/

namespace OMA.S_mo_254697

open CategoryTheory

/-- The Hom modules are total modules, with a direct sum grading given by projections. -/
structure Dg where
  Obj : Type
  Hom : Obj → Obj → ModuleCat.{0} ℤ
  proj : ∀ X Y, ℤ → Hom X Y →ₗ[ℤ] Hom X Y
  d : ∀ X Y, Hom X Y →ₗ[ℤ] Hom X Y
  ident : ∀ X, Hom X X
  comp : ∀ X Y Z, Hom X Y →ₗ[ℤ] Hom Y Z →ₗ[ℤ] Hom X Z
  project : ∀ X Y n m (f : Hom X Y),
    proj X Y n (proj X Y m f) = if n = m then proj X Y m f else 0
  decompose : ∀ X Y (f : Hom X Y), ∃ s : Finset ℤ, (∑ n ∈ s, proj X Y n f) = f
  d_sq : ∀ X Y (f : Hom X Y), d X Y (d X Y f) = 0
  d_degree : ∀ X Y n (f : Hom X Y), proj X Y n f = f →
    proj X Y (n + 1) (d X Y f) = d X Y f
  id_degree : ∀ X, proj X X 0 (ident X) = ident X
  id_closed : ∀ X, d X X (ident X) = 0
  id_comp : ∀ X Y (f : Hom X Y), comp X X Y (ident X) f = f
  comp_id : ∀ X Y (f : Hom X Y), comp X Y Y f (ident Y) = f
  assoc : ∀ W X Y Z (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp W Y Z (comp W X Y f g) h = comp W X Z f (comp X Y Z g h)
  comp_degree : ∀ X Y Z n m (f : Hom X Y) (g : Hom Y Z),
    proj X Y n f = f → proj Y Z m g = g →
    proj X Z (n + m) (comp X Y Z f g) = comp X Y Z f g
  leibniz : ∀ X Y Z m (f : Hom X Y) (g : Hom Y Z), proj Y Z m g = g →
    d X Z (comp X Y Z f g) =
      comp X Y Z f (d Y Z g) + (if Even m then (1 : ℤ) else -1) • comp X Y Z (d X Y f) g

structure DgMap (A B : Dg) where
  obj : A.Obj → B.Obj
  hom : ∀ X Y, A.Hom X Y →ₗ[ℤ] B.Hom (obj X) (obj Y)
  map_id : ∀ X, hom X X (A.ident X) = B.ident (obj X)
  map_comp : ∀ X Y Z (f : A.Hom X Y) (g : A.Hom Y Z),
    hom X Z (A.comp X Y Z f g) = B.comp (obj X) (obj Y) (obj Z) (hom X Y f) (hom Y Z g)
  map_d : ∀ X Y (f : A.Hom X Y), hom X Y (A.d X Y f) = B.d (obj X) (obj Y) (hom X Y f)
  map_proj : ∀ X Y n (f : A.Hom X Y),
    hom X Y (A.proj X Y n f) = B.proj (obj X) (obj Y) n (hom X Y f)

def DgMap.ext {A B : Dg} {F G : DgMap A B} (h : F.obj = G.obj)
    (k : HEq F.hom G.hom) : F = G := by
  cases F
  cases G
  cases h
  cases k
  rfl

instance : Category.{0} Dg where
  Hom := DgMap
  id A :=
    { obj := id
      hom := fun _ _ => LinearMap.id
      map_id := fun _ => rfl
      map_comp := fun _ _ _ _ _ => rfl
      map_d := fun _ _ _ => rfl
      map_proj := fun _ _ _ _ => rfl }
  comp F G :=
    { obj := G.obj ∘ F.obj
      hom := fun X Y => (G.hom (F.obj X) (F.obj Y)).comp (F.hom X Y)
      map_id := fun X => by simp [F.map_id, G.map_id]
      map_comp := fun X Y Z f g => by simp [F.map_comp, G.map_comp]
      map_d := fun X Y f => by simp [F.map_d, G.map_d]
      map_proj := fun X Y n f => by simp [F.map_proj, G.map_proj] }
  id_comp F := by cases F; rfl
  comp_id F := by cases F; rfl
  assoc F G H := by cases F; cases G; cases H; rfl

def Dg.Cycle (A : Dg) {X Y : A.Obj} (n : ℤ) (f : A.Hom X Y) : Prop :=
  A.proj X Y n f = f ∧ A.d X Y f = 0

def Dg.Boundary (A : Dg) {X Y : A.Obj} (n : ℤ) (f : A.Hom X Y) : Prop :=
  ∃ s : A.Hom X Y, A.proj X Y (n - 1) s = s ∧ A.d X Y s = f

/-- A quasi-isomorphism on each Hom complex and essential surjectivity on H⁰. -/
def quasiEquiv : MorphismProperty Dg := fun A B F =>
  (∀ X Y n (f : A.Hom X Y), A.Cycle n f →
    B.Boundary n (F.hom X Y f) → A.Boundary n f) ∧
  (∀ X Y n (g : B.Hom (F.obj X) (F.obj Y)), B.Cycle n g →
    ∃ f : A.Hom X Y, A.Cycle n f ∧ B.Boundary n (g - F.hom X Y f)) ∧
  (∀ Y : B.Obj, ∃ (X : A.Obj) (f : B.Hom (F.obj X) Y) (g : B.Hom Y (F.obj X)),
    B.Cycle 0 f ∧ B.Cycle 0 g ∧
    B.Boundary 0 (B.comp _ _ _ f g - B.ident (F.obj X)) ∧
    B.Boundary 0 (B.comp _ _ _ g f - B.ident Y))

abbrev Hqe := quasiEquiv.Localization
abbrev Q : Dg ⥤ Hqe := quasiEquiv.Q

abbrev zeroHoms (T : Type) : Dg where
  Obj := T
  Hom := fun _ _ => ModuleCat.of ℤ PUnit
  proj := fun _ _ _ => 0
  d := fun _ _ => 0
  ident := fun _ => 0
  comp := fun _ _ _ => 0
  project := by intros; exact Subsingleton.elim _ _
  decompose := fun _ _ _ => ⟨∅, Subsingleton.elim _ _⟩
  d_sq := by intros; exact Subsingleton.elim _ _
  d_degree := by intros; exact Subsingleton.elim _ _
  id_degree := by intros; exact Subsingleton.elim _ _
  id_closed := by intros; exact Subsingleton.elim _ _
  id_comp := by intros; exact Subsingleton.elim _ _
  comp_id := by intros; exact Subsingleton.elim _ _
  assoc := by intros; exact Subsingleton.elim _ _
  comp_degree := by intros; exact Subsingleton.elim _ _
  leibniz := by intros; exact Subsingleton.elim _ _

abbrev A : Dg := zeroHoms Unit
abbrev emptyDg : Dg := zeroHoms Empty

def zeroMap {T U : Type} (f : T → U) : zeroHoms T ⟶ zeroHoms U where
  obj := f
  hom := fun _ _ => 0
  map_id := by intros; exact Subsingleton.elim _ _
  map_comp := by intros; exact Subsingleton.elim _ _
  map_d := by intros; exact Subsingleton.elim _ _
  map_proj := by intros; exact Subsingleton.elim _ _

def tensorZero : Dg ⥤ Dg where
  obj X := zeroHoms X.Obj
  map F := zeroMap F.obj
  map_id X := by
    apply DgMap.ext rfl
    exact heq_of_eq (funext fun _ => funext fun _ => Subsingleton.elim _ _)
  map_comp F G := by
    apply DgMap.ext rfl
    exact heq_of_eq (funext fun _ => funext fun _ => Subsingleton.elim _ _)

def tensorZero_preserves {X Y : Dg} (f : X ⟶ Y) (hf : quasiEquiv f) :
    quasiEquiv (tensorZero.map f) := by
  have bdy (T : Type) (U V : T) (n : ℤ) (z : (zeroHoms T).Hom U V) :
      (zeroHoms T).Boundary n z :=
    ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have cyc (T : Type) (U V : T) (n : ℤ) (z : (zeroHoms T).Hom U V) :
      (zeroHoms T).Cycle n z :=
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine ⟨fun U V n z _ _ => bdy X.Obj U V n z, ?_, ?_⟩
  · intro U V n z _
    exact ⟨0, cyc X.Obj U V n 0, bdy Y.Obj _ _ _ _⟩
  · intro V
    obtain ⟨U, _, _, _⟩ := hf.2.2 V
    exact ⟨U, 0, 0, cyc Y.Obj _ _ _ _, cyc Y.Obj _ _ _ _,
      bdy Y.Obj _ _ _ _, bdy Y.Obj _ _ _ _⟩

noncomputable def tensorA : Hqe ⥤ Hqe :=
  Localization.Construction.lift (tensorZero ⋙ Q)
    (fun _ _ f hf => quasiEquiv.Q_inverts _ (tensorZero_preserves f hf))

/-- The adjunction bijections are natural in the test object. -/
def IsRHom (B R : Hqe) : Prop :=
  ∃ e : ∀ X : Hqe, (tensorA.obj X ⟶ B) ≃ (X ⟶ R),
    ∀ (X Y : Hqe) (f : X ⟶ Y) (g : tensorA.obj Y ⟶ B),
      e X (tensorA.map f ≫ g) = f ≫ e Y g

theorem main :
    ¬ Nonempty (Q.obj A ≅ Q.obj emptyDg) ∧
    ∃ B C R S : Hqe, IsRHom B R ∧ IsRHom C S ∧
      Nonempty (R ≅ S) ∧ ¬ Nonempty (B ≅ C) := by
  sorry

end OMA.S_mo_254697


-- Problem: mo-254697: RHom(A,B) does not determine B for a nonempty dg category A
-- Upstream: formal-conjectures statements/mo-254697.lean:0 (declaration OMA.S_mo_254697.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: having an object whose identity is a boundary is preserved by dg functors and reflected by
-- quasi-equivalences, hence passes along morphisms of Hqe. The integers as a one-object dg category B have no
-- such object and neither does the empty category C, so for the zero category A both RHom(A,B) and RHom(A,C)
-- are empty, while B and C are not isomorphic since B has an object.

open CategoryTheory
open OMA.S_mo_254697

namespace OMA.Sol_S_mo_254697

/-- A property of dg categories that is preserved by dg functors and reflected by
quasi-equivalences is preserved by morphisms of the localization. -/
theorem inv_of_hom (p : Dg → Prop) (mono : ∀ (X Y : Dg), (X ⟶ Y) → p X → p Y)
    (refl : ∀ (X Y : Dg) (F : X ⟶ Y), quasiEquiv F → p Y → p X)
    {X Y : Dg} (f : Q.obj X ⟶ Q.obj Y) (h : p X) : p Y := by
  let G : Dg ⥤ Prop :=
    { obj := p
      map := fun {X Y} F => homOfLE (mono X Y F)
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  have hG : quasiEquiv.IsInvertedBy G := by
    intro X Y F hF
    exact ⟨homOfLE (refl X Y F hF), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have g : G.obj X ⟶ G.obj Y := (Localization.Construction.lift G hG).map f
  exact leOfHom g h

theorem nonempty_of_hom {X Y : Dg} (f : Q.obj X ⟶ Q.obj Y) (h : Nonempty X.Obj) :
    Nonempty Y.Obj := by
  refine inv_of_hom (fun Z => Nonempty Z.Obj) ?_ ?_ f h
  · rintro X Y F ⟨x⟩
    exact ⟨F.obj x⟩
  · rintro X Y F hF ⟨y⟩
    obtain ⟨x, _⟩ := hF.2.2 y
    exact ⟨x⟩

def HasZero (X : Dg) : Prop := ∃ x : X.Obj, X.Boundary 0 (X.ident x)

theorem hasZero_map (X Y : Dg) (F : X ⟶ Y) : HasZero X → HasZero Y := by
  rintro ⟨x, s, hs, hd⟩
  refine ⟨F.obj x, F.hom x x s, ?_, ?_⟩
  · rw [← F.map_proj, hs]
  · rw [← F.map_d, hd, F.map_id]

theorem hasZero_reflect (X Y : Dg) (F : X ⟶ Y) (hF : quasiEquiv F) :
    HasZero Y → HasZero X := by
  rintro ⟨y, s, hs, hd⟩
  obtain ⟨x, f, g, hf, hg, ⟨r, hr, hdr⟩, _⟩ := hF.2.2 y
  refine ⟨x, hF.1 x x 0 (X.ident x) ⟨X.id_degree x, X.id_closed x⟩ ?_⟩
  have h1 : Y.d _ _ (Y.comp _ _ _ f s) = f := by
    rw [Y.leibniz _ _ _ (0 - 1) f s hs, hd, hf.2, map_zero, LinearMap.zero_apply]
    first
      | exact (congrArg₂ (fun p q => p + q) (Y.comp_id _ _ f) (smul_zero _)).trans (add_zero _)
      | (erw [smul_zero, add_zero]; exact Y.comp_id _ _ f)
      | simp [Y.comp_id]
  have h2 : Y.d _ _ (Y.comp _ _ _ (Y.comp _ _ _ f s) g) = Y.comp _ _ _ f g := by
    rw [Y.leibniz _ _ _ 0 _ g hg.1, hg.2, map_zero, zero_add, h1, if_pos (by decide), one_smul]
  have h3 := Y.comp_degree _ _ _ _ 0 _ g (Y.comp_degree _ _ _ 0 (0 - 1) f s hf.1 hs) hg.1
  have h4 : ((0 : ℤ) + (0 - 1) + 0) = 0 - 1 := by norm_num
  rw [h4] at h3
  refine ⟨Y.comp _ _ _ (Y.comp _ _ _ f s) g - r, ?_, ?_⟩
  · rw [map_sub, h3, hr]
  · rw [map_sub, h2, hdr, F.map_id, sub_sub_cancel]

theorem hasZero_of_hom {X Y : Dg} (f : Q.obj X ⟶ Q.obj Y) (h : HasZero X) : HasZero Y :=
  inv_of_hom HasZero hasZero_map hasZero_reflect f h

theorem hasZero_zeroHoms {T : Type} (h : Nonempty T) : HasZero (zeroHoms T) := by
  obtain ⟨t⟩ := h
  exact ⟨t, 0, Subsingleton.elim (α := PUnit) _ _, Subsingleton.elim (α := PUnit) _ _⟩

def fromEmpty (I X : Dg) (hI : IsEmpty I.Obj) : I ⟶ X where
  obj := fun x => (hI.false x).elim
  hom := fun x => (hI.false x).elim
  map_id := fun x => (hI.false x).elim
  map_comp := fun x => (hI.false x).elim
  map_d := fun x => (hI.false x).elim
  map_proj := fun x => (hI.false x).elim

theorem fromEmpty_unique {I X : Dg} (hI : IsEmpty I.Obj) (F G : I ⟶ X) : F = G := by
  have h : F.obj = G.obj := funext fun x => (hI.false x).elim
  refine DgMap.ext h ?_
  refine Function.hfunext rfl ?_
  intro x
  exact (hI.false x).elim

theorem subsingleton_from (I : Dg) (hI : IsEmpty I.Obj) (Z : Hqe) :
    Subsingleton (Q.obj I ⟶ Z) := by
  let F₁ : Hqe ⥤ Hqe := (Functor.const Hqe).obj (Q.obj I)
  let τ : quasiEquiv.Q ⋙ F₁ ⟶ quasiEquiv.Q ⋙ 𝟭 Hqe :=
    { app := fun X => Q.map (fromEmpty I X hI)
      naturality := by
        intro X Y f
        change 𝟙 (Q.obj I) ≫ Q.map (fromEmpty I Y hI) = Q.map (fromEmpty I X hI) ≫ Q.map f
        rw [Category.id_comp, ← Q.map_comp]
        exact congrArg Q.map (fromEmpty_unique hI _ _) }
  let σ := Localization.Construction.natTransExtension τ
  have h1 : σ.app (Q.obj I) = 𝟙 (Q.obj I) := by
    have h : σ.app (Q.obj I) = τ.app I := Localization.Construction.NatTransExtension.app_eq τ I
    rw [h]
    change Q.map (fromEmpty I I hI) = 𝟙 (Q.obj I)
    rw [fromEmpty_unique hI (fromEmpty I I hI) (𝟙 I), Q.map_id]
  have h2 : ∀ f : Q.obj I ⟶ Z, f = σ.app Z := by
    intro f
    have h : 𝟙 (Q.obj I) ≫ σ.app Z = σ.app (Q.obj I) ≫ f := σ.naturality f
    rw [h1, Category.id_comp] at h
    exact ((Category.id_comp f).symm.trans h.symm)
  exact ⟨fun f g => (h2 f).trans (h2 g).symm⟩

theorem isRHom_of_not_hasZero (B : Dg) (hB : ¬ HasZero B) :
    IsRHom (Q.obj B) (Q.obj emptyDg) := by
  have key : ∀ X : Hqe, Subsingleton (tensorA.obj X ⟶ Q.obj B) ∧
      Subsingleton (X ⟶ Q.obj emptyDg) ∧
      (Nonempty (tensorA.obj X ⟶ Q.obj B) ↔ Nonempty (X ⟶ Q.obj emptyDg)) := by
    intro X
    obtain ⟨X₀, rfl⟩ : ∃ X₀, Q.obj X₀ = X :=
      (Localization.Construction.objEquiv quasiEquiv).surjective X
    change Subsingleton (Q.obj (zeroHoms X₀.Obj) ⟶ Q.obj B) ∧
      Subsingleton (Q.obj X₀ ⟶ Q.obj emptyDg) ∧
      (Nonempty (Q.obj (zeroHoms X₀.Obj) ⟶ Q.obj B) ↔ Nonempty (Q.obj X₀ ⟶ Q.obj emptyDg))
    by_cases h : Nonempty X₀.Obj
    · have e1 : (Q.obj (zeroHoms X₀.Obj) ⟶ Q.obj B) → False := fun f =>
        hB (hasZero_of_hom f (hasZero_zeroHoms h))
      have e2 : (Q.obj X₀ ⟶ Q.obj emptyDg) → False := fun f =>
        (nonempty_of_hom f h).elim fun x => Empty.elim x
      exact ⟨⟨fun f => (e1 f).elim⟩, ⟨fun f => (e2 f).elim⟩,
        ⟨fun ⟨f⟩ => (e1 f).elim, fun ⟨f⟩ => (e2 f).elim⟩⟩
    · have h' : IsEmpty X₀.Obj := not_nonempty_iff.mp h
      have h'' : IsEmpty (zeroHoms X₀.Obj).Obj := h'
      exact ⟨subsingleton_from _ h'' _, subsingleton_from _ h' _,
        ⟨fun _ => ⟨Q.map (fromEmpty _ _ h')⟩, fun _ => ⟨Q.map (fromEmpty _ _ h'')⟩⟩⟩
  refine ⟨fun X =>
    { toFun := fun f => Classical.choice ((key X).2.2.mp ⟨f⟩)
      invFun := fun f => Classical.choice ((key X).2.2.mpr ⟨f⟩)
      left_inv := fun _ => (key X).1.elim _ _
      right_inv := fun _ => (key X).2.1.elim _ _ }, ?_⟩
  intro X Y f g
  exact (key X).2.1.elim _ _

/-- The integers as a one-object dg category concentrated in degree zero. -/
def intDg : Dg where
  Obj := Unit
  Hom := fun _ _ => ModuleCat.of ℤ ℤ
  proj := fun _ _ n => if n = 0 then (LinearMap.id : ℤ →ₗ[ℤ] ℤ) else 0
  d := fun _ _ => (0 : ℤ →ₗ[ℤ] ℤ)
  ident := fun _ => (1 : ℤ)
  comp := fun _ _ _ => LinearMap.mul ℤ ℤ
  project := by
    intro _ _ n m f
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · subst hm; subst hn; rfl
      · subst hm
        rw [if_neg hn, if_neg hn]; rfl
    · rw [if_neg hm]
      refine (map_zero _).trans ?_
      split_ifs <;> rfl
  decompose := by
    intro _ _ f
    refine ⟨{0}, ?_⟩
    rw [Finset.sum_singleton]; rfl
  d_sq := fun _ _ _ => rfl
  d_degree := fun _ _ _ _ _ => map_zero _
  id_degree := fun _ => rfl
  id_closed := fun _ => rfl
  id_comp := fun _ _ f => one_mul (M := ℤ) f
  comp_id := fun _ _ f => mul_one (M := ℤ) f
  assoc := fun _ _ _ _ f g h => mul_assoc (G := ℤ) f g h
  comp_degree := by
    intro _ _ _ n m f g hf hg
    by_cases hn : n = 0
    · by_cases hm : m = 0
      · subst hm; subst hn; rfl
      · rw [if_neg hm] at hg
        have hg' : g = 0 := hg.symm
        rw [hg', map_zero, map_zero]
    · rw [if_neg hn] at hf
      have hf' : f = 0 := hf.symm
      rw [hf', map_zero, LinearMap.zero_apply, map_zero]
  leibniz := by
    intro _ _ _ m f g _
    change (0 : ℤ) = (f : ℤ) * (0 : ℤ) + (if Even m then (1 : ℤ) else -1) * ((0 : ℤ) * (g : ℤ))
    rw [mul_zero, zero_mul, mul_zero, add_zero]

theorem not_hasZero_int : ¬ HasZero intDg := by
  rintro ⟨_, s, _, hs⟩
  have h : (0 : ℤ) = 1 := hs
  exact zero_ne_one h

theorem not_hasZero_empty : ¬ HasZero emptyDg := by
  rintro ⟨x, _⟩
  exact Empty.elim x

theorem not_iso_empty (X : Dg) (h : Nonempty X.Obj) :
    ¬ Nonempty (Q.obj X ≅ Q.obj emptyDg) := by
  rintro ⟨e⟩
  exact (nonempty_of_hom e.hom h).elim fun x => Empty.elim x

theorem main_aux :
    ¬ Nonempty (Q.obj A ≅ Q.obj emptyDg) ∧
    ∃ B C R S : Hqe, IsRHom B R ∧ IsRHom C S ∧
      Nonempty (R ≅ S) ∧ ¬ Nonempty (B ≅ C) :=
  ⟨not_iso_empty A ⟨()⟩, Q.obj intDg, Q.obj emptyDg, Q.obj emptyDg, Q.obj emptyDg,
    isRHom_of_not_hasZero _ not_hasZero_int, isRHom_of_not_hasZero _ not_hasZero_empty,
    ⟨Iso.refl _⟩, not_iso_empty intDg ⟨()⟩⟩

end OMA.Sol_S_mo_254697

theorem OMA.solution : type_of% @OMA.S_mo_254697.main := OMA.Sol_S_mo_254697.main_aux

#print axioms OMA.solution
