import OMAStatements.S_mo_254697
import Mathlib.Tactic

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
