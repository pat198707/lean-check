import Mathlib

/-!
# Spectral sequences as deformation theory

Source: https://mathoverflow.net/questions/385603
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* The source views a filtration $\\cdots \\to F_n \\to F_{n+1} \\to \\cdots$
  geometrically: $F = \\bigoplus_n F_n$ is a module over the polynomial ring
  (over the sphere spectrum in the source; over a commutative ring in this
  algebraic encoding), where $t$ shifts along the filtration, hence a
  quasicoherent sheaf over the affine line; the grading is the
  $\\mathbb{G}_m$-equivariant structure; the fibre over $t = 0$ is the
  associated graded (the $E_1$ page), the restrictions to the infinitesimal
  neighbourhoods $t^r = 0$ are the later pages, and inverting or evaluating
  away from $0$ recovers the filtered object itself, e.g. the fibre at
  $t = 1$ is $\\varinjlim F_n$. Comments on the source page supply the
  algebraic form: Balderrama's $t$-Bockstein spectral sequence deforms the
  filtration spectral sequence after inverting $t$, and Lawson's extended
  Rees algebra $R[It, t^{-1}]$ with $t = 0$ giving the associated graded and
  $t$ inverted recovering $R[t^{\\pm 1}]$ (deformation to the normal cone).
* The questions asked are: (1) is this perspective developed anywhere in
  more detail; (2) what can be said about convergence of the spectral
  sequence from this perspective, in particular relating information over
  an infinitesimal neighbourhood such as $\\mathrm{Spec}\\,k[[t]]$ to the
  nearby point $t = 1$ (flatness is suggested); (3) for other groups $G$
  and $G$-spaces $X$, are there similar algebraic interpretations of
  $G$-equivariant sheaves and their spectral sequences.
* Encoding: the precise algebraic assertions behind (1) and (2) are
  formalized as the existence of a Rees deformation module for every
  exhaustive filtration: a module over $k[t]$ whose underlying module is
  the direct sum of the filtration pieces, whose fibre at $t = 0$ is the
  associated graded, and whose fibre at $t = 1$ is the original module.
  Question (3) poses no precise assertion (the source itself says the
  generalized filtrations are not clear), so it is recorded here as
  a limitation rather than formalized. Mathlib has no spectral sequences
  of filtered complexes and no $E_r$-page convergence API, so the pages
  and differentials themselves are not formalized; the base ring replaces
  the sphere spectrum, the algebraic core of the picture. This is the
  concrete blocker for the $E_\\infty$ convergence statement.
-/

namespace OMA.S_mo_385603

universe uR uM

/-- An exhaustive filtration of a module by submodules indexed by the
integers, with successive inclusions. -/
structure FiltrationData (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] where
  F : ℤ → Submodule R M
  mono : ∀ n : ℤ, F n ≤ F (n + 1)
  exhaustive : ∀ x : M, ∃ n : ℤ, x ∈ F n

/-- The associated graded piece $F_{n+1}/F_n$ of a filtration. -/
abbrev grPiece {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (Fil : FiltrationData R M) (n : ℤ) : Type _ :=
  (Fil.F (n + 1)) ⧸ (Fil.F n).comap (Fil.F (n + 1)).subtype

/-- Rees deformation data for a filtration: a module over the polynomial
ring whose underlying module is the direct sum of the filtration pieces,
with fibre at $t = 0$ the associated graded and fibre at $t = 1$ the
original module. -/
structure ReesData (R : Type uR) [CommRing R] (M : Type uM) [AddCommGroup M]
    [Module R M] (Fil : FiltrationData R M) where
  RM : Type uM
  [addRM : AddCommGroup RM]
  [modRM : Module (Polynomial R) RM]
  [modRMR : Module R RM]
  [towerRM : IsScalarTower R (Polynomial R) RM]
  [smulCommRM : SMulCommClass (Polynomial R) R RM]
  underIso : Nonempty (RM ≃ₗ[R] DirectSum ℤ (fun n => Fil.F n))
  fiber0Iso : Nonempty
    ((RM ⧸ LinearMap.range
      (Algebra.lsmul R R RM (Polynomial.X : Polynomial R))) ≃ₗ[R]
      DirectSum ℤ (fun n => grPiece Fil n))
  fiber1Iso : Nonempty
    ((RM ⧸ LinearMap.range
      (Algebra.lsmul R R RM ((Polynomial.X : Polynomial R) - 1))) ≃ₗ[R] M)

theorem main : ∀ (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (Fil : FiltrationData R M), Nonempty (ReesData R M Fil) := by
  sorry

end OMA.S_mo_385603

open OMA.S_mo_385603

section Rees

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  (Fil : FiltrationData R M)

/-- The underlying module of the Rees module: the direct sum of the pieces. -/
abbrev ReesN := DirectSum ℤ (fun n => ↥(Fil.F n))

/-- The associated graded module. -/
abbrev ReesG := DirectSum ℤ (fun n => grPiece Fil n)

/-- Multiplication by `t`: the inclusion `F n → F (n + 1)` on each summand. -/
noncomputable def shiftMap : ReesN Fil →ₗ[R] ReesN Fil :=
  DirectSum.toModule R ℤ _ (fun n => DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) (n + 1) ∘ₗ
    Submodule.inclusion (Fil.mono n))

lemma shiftMap_lof (n : ℤ) (x : Fil.F n) :
    shiftMap Fil (DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) n x) =
      DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) (n + 1) ⟨x.1, Fil.mono n x.2⟩ := by
  simp only [shiftMap, DirectSum.toModule_lof, LinearMap.comp_apply]
  rfl

lemma lofF_congr {a b : ℤ} (hab : a = b) (y : M) (h1 : y ∈ Fil.F a) (h2 : y ∈ Fil.F b) :
    DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) a ⟨y, h1⟩ =
      DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) b ⟨y, h2⟩ := by
  subst hab; rfl

lemma lofG_congr {a b : ℤ} (hab : a = b) (y : M) (h1 : y ∈ Fil.F (a + 1))
    (h2 : y ∈ Fil.F (b + 1)) :
    DirectSum.lof R ℤ (fun n => grPiece Fil n) a (Submodule.Quotient.mk ⟨y, h1⟩) =
      DirectSum.lof R ℤ (fun n => grPiece Fil n) b (Submodule.Quotient.mk ⟨y, h2⟩) := by
  subst hab; rfl

/-- The projection to the associated graded: `F m → F m / F (m - 1)`. -/
noncomputable def piG : ReesN Fil →ₗ[R] ReesG Fil :=
  DirectSum.toModule R ℤ _ (fun m => DirectSum.lof R ℤ (fun n => grPiece Fil n) (m - 1) ∘ₗ
    (Submodule.mkQ ((Fil.F (m - 1)).comap (Fil.F (m - 1 + 1)).subtype) ∘ₗ
      Submodule.inclusion (le_of_eq (by rw [sub_add_cancel]) : Fil.F m ≤ Fil.F (m - 1 + 1))))

lemma piG_lof (m : ℤ) (x : Fil.F m) (h : (x : M) ∈ Fil.F (m - 1 + 1)) :
    piG Fil (DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) m x) =
      DirectSum.lof R ℤ (fun n => grPiece Fil n) (m - 1) (Submodule.Quotient.mk ⟨x.1, h⟩) := by
  simp only [piG, DirectSum.toModule_lof, LinearMap.comp_apply, Submodule.mkQ_apply]
  rfl

lemma piG_shift : piG Fil ∘ₗ shiftMap Fil = 0 := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.zero_comp, LinearMap.zero_apply, shiftMap_lof]
  rw [piG_lof Fil (n + 1) _ (by simpa using Fil.mono n x.2)]
  have hx : (x : M) ∈ Fil.F (n + 1 - 1) := by simpa using x.2
  rw [(Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_comap.mpr hx), map_zero]

/-- The cokernel of `t` maps to the associated graded. -/
noncomputable def fwdG : (ReesN Fil ⧸ LinearMap.range (shiftMap Fil)) →ₗ[R] ReesG Fil :=
  Submodule.liftQ (M₂ := ReesG Fil) (τ₁₂ := RingHom.id R) (LinearMap.range (shiftMap Fil)) (piG Fil)
    (LinearMap.range_le_ker_iff.mpr (piG_shift Fil))

/-- One graded piece maps to the cokernel of `t`. -/
noncomputable def grToCoker (n : ℤ) :
    grPiece Fil n →ₗ[R] ReesN Fil ⧸ LinearMap.range (shiftMap Fil) :=
  Submodule.liftQ ((Fil.F n).comap (Fil.F (n + 1)).subtype)
    ((LinearMap.range (shiftMap Fil)).mkQ ∘ₗ DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) (n + 1))
    (by
      intro y hy
      have hy' : (y : M) ∈ Fil.F n := Submodule.mem_comap.mp hy
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range.mpr
        ⟨DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) n ⟨y.1, hy'⟩, (shiftMap_lof Fil n _).trans rfl⟩)

/-- The associated graded maps to the cokernel of `t`. -/
noncomputable def bwdG : ReesG Fil →ₗ[R] ReesN Fil ⧸ LinearMap.range (shiftMap Fil) :=
  DirectSum.toModule R ℤ _ (fun n => grToCoker Fil n)

lemma fwdG_bwdG : fwdG Fil ∘ₗ bwdG Fil = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  refine Submodule.linearMap_qext ((Fil.F n).comap (Fil.F (n + 1)).subtype) ?_
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply, bwdG,
    DirectSum.toModule_lof, grToCoker, Submodule.liftQ_apply, fwdG]
  rw [piG_lof Fil (n + 1) y (by simpa using y.2)]
  exact lofG_congr Fil (by ring) _ _ _

lemma bwdG_fwdG : bwdG Fil ∘ₗ fwdG Fil = LinearMap.id := by
  refine Submodule.linearMap_qext (LinearMap.range (shiftMap Fil)) ?_
  apply DirectSum.linearMap_ext
  intro m
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply, fwdG,
    Submodule.liftQ_apply]
  rw [piG_lof Fil m x (by simpa using x.2)]
  simp only [bwdG, DirectSum.toModule_lof, grToCoker, Submodule.liftQ_apply,
    LinearMap.comp_apply, Submodule.mkQ_apply]
  exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (shiftMap Fil)))
    (lofF_congr Fil (sub_add_cancel m 1) x.1 _ x.2)

/-- The cokernel of `t` is the associated graded. -/
noncomputable def cokerGEquiv :
    (ReesN Fil ⧸ LinearMap.range (shiftMap Fil)) ≃ₗ[R] ReesG Fil :=
  LinearEquiv.ofLinear (fwdG Fil) (bwdG Fil) (fwdG_bwdG Fil) (bwdG_fwdG Fil)

/-- The sum map to `M`. -/
noncomputable def sigmaM : ReesN Fil →ₗ[R] M :=
  DirectSum.toModule R ℤ M (fun n => (Fil.F n).subtype)

lemma sigmaM_shift : sigmaM Fil ∘ₗ (shiftMap Fil - LinearMap.id) = 0 := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.zero_comp, LinearMap.zero_apply,
    LinearMap.sub_apply, LinearMap.id_apply, map_sub, shiftMap_lof, sigmaM,
    DirectSum.toModule_lof, Submodule.subtype_apply, sub_self]

/-- The cokernel of `t - 1` maps to `M`. -/
noncomputable def fwdM :
    (ReesN Fil ⧸ LinearMap.range (shiftMap Fil - LinearMap.id)) →ₗ[R] M :=
  (LinearMap.range (shiftMap Fil - LinearMap.id)).liftQ (sigmaM Fil)
    (LinearMap.range_le_ker_iff.mpr (sigmaM_shift Fil))

lemma keyM {n k : ℤ} (hnk : n ≤ k) (y : M) (h1 : y ∈ Fil.F n) (h2 : y ∈ Fil.F k) :
    (Submodule.Quotient.mk (DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) n ⟨y, h1⟩) :
      ReesN Fil ⧸ LinearMap.range (shiftMap Fil - LinearMap.id)) =
      Submodule.Quotient.mk (DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) k ⟨y, h2⟩) := by
  induction k, hnk using Int.leInduction with
  | base => rfl
  | succ k hk ih =>
    have hk' : y ∈ Fil.F k := monotone_int_of_le_succ Fil.mono hk h1
    rw [ih hk', Submodule.Quotient.eq]
    refine LinearMap.mem_range.mpr ⟨-(DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) k ⟨y, hk'⟩), ?_⟩
    rw [map_neg, LinearMap.sub_apply, LinearMap.id_apply, shiftMap_lof]
    abel

lemma keyM' {a b : ℤ} (y : M) (ha : y ∈ Fil.F a) (hb : y ∈ Fil.F b) :
    (Submodule.Quotient.mk (DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) a ⟨y, ha⟩) :
      ReesN Fil ⧸ LinearMap.range (shiftMap Fil - LinearMap.id)) =
      Submodule.Quotient.mk (DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) b ⟨y, hb⟩) := by
  rw [keyM Fil (le_max_left a b) y ha (monotone_int_of_le_succ Fil.mono (le_max_left a b) ha),
    keyM Fil (le_max_right a b) y hb (monotone_int_of_le_succ Fil.mono (le_max_right a b) hb)]

/-- The inverse map `M → coker (t - 1)` on elements. -/
noncomputable def bwdMfun (v : M) : ReesN Fil ⧸ LinearMap.range (shiftMap Fil - LinearMap.id) :=
  Submodule.Quotient.mk (DirectSum.lof R ℤ (fun n => ↥(Fil.F n))
    (Classical.choose (Fil.exhaustive v)) ⟨v, Classical.choose_spec (Fil.exhaustive v)⟩)

lemma bwdMfun_eq (v : M) (k : ℤ) (hk : v ∈ Fil.F k) :
    bwdMfun Fil v = Submodule.Quotient.mk (DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) k ⟨v, hk⟩) :=
  keyM' Fil v _ hk

/-- The inverse map `M → coker (t - 1)`. -/
noncomputable def bwdM : M →ₗ[R] ReesN Fil ⧸ LinearMap.range (shiftMap Fil - LinearMap.id) where
  toFun := bwdMfun Fil
  map_add' v w := by
    obtain ⟨a, ha⟩ := Fil.exhaustive v
    obtain ⟨b, hb⟩ := Fil.exhaustive w
    have ha' := monotone_int_of_le_succ Fil.mono (le_max_left a b) ha
    have hb' := monotone_int_of_le_succ Fil.mono (le_max_right a b) hb
    rw [bwdMfun_eq Fil v _ ha', bwdMfun_eq Fil w _ hb', bwdMfun_eq Fil (v + w) _ (add_mem ha' hb'),
      ← Submodule.Quotient.mk_add, ← map_add (DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) _)]
    first | rfl | skip
  map_smul' c v := by
    obtain ⟨a, ha⟩ := Fil.exhaustive v
    rw [bwdMfun_eq Fil v _ ha, bwdMfun_eq Fil (c • v) _ (Submodule.smul_mem _ c ha),
      RingHom.id_apply, ← Submodule.Quotient.mk_smul,
      ← map_smul (DirectSum.lof R ℤ (fun n => ↥(Fil.F n)) _)]
    first | rfl | skip

lemma fwdM_bwdM : fwdM Fil ∘ₗ bwdM Fil = LinearMap.id := by
  apply LinearMap.ext
  intro v
  obtain ⟨a, ha⟩ := Fil.exhaustive v
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  change fwdM Fil (bwdMfun Fil v) = v
  rw [bwdMfun_eq Fil v a ha]
  simp [fwdM, sigmaM, Submodule.liftQ_apply, DirectSum.toModule_lof]

lemma bwdM_fwdM : bwdM Fil ∘ₗ fwdM Fil = LinearMap.id := by
  refine Submodule.linearMap_qext (LinearMap.range (shiftMap Fil - LinearMap.id)) ?_
  apply DirectSum.linearMap_ext
  intro m
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply, fwdM,
    Submodule.liftQ_apply, sigmaM, DirectSum.toModule_lof, Submodule.subtype_apply]
  change bwdMfun Fil (x : M) = _
  rw [bwdMfun_eq Fil (x : M) m x.2]
  first | rfl | skip

/-- The cokernel of `t - 1` is `M`. -/
noncomputable def cokerMEquiv :
    (ReesN Fil ⧸ LinearMap.range (shiftMap Fil - LinearMap.id)) ≃ₗ[R] M :=
  LinearEquiv.ofLinear (fwdM Fil) (bwdM Fil) (fwdM_bwdM Fil) (bwdM_fwdM Fil)

lemma lsmul_eq (f : Polynomial R) :
    (Algebra.lsmul R R (Module.AEval' (shiftMap Fil)) f :
      Module.AEval' (shiftMap Fil) →ₗ[R] Module.AEval' (shiftMap Fil)) =
      (Module.AEval'.of (shiftMap Fil)).toLinearMap ∘ₗ Polynomial.aeval (shiftMap Fil) f ∘ₗ
        (Module.AEval'.of (shiftMap Fil)).symm.toLinearMap := by
  apply LinearMap.ext
  intro m
  apply (Module.AEval'.of (shiftMap Fil)).symm.injective
  simp [Algebra.lsmul_coe]

lemma range_lsmul (f : Polynomial R) :
    (LinearMap.range (Polynomial.aeval (shiftMap Fil) f)).map
        (Module.AEval'.of (shiftMap Fil)).toLinearMap =
      LinearMap.range (Algebra.lsmul R R (Module.AEval' (shiftMap Fil)) f) := by
  rw [lsmul_eq, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

end Rees

theorem OMA.solution : type_of% @OMA.S_mo_385603.main := by
  intro R _ M _ _ Fil
  have hX : Polynomial.aeval (shiftMap Fil) (Polynomial.X : Polynomial R) = shiftMap Fil :=
    Polynomial.aeval_X _
  have hX1 : Polynomial.aeval (shiftMap Fil) ((Polynomial.X : Polynomial R) - 1) =
      shiftMap Fil - LinearMap.id := by
    rw [map_sub, Polynomial.aeval_X, map_one, Module.End.one_eq_id]
  exact ⟨ReesData.mk (Module.AEval' (shiftMap Fil))
    ⟨(Module.AEval'.of (shiftMap Fil)).symm⟩
    ⟨(Submodule.Quotient.equiv _ _ (Module.AEval'.of (shiftMap Fil))
      (by rw [← range_lsmul, hX])).symm.trans (cokerGEquiv Fil)⟩
    ⟨(Submodule.Quotient.equiv _ _ (Module.AEval'.of (shiftMap Fil))
      (by rw [← range_lsmul, hX1])).symm.trans (cokerMEquiv Fil)⟩⟩

#print axioms OMA.solution
