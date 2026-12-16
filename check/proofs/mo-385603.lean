import OMAStatements.S_mo_385603
import Mathlib.Tactic

-- Problem: mo-385603: Rees deformation of a filtered module
-- Upstream: formal-conjectures statements/mo-385603.lean:0 (declaration OMA.S_mo_385603.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: the Rees module is the direct sum of the F n with t acting as the inclusion F n -> F (n+1)
-- (Module.AEval'); coker t is the associated graded and coker (t - 1) is M (exhaustiveness),
-- both via liftQ maps with explicit inverses.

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
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on _ q (fun y => ?_)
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

