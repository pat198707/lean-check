import Mathlib

/-!
# Freeness and the polytopes of a symplectic cut

Source: https://mathoverflow.net/questions/172158

For a compact symplectic manifold with a Hamiltonian torus action, fix a primitive lattice
vector defining a circle subgroup. At generic regular levels of the corresponding moment
map component, the claim is that the circle acts freely on the level if and only if both
closed half-space cuts of the moment polytope are smooth in the integral lattice.

The torus is represented by its periodic action of real time in each coordinate, with
period lattice `ℤ^k`. As in the question, there is no effectiveness assumption.
Generic means on a dense open set of cut levels. A facet is an exposed face of relative
codimension one. Its outward integral normal is oriented by maximizing the corresponding
linear functional. At each point of a smooth polytope, a single integral basis must
provide a normal for every facet containing that point.
-/

namespace OMA.S_mo_172158

open scoped Manifold ContDiff
open Set

abbrev Coord (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable abbrev Model (d : ℕ) := 𝓘(ℝ, Coord d)

structure SymplecticManifold (d : ℕ) where
  Point : Type
  [topology : TopologicalSpace Point]
  [hausdorff : T2Space Point]
  [secondCountable : SecondCountableTopology Point]
  [charts : ChartedSpace (Coord d) Point]
  [smoothCharts : IsManifold (Model d) ∞ Point]
  form : (x : Point) → TangentSpace (Model d) x [⋀^Fin 2]→L[ℝ] ℝ
  nondegenerate : ∀ (x : Point) (v : TangentSpace (Model d) x),
    (∀ w, form x ![v, w] = 0) → v = 0
  smoothClosed : ∀ x : Point,
    let chart := chartAt (Coord d) x
    let localForm : Coord d → Coord d [⋀^Fin 2]→L[ℝ] ℝ :=
      fun y => (form (chart.symm y)).compContinuousLinearMap
        ((mfderiv (Model d) (Model d) chart.symm y).comp
          (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)
    ContDiffOn ℝ ∞ localForm chart.target ∧
      ∀ y ∈ chart.target, extDerivWithin localForm chart.target y = 0

variable {d k : ℕ}

instance (M : SymplecticManifold d) : TopologicalSpace M.Point := M.topology
instance (M : SymplecticManifold d) : T2Space M.Point := M.hausdorff
instance (M : SymplecticManifold d) : SecondCountableTopology M.Point := M.secondCountable
instance (M : SymplecticManifold d) : ChartedSpace (Coord d) M.Point := M.charts
instance (M : SymplecticManifold d) : IsManifold (Model d) ∞ M.Point := M.smoothCharts

abbrev Lie (k : ℕ) := Fin k → ℝ
abbrev Lattice (k : ℕ) := Fin k → ℤ

def toLie (z : Lattice k) : Lie k := fun i => z i

def pairing (p ξ : Lie k) : ℝ := ∑ i, p i * ξ i

structure HamiltonianAction (M : SymplecticManifold d) (k : ℕ) where
  act : Lie k → M.Point → M.Point
  zero_act : ∀ x, act 0 x = x
  add_act : ∀ s t x, act (s + t) x = act s (act t x)
  period : ∀ (z : Lattice k) x, act (toLie z) x = x
  smoothAct : ContMDiff (𝓘(ℝ, Lie k).prod (Model d)) (Model d) ∞
    (fun p : Lie k × M.Point => act p.1 p.2)
  preservesForm : ∀ t x,
    (M.form (act t x)).compContinuousLinearMap
      (mfderiv (Model d) (Model d) (act t) x) = M.form x
  moment : M.Point → Lie k
  smoothMoment : ContMDiff (Model d) 𝓘(ℝ, Lie k) ∞ moment
  invariantMoment : ∀ t x, moment (act t x) = moment x
  generates : ∀ (ξ : Lie k) (x : M.Point) (v : TangentSpace (Model d) x),
    M.form x ![mfderiv 𝓘(ℝ) (Model d) (fun t : ℝ => act (t • ξ) x) 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1), v] =
    NormedSpace.fromTangentSpace (pairing (moment x) ξ)
      (mfderiv (Model d) 𝓘(ℝ) (fun y => pairing (moment y) ξ) x v)

def Primitive (ξ : Lattice k) : Prop :=
  ξ ≠ 0 ∧ ∀ (m : ℤ) (η : Lattice k), 1 < m → ξ ≠ m • η

def IsRegular (M : SymplecticManifold d) (h : M.Point → ℝ) (ε : ℝ) : Prop :=
  ∀ x, h x = ε → Function.Surjective (mfderiv (Model d) 𝓘(ℝ) h x)

def FreeOnLevel {M : SymplecticManifold d} (A : HamiltonianAction M k)
    (ξ : Lattice k) (ε : ℝ) : Prop :=
  ∀ x, pairing (A.moment x) (toLie ξ) = ε →
    ∀ t : ℝ, A.act (t • toLie ξ) x = x → ∃ m : ℤ, (m : ℝ) = t

noncomputable def affineDim (P : Set (Lie k)) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ P).direction

def SmoothPolytope (P : Set (Lie k)) : Prop :=
  ∀ p ∈ P, ∃ b : Module.Basis (Fin k) ℤ (Lattice k),
    ∀ F : Set (Lie k), IsExposed ℝ P F → F.Nonempty →
      affineDim F + 1 = affineDim P → p ∈ F →
      ∃ i : Fin k,
        F = {q ∈ P | ∀ r ∈ P, pairing r (toLie (b i)) ≤ pairing q (toLie (b i))}

def upperCut (P : Set (Lie k)) (ξ : Lattice k) (ε : ℝ) : Set (Lie k) :=
  {p ∈ P | ε ≤ pairing p (toLie ξ)}

def lowerCut (P : Set (Lie k)) (ξ : Lattice k) (ε : ℝ) : Set (Lie k) :=
  {p ∈ P | pairing p (toLie ξ) ≤ ε}

theorem main : ∀ (n k : ℕ) (M : SymplecticManifold (2 * n))
    (compact : CompactSpace M.Point) (A : HamiltonianAction M k) (ξ : Lattice k)
    (hξ : Primitive ξ)
    (polytope : ∃ s : Finset (Lie k), Set.range A.moment = convexHull ℝ (s : Set (Lie k))),
    ∃ U : Set ℝ, IsOpen U ∧ Dense U ∧
      ∀ ε ∈ U, IsRegular M (fun x => pairing (A.moment x) (toLie ξ)) ε →
        (FreeOnLevel A ξ ε ↔
          SmoothPolytope (upperCut (Set.range A.moment) ξ ε) ∧
          SmoothPolytope (lowerCut (Set.range A.moment) ξ ε)) := by
  sorry

end OMA.S_mo_172158


-- Problem: mo-172158: Freeness and the polytopes of a symplectic cut
-- Upstream: formal-conjectures statements/mo-172158.lean:0 (declaration OMA.S_mo_172158.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: the statement has no effectiveness assumption. Rotate the unit sphere in R^3 at double speed: the
-- half period acts trivially, so no level is free, while the moment image is an interval and all its cuts
-- are smooth one-dimensional polytopes at every regular interior level.

open scoped Manifold ContDiff
open Set
open OMA.S_mo_172158

namespace OMA.Sol_S_mo_172158

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev Sph : Type := Metric.sphere (0 : E3) 1

instance factE3 : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

instance sphManifold : IsManifold (Model 2) ∞ Sph :=
  IsManifold.of_le (n := ω) le_top

theorem mem_sph (p : E3) : p ∈ Metric.sphere (0 : E3) 1 ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The determinant as a continuous alternating form. -/
noncomputable def detC (n : ℕ) : Coord n [⋀^Fin n]→L[ℝ] ℝ where
  toMultilinearMap := ((Matrix.detRowAlternating (R := ℝ) (n := Fin n)).compLinearMap
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.toLinearMap).toMultilinearMap
  cont := by
    change Continuous fun v : Fin n → Coord n => Matrix.det (Matrix.of fun i j => v i j)
    exact Continuous.matrix_det (continuous_matrix fun i j => by
      simp only [Matrix.of_apply]
      fun_prop)
  map_eq_zero_of_eq' := ((Matrix.detRowAlternating (R := ℝ) (n := Fin n)).compLinearMap
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.toLinearMap).map_eq_zero_of_eq'

theorem detC_apply (n : ℕ) (v : Fin n → Coord n) :
    detC n v = Matrix.det (Matrix.of fun i j => v i j) := rfl

def D3 (p u w : E3) : ℝ :=
  p 0 * (u 1 * w 2 - u 2 * w 1) - p 1 * (u 0 * w 2 - u 2 * w 0) + p 2 * (u 0 * w 1 - u 1 * w 0)

theorem detC_three (p : E3) (f : Fin 2 → E3) :
    (detC 3).curryLeft p f = D3 p (f 0) (f 1) := by
  rw [ContinuousAlternatingMap.curryLeft_apply_apply, detC_apply, Matrix.det_fin_three]
  have h0 : (Matrix.vecCons p f : Fin 3 → E3) 0 = p := rfl
  have h1 : (Matrix.vecCons p f : Fin 3 → E3) 1 = f 0 := rfl
  have h2 : (Matrix.vecCons p f : Fin 3 → E3) 2 = f 1 := rfl
  simp only [Matrix.of_apply, h0, h1, h2, D3]
  ring

/-- The derivative of the inclusion of the sphere. -/
noncomputable def iD (x : Sph) : TangentSpace (Model 2) x →L[ℝ] E3 :=
  mvfderiv (Model 2) ((↑) : Sph → E3) x

theorem coe_smooth : ContMDiff (Model 2) 𝓘(ℝ, E3) ∞ ((↑) : Sph → E3) :=
  contMDiff_coe_sphere

theorem iD_perp (x : Sph) (v : TangentSpace (Model 2) x) :
    (x : E3) 0 * iD x v 0 + (x : E3) 1 * iD x v 1 + (x : E3) 2 * iD x v 2 = 0 := by
  have h : iD x v ∈ (Submodule.span ℝ {(x : E3)})ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 2) x]
    exact ⟨v, rfl⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply,
    Fin.sum_univ_three] at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  linarith

theorem iD_surj (x : Sph) (u : E3)
    (h : (x : E3) 0 * u 0 + (x : E3) 1 * u 1 + (x : E3) 2 * u 2 = 0) :
    ∃ v : TangentSpace (Model 2) x, iD x v = u := by
  have h' : u ∈ (Submodule.span ℝ {(x : E3)})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply,
      Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    linarith
  rw [← range_mvfderiv_subtypeVal (n := 2) x] at h'
  obtain ⟨v, hv⟩ := h'
  exact ⟨v, hv⟩

theorem iD_inj (x : Sph) : Function.Injective (iD x) :=
  injective_mvfderiv_subtypeVal_sphere (n := 2) x

noncomputable def om (x : Sph) : TangentSpace (Model 2) x [⋀^Fin 2]→L[ℝ] ℝ :=
  ((detC 3).curryLeft (x : E3)).compContinuousLinearMap (iD x)

theorem om_apply (x : Sph) (f : Fin 2 → TangentSpace (Model 2) x) :
    om x f = D3 x (iD x (f 0)) (iD x (f 1)) :=
  detC_three (x : E3) (fun i => iD x (f i))

theorem om_nondeg (x : Sph) (v : TangentSpace (Model 2) x)
    (h : ∀ w, om x ![v, w] = 0) : v = 0 := by
  have hx := (mem_sph x).mp x.2
  have hp := iD_perp x v
  obtain ⟨w, hw⟩ := iD_surj x
    (!₂[(x : E3) 1 * iD x v 2 - (x : E3) 2 * iD x v 1, (x : E3) 2 * iD x v 0 - (x : E3) 0 * iD x v 2,
      (x : E3) 0 * iD x v 1 - (x : E3) 1 * iD x v 0]) (by simp; ring)
  have h1 := h w
  rw [om_apply] at h1
  have h2 : D3 x (iD x v) (iD x w) = 0 := h1
  rw [hw] at h2
  simp [D3] at h2
  have h3 : iD x v 0 ^ 2 + iD x v 1 ^ 2 + iD x v 2 ^ 2 = 0 := by
    linear_combination h2 - (iD x v 0 ^ 2 + iD x v 1 ^ 2 + iD x v 2 ^ 2) * hx +
      ((x : E3) 0 * iD x v 0 + (x : E3) 1 * iD x v 1 + (x : E3) 2 * iD x v 2) * hp
  apply iD_inj x
  rw [map_zero]
  ext i
  fin_cases i
  · change iD x v 0 = 0
    nlinarith [sq_nonneg (iD x v 0), sq_nonneg (iD x v 1), sq_nonneg (iD x v 2)]
  · change iD x v 1 = 0
    nlinarith [sq_nonneg (iD x v 0), sq_nonneg (iD x v 1), sq_nonneg (iD x v 2)]
  · change iD x v 2 = 0
    nlinarith [sq_nonneg (iD x v 0), sq_nonneg (iD x v 1), sq_nonneg (iD x v 2)]

/-- Chain rule into the sphere, for a map from a normed space. -/
theorem iD_mfderiv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → Sph) (y v : V)
    (hf : MDifferentiableAt 𝓘(ℝ, V) (Model 2) f y) (x : Sph) (hx : f y = x) :
    iD x (mfderiv 𝓘(ℝ, V) (Model 2) f y v) = fderiv ℝ (fun q => (f q : E3)) y v := by
  subst hx
  have h := mfderiv_comp_apply y (g := ((↑) : Sph → E3))
    (coe_smooth.mdifferentiableAt (x := f y) (by simp)) hf v
  rw [mfderiv_eq_fderiv] at h
  exact h.symm

theorem two_form_eq (f : Coord 2 [⋀^Fin 2]→L[ℝ] ℝ) :
    f = f (fun i => EuclideanSpace.basisFun (Fin 2) ℝ i) • detC 2 := by
  ext v
  have h := congrArg (fun g : Coord 2 [⋀^Fin 2]→ₗ[ℝ] ℝ => g v)
    (AlternatingMap.eq_smul_basis_det (e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
      (f := f.toAlternatingMap))
  have h2 : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v = detC 2 v := by
    rw [Module.Basis.det_apply, detC_apply, ← Matrix.det_transpose]
    congr 1
  have h3 : f v = f (fun i => (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) *
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v := h
  rw [h2] at h3
  simpa using h3

theorem three_form_zero (f : Coord 2 [⋀^Fin 3]→L[ℝ] ℝ) : f = 0 := by
  ext v
  refine f.toAlternatingMap.map_linearDependent v ?_
  intro h
  have h1 := h.fintype_card_le_finrank
  simp at h1

theorem D3_contDiffOn {P U W : Coord 2 → E3} {s : Set (Coord 2)} (hP : ContDiffOn ℝ ∞ P s)
    (hU : ContDiffOn ℝ ∞ U s) (hW : ContDiffOn ℝ ∞ W s) :
    ContDiffOn ℝ ∞ (fun y => D3 (P y) (U y) (W y)) s := by
  have p := contDiffOn_euclidean.mp hP
  have u := contDiffOn_euclidean.mp hU
  have w := contDiffOn_euclidean.mp hW
  unfold D3
  exact (((p 0).mul (((u 1).mul (w 2)).sub ((u 2).mul (w 1)))).sub
    ((p 1).mul (((u 0).mul (w 2)).sub ((u 2).mul (w 0))))).add
    ((p 2).mul (((u 0).mul (w 1)).sub ((u 1).mul (w 0))))

theorem om_smoothClosed (x : Sph) :
    let chart := chartAt (Coord 2) x
    let localForm : Coord 2 → Coord 2 [⋀^Fin 2]→L[ℝ] ℝ :=
      fun y => (om (chart.symm y)).compContinuousLinearMap
        ((mfderiv (Model 2) (Model 2) chart.symm y).comp
          (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)
    ContDiffOn ℝ ∞ localForm chart.target ∧
      ∀ y ∈ chart.target, extDerivWithin localForm chart.target y = 0 := by
  intro chart localForm
  refine ⟨?_, fun y _ => three_form_zero _⟩
  have hs : ContMDiffOn (Model 2) (Model 2) ∞ chart.symm chart.target :=
    contMDiffOn_chart_symm
  have hg : ContDiffOn ℝ ∞ (fun y => ((chart.symm y : Sph) : E3)) chart.target :=
    contMDiffOn_iff_contDiffOn.mp (coe_smooth.comp_contMDiffOn hs)
  have hdg : ContDiffOn ℝ ∞ (fderiv ℝ (fun y => ((chart.symm y : Sph) : E3))) chart.target :=
    hg.fderiv_of_isOpen chart.open_target (by first | exact le_rfl | simp)
  have key : ∀ y ∈ chart.target, localForm y =
      D3 ((chart.symm y : Sph) : E3)
        (fderiv ℝ (fun y => ((chart.symm y : Sph) : E3)) y (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (fderiv ℝ (fun y => ((chart.symm y : Sph) : E3)) y (EuclideanSpace.basisFun (Fin 2) ℝ 1)) •
      detC 2 := by
    intro y hy
    rw [two_form_eq (localForm y)]
    congr 1
    have hd : MDifferentiableAt (Model 2) (Model 2) chart.symm y :=
      (hs.contMDiffAt (chart.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    rw [← iD_mfderiv chart.symm y _ hd _ rfl, ← iD_mfderiv chart.symm y _ hd _ rfl]
    exact om_apply (chart.symm y) _
  exact ((D3_contDiffOn hg (hdg.clm_apply contDiffOn_const)
    (hdg.clm_apply contDiffOn_const)).smul contDiffOn_const).congr key

noncomputable def S2 : SymplecticManifold 2 where
  Point := Sph
  form := om
  nondegenerate := om_nondeg
  smoothClosed := om_smoothClosed

noncomputable def R (θ : ℝ) (p : E3) : E3 :=
  !₂[Real.cos θ * p 0 - Real.sin θ * p 1, Real.sin θ * p 0 + Real.cos θ * p 1, p 2]

theorem R0 (θ : ℝ) (p : E3) : R θ p 0 = Real.cos θ * p 0 - Real.sin θ * p 1 := rfl
theorem R1 (θ : ℝ) (p : E3) : R θ p 1 = Real.sin θ * p 0 + Real.cos θ * p 1 := rfl
theorem R2 (θ : ℝ) (p : E3) : R θ p 2 = p 2 := rfl

theorem ext3 {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

noncomputable def RL (θ : ℝ) : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
  { toFun := R θ
    map_add' := fun p q => by
      apply ext3 <;> simp only [R0, R1, R2, PiLp.add_apply] <;> ring
    map_smul' := fun c p => by
      apply ext3 <;>
        simp only [R0, R1, R2, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }

theorem RL_apply (θ : ℝ) (p : E3) : RL θ p = R θ p := rfl

theorem R_mem (θ : ℝ) (p : E3) (hp : p ∈ Metric.sphere (0 : E3) 1) :
    R θ p ∈ Metric.sphere (0 : E3) 1 := by
  rw [mem_sph] at hp ⊢
  rw [R0, R1, R2]
  linear_combination hp + (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq θ

theorem D3_R (θ : ℝ) (p u w : E3) : D3 (R θ p) (R θ u) (R θ w) = D3 p u w := by
  unfold D3
  simp only [R0, R1, R2]
  linear_combination (p 0 * (u 1 * w 2 - u 2 * w 1) - p 1 * (u 0 * w 2 - u 2 * w 0) +
      p 2 * (u 0 * w 1 - u 1 * w 0)) * Real.sin_sq_add_cos_sq θ

noncomputable def rot (s : Lie 1) (x : Sph) : Sph := ⟨R (4 * Real.pi * s 0) x, R_mem _ _ x.2⟩

theorem rot_coe (s : Lie 1) (x : Sph) : ((rot s x : Sph) : E3) = R (4 * Real.pi * s 0) x := rfl

theorem R_contDiff : ContDiff ℝ ∞ (fun q : Lie 1 × E3 => R (4 * Real.pi * q.1 0) q.2) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun q : Lie 1 × E3 => Real.cos (4 * Real.pi * q.1 0) * q.2 0 -
        Real.sin (4 * Real.pi * q.1 0) * q.2 1)
      fun_prop
    · change ContDiff ℝ ∞ (fun q : Lie 1 × E3 => Real.sin (4 * Real.pi * q.1 0) * q.2 0 +
        Real.cos (4 * Real.pi * q.1 0) * q.2 1)
      fun_prop
    · change ContDiff ℝ ∞ (fun q : Lie 1 × E3 => q.2 2)
      fun_prop

theorem pair_smooth : ContMDiff (𝓘(ℝ, Lie 1).prod (Model 2)) 𝓘(ℝ, Lie 1 × E3) ∞
    (fun p : Lie 1 × Sph => ((p.1, (p.2 : E3)) : Lie 1 × E3)) := by
  have h : ContMDiff (𝓘(ℝ, Lie 1).prod (Model 2)) 𝓘(ℝ, E3) ∞
      (fun p : Lie 1 × Sph => (p.2 : E3)) :=
    ContMDiff.comp (g := ((↑) : Sph → E3)) (f := fun p : Lie 1 × Sph => p.2)
      coe_smooth contMDiff_snd
  exact ContMDiff.prodMk_space (f := fun p : Lie 1 × Sph => p.1)
    (g := fun p : Lie 1 × Sph => (p.2 : E3)) contMDiff_fst h

theorem R_pair_smooth : ContMDiff (𝓘(ℝ, Lie 1).prod (Model 2)) 𝓘(ℝ, E3) ∞
    (fun p : Lie 1 × Sph => R (4 * Real.pi * p.1 0) (p.2 : E3)) :=
  ContMDiff.comp (g := fun q : Lie 1 × E3 => R (4 * Real.pi * q.1 0) q.2)
    (f := fun p : Lie 1 × Sph => ((p.1, (p.2 : E3)) : Lie 1 × E3))
    R_contDiff.contMDiff pair_smooth

set_option maxHeartbeats 1000000 in
theorem rot_smooth : ContMDiff (𝓘(ℝ, Lie 1).prod (Model 2)) (Model 2) ∞
    (fun p : Lie 1 × Sph => rot p.1 p.2) := by
  have hm : ∀ p : Lie 1 × Sph,
      (fun p : Lie 1 × Sph => R (4 * Real.pi * p.1 0) (p.2 : E3)) p ∈ Metric.sphere (0 : E3) 1 :=
    fun p => R_mem (4 * Real.pi * p.1 0) (p.2 : E3) p.2.2
  have h3 := ContMDiff.codRestrict_sphere (n := 2) R_pair_smooth hm
  exact h3

theorem rot_fix_smooth (s : Lie 1) : ContMDiff (Model 2) (Model 2) ∞ (rot s) :=
  rot_smooth.comp (f := fun x : Sph => ((s, x) : Lie 1 × Sph)) (contMDiff_const.prodMk contMDiff_id)

theorem mfderiv_clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E3 →L[ℝ] F)
    (h : Sph → F) (hh : h = fun y : Sph => L (y : E3)) (x : Sph) (v : TangentSpace (Model 2) x) :
    (mfderiv (Model 2) 𝓘(ℝ, F) h x v : F) = L (iD x v) := by
  subst hh
  have h := mfderiv_comp_apply x (g := (L : E3 → F)) (f := ((↑) : Sph → E3))
    (L.contMDiff (n := ∞) |>.mdifferentiableAt (by simp))
    (coe_smooth.mdifferentiableAt (x := x) (by simp)) v
  rw [mfderiv_eq_fderiv, L.fderiv] at h
  exact h

theorem iD_rot (s : Lie 1) (x : Sph) (v : TangentSpace (Model 2) x) :
    iD (rot s x) (mfderiv (Model 2) (Model 2) (rot s) x v) = R (4 * Real.pi * s 0) (iD x v) := by
  have h := mfderiv_comp_apply x (g := ((↑) : Sph → E3)) (f := rot s)
    (coe_smooth.mdifferentiableAt (x := rot s x) (by simp))
    ((rot_fix_smooth s).mdifferentiableAt (by simp)) v
  have h2 := mfderiv_clm (RL (4 * Real.pi * s 0)) (((↑) : Sph → E3) ∘ rot s) rfl x v
  exact h.symm.trans h2

theorem rot_preserves (s : Lie 1) (x : Sph) :
    (om (rot s x)).compContinuousLinearMap (mfderiv (Model 2) (Model 2) (rot s) x) = om x := by
  refine ContinuousAlternatingMap.ext fun f => ?_
  refine (om_apply (rot s x) _).trans ?_
  rw [om_apply x f]
  change D3 (rot s x : Sph) (iD (rot s x) (mfderiv (Model 2) (Model 2) (rot s) x (f 0)))
    (iD (rot s x) (mfderiv (Model 2) (Model 2) (rot s) x (f 1))) = _
  rw [iD_rot, iD_rot, rot_coe, D3_R]

noncomputable def mom (x : Sph) : Lie 1 := fun _ => 4 * Real.pi * (x : E3) 2

theorem pairing_mom (x : Sph) (ξ : Lie 1) :
    pairing (mom x) ξ = 4 * Real.pi * (x : E3) 2 * ξ 0 := by
  simp [pairing, mom]

noncomputable def hL (c : ℝ) : E3 →L[ℝ] ℝ := c • EuclideanSpace.proj (2 : Fin 3)

theorem hL_apply (c : ℝ) (p : E3) : hL c p = c * p 2 := rfl

theorem mfderiv_pairing (ξ : Lie 1) (x : Sph) (v : TangentSpace (Model 2) x) :
    (mfderiv (Model 2) 𝓘(ℝ) (fun y => pairing (mom y) ξ) x v : ℝ) =
      4 * Real.pi * ξ 0 * iD x v 2 := by
  refine (mfderiv_clm (hL (4 * Real.pi * ξ 0)) _ ?_ x v).trans (hL_apply _ _)
  funext y
  rw [pairing_mom, hL_apply]
  ring

theorem curve_deriv (ξ : Lie 1) (x : Sph) :
    let X := fderiv ℝ (fun t : ℝ => ((rot (t • ξ) x : Sph) : E3)) 0 1
    X 0 = -(4 * Real.pi * ξ 0) * (x : E3) 1 ∧ X 1 = 4 * Real.pi * ξ 0 * (x : E3) 0 ∧ X 2 = 0 := by
  intro X
  have hF : ContDiff ℝ ∞ (fun t : ℝ => ((rot (t • ξ) x : Sph) : E3)) := by
    have h1 : ContMDiff 𝓘(ℝ) (Model 2) ∞ (fun t : ℝ => rot (t • ξ) x) :=
      rot_smooth.comp (f := fun t : ℝ => ((t • ξ, x) : Lie 1 × Sph))
        ((contDiff_id.smul contDiff_const).contMDiff.prodMk contMDiff_const)
    exact contMDiff_iff_contDiff.mp (coe_smooth.comp h1)
  have hd : HasDerivAt (fun t : ℝ => ((rot (t • ξ) x : Sph) : E3)) X 0 :=
    (hF.differentiable (by simp) 0).hasFDerivAt.hasDerivAt
  have hi : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => ((rot (t • ξ) x : Sph) : E3) i) (X i) 0 :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hlin : HasDerivAt (fun t : ℝ => 4 * Real.pi * (t * ξ 0)) (4 * Real.pi * ξ 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (ξ 0)).const_mul (4 * Real.pi)
    simpa using h
  have hc := hlin.cos
  have hs := hlin.sin
  simp only [zero_mul, mul_zero, Real.sin_zero, Real.cos_zero, neg_zero, one_mul] at hc hs
  refine ⟨?_, ?_, ?_⟩
  · refine (hi 0).unique ?_
    have h := (hc.mul_const ((x : E3) 0)).fun_sub (hs.mul_const ((x : E3) 1))
    refine h.congr_deriv ?_
    ring
  · refine (hi 1).unique ?_
    have h := (hs.mul_const ((x : E3) 0)).fun_add (hc.mul_const ((x : E3) 1))
    refine h.congr_deriv ?_
    ring
  · exact (hi 2).unique (hasDerivAt_const (0 : ℝ) ((x : E3) 2))

theorem rot_zero (x : Sph) : rot 0 x = x := by
  apply Subtype.ext
  rw [rot_coe]
  apply ext3 <;> simp [R0, R1, R2]

theorem rot_generates (ξ : Lie 1) (x : Sph) (v : TangentSpace (Model 2) x) :
    om x ![mfderiv 𝓘(ℝ) (Model 2) (fun t : ℝ => rot (t • ξ) x) 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1), v] =
    NormedSpace.fromTangentSpace (pairing (mom x) ξ)
      (mfderiv (Model 2) 𝓘(ℝ) (fun y => pairing (mom y) ξ) x v) := by
  refine (om_apply x _).trans ?_
  refine Eq.trans ?_ (mfderiv_pairing ξ x v).symm
  have h1 : ContMDiff 𝓘(ℝ) (Model 2) ∞ (fun t : ℝ => rot (t • ξ) x) :=
    rot_smooth.comp (f := fun t : ℝ => ((t • ξ, x) : Lie 1 × Sph))
      ((contDiff_id.smul contDiff_const).contMDiff.prodMk contMDiff_const)
  have h2 := iD_mfderiv (fun t : ℝ => rot (t • ξ) x) 0 1 (h1.mdifferentiableAt (by simp)) x
    (by simp only [zero_smul]; exact rot_zero x)
  change D3 x (iD x (mfderiv 𝓘(ℝ) (Model 2) (fun t : ℝ => rot (t • ξ) x) 0 (1 : ℝ))) (iD x v) = _
  refine (congrArg (fun q => D3 x q (iD x v)) h2).trans ?_
  obtain ⟨e0, e1, e2⟩ := curve_deriv ξ x
  have hx := (mem_sph x).mp x.2
  have hp := iD_perp x v
  simp only [D3]
  rw [e0, e1, e2]
  linear_combination (4 * Real.pi * ξ 0 * iD x v 2) * hx - (4 * Real.pi * ξ 0 * (x : E3) 2) * hp

noncomputable def rotAction : HamiltonianAction S2 1 where
  act := rot
  zero_act := rot_zero
  add_act := by
    intro s t (x : Sph)
    apply Subtype.ext
    change R (4 * Real.pi * (s 0 + t 0)) x = R (4 * Real.pi * s 0) (R (4 * Real.pi * t 0) x)
    rw [mul_add]
    apply ext3 <;> simp only [R0, R1, R2, Real.cos_add, Real.sin_add] <;> ring
  period := by
    intro z (x : Sph)
    apply Subtype.ext
    change R (4 * Real.pi * ((z 0 : ℤ) : ℝ)) x = (x : E3)
    have h : 4 * Real.pi * ((z 0 : ℤ) : ℝ) = ((2 * z 0 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    have hc : Real.cos (4 * Real.pi * ((z 0 : ℤ) : ℝ)) = 1 := by
      rw [h, Real.cos_int_mul_two_pi]
    have hs : Real.sin (4 * Real.pi * ((z 0 : ℤ) : ℝ)) = 0 := by
      have h' : 4 * Real.pi * ((z 0 : ℤ) : ℝ) = ((4 * z 0 : ℤ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [h', Real.sin_int_mul_pi]
    apply ext3 <;> simp only [R0, R1, R2, hc, hs] <;> ring
  smoothAct := rot_smooth
  preservesForm := rot_preserves
  moment := mom
  smoothMoment := by
    have h : ContDiff ℝ ∞ (fun p : E3 => (fun _ => 4 * Real.pi * p 2 : Lie 1)) := by
      fun_prop
    exact h.contMDiff.comp coe_smooth
  invariantMoment := fun _ _ => rfl
  generates := rot_generates

/-- In dimension one, every set passes the smoothness test of the statement. -/
theorem smooth_one (P : Set (Lie 1)) : SmoothPolytope P := by
  intro p hpP
  have pair1 : ∀ (r : Lie 1), pairing r (toLie (Pi.basisFun ℤ (Fin 1) 0)) = r 0 := by
    intro r
    simp [pairing, toLie]
  have pair2 : ∀ (r : Lie 1),
      pairing r (toLie (((Pi.basisFun ℤ (Fin 1)).map (LinearEquiv.neg ℤ)) 0)) = -r 0 := by
    intro r
    simp [pairing, toLie]
  have form : ∀ F : Set (Lie 1), IsExposed ℝ P F → F.Nonempty →
      affineDim F + 1 = affineDim P → p ∈ F →
      (∃ c : ℝ, F = {x ∈ P | ∀ y ∈ P, y 0 * c ≤ x 0 * c}) ∧ F ≠ P := by
    intro F hF hne hdim _
    refine ⟨?_, ?_⟩
    · obtain ⟨l, hl⟩ := hF hne
      refine ⟨l (fun _ => 1), ?_⟩
      have h : ∀ y : Lie 1, l y = y 0 * l (fun _ => 1) := by
        intro y
        have hy : y = y 0 • (fun _ => 1 : Lie 1) := by
          funext i
          rw [Subsingleton.elim i 0]
          simp
        calc l y = l (y 0 • (fun _ => 1 : Lie 1)) := by rw [← hy]
          _ = y 0 * l (fun _ => 1) := by rw [map_smul, smul_eq_mul]
      rw [hl]
      ext x
      simp only [Set.mem_setOf_eq, h x]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun y hy => by rw [← h y]; exact h2 y hy⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun y hy => by rw [h y]; exact h2 y hy⟩
    · rintro rfl
      omega
  by_cases hp : ∀ r ∈ P, r 0 ≤ p 0
  · refine ⟨Pi.basisFun ℤ (Fin 1), fun F hF hne hdim hpF => ⟨0, ?_⟩⟩
    obtain ⟨⟨c, hc⟩, hFP⟩ := form F hF hne hdim hpF
    simp only [pair1]
    rcases lt_trichotomy c 0 with h | h | h
    · exfalso
      apply hFP
      rw [hc] at hpF ⊢
      ext x
      refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun y hy => ?_⟩⟩
      have h1 := hp x hx
      have h2 := hpF.2 y hy
      nlinarith
    · exfalso
      apply hFP
      rw [hc, h]
      ext x
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun y _ => by simp⟩⟩
    · rw [hc]
      ext x
      exact ⟨fun hx => ⟨hx.1, fun y hy => le_of_mul_le_mul_right (hx.2 y hy) h⟩,
        fun hx => ⟨hx.1, fun y hy => mul_le_mul_of_nonneg_right (hx.2 y hy) h.le⟩⟩
  · refine ⟨(Pi.basisFun ℤ (Fin 1)).map (LinearEquiv.neg ℤ), fun F hF hne hdim hpF => ⟨0, ?_⟩⟩
    obtain ⟨⟨c, hc⟩, hFP⟩ := form F hF hne hdim hpF
    simp only [pair2]
    rcases lt_trichotomy c 0 with h | h | h
    · rw [hc]
      ext x
      refine ⟨fun hx => ⟨hx.1, fun y hy => ?_⟩, fun hx => ⟨hx.1, fun y hy => ?_⟩⟩
      · have := hx.2 y hy
        nlinarith
      · have := hx.2 y hy
        nlinarith
    · exfalso
      apply hFP
      rw [hc, h]
      ext x
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun y _ => by simp⟩⟩
    · exfalso
      apply hp
      rw [hc] at hpF
      exact fun r hr => le_of_mul_le_mul_right (hpF.2 r hr) h

theorem exists_height (z : ℝ) (h : z ^ 2 ≤ 1) : ∃ x : Sph, (x : E3) 2 = z := by
  refine ⟨⟨!₂[Real.sqrt (1 - z ^ 2), 0, z], ?_⟩, rfl⟩
  rw [mem_sph]
  change Real.sqrt (1 - z ^ 2) ^ 2 + (0 : ℝ) ^ 2 + z ^ 2 = 1
  rw [Real.sq_sqrt (by linarith)]
  ring

theorem range_mom : Set.range mom =
    convexHull ℝ (({fun _ => -(4 * Real.pi), fun _ => 4 * Real.pi} : Finset (Lie 1)) :
      Set (Lie 1)) := by
  rw [Finset.coe_pair, convexHull_pair]
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    have hx := (mem_sph x).mp x.2
    have h1 : -1 ≤ (x : E3) 2 := by nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
    have h2 : (x : E3) 2 ≤ 1 := by nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
    refine ⟨(1 - (x : E3) 2) / 2, (1 + (x : E3) 2) / 2, by linarith, by linarith, by ring, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mom]
    ring
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    obtain ⟨x, hx⟩ := exists_height (b - a) (by nlinarith)
    refine ⟨x, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mom, hx]
    ring

theorem toLie_one : toLie (fun _ => 1 : Lattice 1) = fun _ => 1 := by
  funext i
  simp [toLie]

theorem regular_level (ε : ℝ) (h1 : -(4 * Real.pi) < ε) (h2 : ε < 4 * Real.pi) :
    IsRegular S2 (fun x => pairing (rotAction.moment x) (toLie (fun _ => 1))) ε := by
  intro (x : Sph) hx (r : ℝ)
  have hx' : pairing (mom x) (toLie (fun _ => 1)) = ε := hx
  rw [pairing_mom, toLie_one, mul_one] at hx'
  have hpi := Real.pi_pos
  have h3 : (x : E3) 2 < 1 := by
    by_contra h
    push Not at h
    nlinarith
  have h4 : -1 < (x : E3) 2 := by
    by_contra h
    push Not at h
    nlinarith
  have h5 : 0 < 1 - (x : E3) 2 ^ 2 := by nlinarith
  have hS := (mem_sph x).mp x.2
  obtain ⟨v, hv⟩ := iD_surj x (!₂[-((x : E3) 2 * (x : E3) 0), -((x : E3) 2 * (x : E3) 1),
    1 - (x : E3) 2 ^ 2]) (by
      change (x : E3) 0 * -((x : E3) 2 * (x : E3) 0) + (x : E3) 1 * -((x : E3) 2 * (x : E3) 1) +
        (x : E3) 2 * (1 - (x : E3) 2 ^ 2) = 0
      linear_combination (-(x : E3) 2) * hS)
  have hv2 : iD x v 2 = 1 - (x : E3) 2 ^ 2 := by rw [hv]; rfl
  have hne : 4 * Real.pi * (1 - (x : E3) 2 ^ 2) ≠ 0 :=
    mul_ne_zero (by positivity) h5.ne'
  have h6 : 1 - (x : E3) 2 ^ 2 ≠ 0 := h5.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = r / (4 * Real.pi * (1 - (x : E3) 2 ^ 2)) := ⟨_, rfl⟩
  have hA : iD x (c • v) 2 = c * iD x v 2 := by
    rw [map_smul]
    rfl
  refine ⟨c • v, ?_⟩
  refine (mfderiv_pairing (toLie (fun _ => 1)) x (c • v)).trans ?_
  rw [hA, hv2, toLie_one]
  change 4 * Real.pi * 1 * (c * (1 - (x : E3) 2 ^ 2)) = r
  rw [hc]
  first
    | (field_simp; done)
    | (field_simp; ring)

theorem not_free (ε : ℝ) (h1 : -(4 * Real.pi) < ε) (h2 : ε < 4 * Real.pi) :
    ¬ FreeOnLevel rotAction (fun _ => 1) ε := by
  intro h
  have hpi := Real.pi_pos
  have hz : (ε / (4 * Real.pi)) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      linarith
  obtain ⟨x, hx⟩ := exists_height _ hz
  have hlev : pairing (mom x) (toLie (fun _ => 1)) = ε := by
    rw [pairing_mom, toLie_one, hx]
    field_simp
  have hfix : rot ((1 / 2 : ℝ) • toLie (fun _ => 1)) x = x := by
    apply Subtype.ext
    rw [rot_coe, toLie_one]
    have h' : 4 * Real.pi * ((1 / 2 : ℝ) • (fun _ => 1 : Lie 1)) 0 = 2 * Real.pi := by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h']
    apply ext3 <;> simp [R0, R1, R2]
  obtain ⟨m, hm⟩ := h x hlev (1 / 2) hfix
  have hm' : (2 * m : ℝ) = 1 := by rw [hm]; norm_num
  have hm'' : 2 * m = 1 := by exact_mod_cast hm'
  omega

theorem main_aux : ¬ (∀ (n k : ℕ) (M : SymplecticManifold (2 * n))
    (compact : CompactSpace M.Point) (A : HamiltonianAction M k) (ξ : Lattice k)
    (hξ : Primitive ξ)
    (polytope : ∃ s : Finset (Lie k), Set.range A.moment = convexHull ℝ (s : Set (Lie k))),
    ∃ U : Set ℝ, IsOpen U ∧ Dense U ∧
      ∀ ε ∈ U, IsRegular M (fun x => pairing (A.moment x) (toLie ξ)) ε →
        (FreeOnLevel A ξ ε ↔
          SmoothPolytope (upperCut (Set.range A.moment) ξ ε) ∧
          SmoothPolytope (lowerCut (Set.range A.moment) ξ ε))) := by
  intro H
  have hprim : Primitive (fun _ => 1 : Lattice 1) := by
    refine ⟨fun h => one_ne_zero (congrFun h 0), ?_⟩
    intro m η hm h
    have h' : (1 : ℤ) = m * η 0 := congrFun h 0
    have h'' : m ∣ 1 := ⟨η 0, h'⟩
    have := Int.le_of_dvd one_pos h''
    omega
  obtain ⟨U, _, hd, hU⟩ := H 1 1 S2 (inferInstanceAs (CompactSpace Sph)) rotAction (fun _ => 1)
    hprim ⟨_, range_mom⟩
  have hpi := Real.pi_pos
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := hd.inter_open_nonempty (Set.Ioo (-(4 * Real.pi)) (4 * Real.pi))
    isOpen_Ioo ⟨0, by constructor <;> linarith⟩
  exact not_free ε h1 h2 ((hU ε hε (regular_level ε h1 h2)).mpr ⟨smooth_one _, smooth_one _⟩)

end OMA.Sol_S_mo_172158

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172158.main) := OMA.Sol_S_mo_172158.main_aux

#print axioms OMA.disproof
