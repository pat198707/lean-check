import Mathlib

/-!
Source: https://mathoverflow.net/questions/308400
See also the author's formulation at https://math.stackexchange.com/questions/2884130.

The question asks for bounds on the size of one triangulation of `S^n` whose
simplicial maps into a fixed triangulation of `S^m` realize every homotopy
class. We formalize a necessary size bound and its consequence for the number
of classes. If the source has `v` vertices and the target has `w` vertices,
then the set of free homotopy classes of maps `S^n → S^m` is finite and has
at most `w^v` elements. Equivalently, if `w ≥ 2` and there are `q` classes,
the source needs at least `⌈log_w q⌉` vertices, and hence at least that many
nonempty simplices. For a simplex-boundary target, `w = m + 2`. We use free
homotopy to match the question's description in terms of all maps up to homotopy.
-/

namespace OMA.S_mo_308400

open scoped BigOperators

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Sphere (d : ℕ) :=
  ↥(Metric.sphere (0 : Euc (d + 1)) 1)

def sphereMapSetoid (n m : ℕ) : Setoid C(Sphere n, Sphere m) where
  r := ContinuousMap.Homotopic
  iseqv := ContinuousMap.Homotopic.equivalence

def SphereMapClasses (n m : ℕ) := Quotient (sphereMapSetoid n m)

def classOf {n m : ℕ} (f : C(Sphere n, Sphere m)) : SphereMapClasses n m :=
  Quotient.mk (sphereMapSetoid n m) f

variable {a b n m : ℕ}
variable {K : Geometry.SimplicialComplex ℝ (Euc a)}
variable {L : Geometry.SimplicialComplex ℝ (Euc b)}

/-- Regard a vertex of a face as a vertex of the complex. -/
def faceVertex {s : Finset (Euc a)} (hs : s ∈ K.faces)
    {v : Euc a} (hv : v ∈ s) : ↥K.vertices :=
  ⟨v, K.mem_vertices.mpr (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v))⟩

/-- A simplicial vertex map takes the vertices of each face into one target face. -/
def TakesFaces (p : ↥K.vertices → ↥L.vertices) : Prop :=
  ∀ (s : Finset (Euc a)) (hs : s ∈ K.faces),
    ∃ t ∈ L.faces, ∀ (v : Euc a) (hv : v ∈ s), (p (faceVertex hs hv) : Euc b) ∈ t

/-- Via the specified homeomorphisms, the map of spheres sends a convex
combination in a source simplex to the same combination of its vertex images. -/
def Realizes (eK : ↥K.space ≃ₜ Sphere n) (eL : ↥L.space ≃ₜ Sphere m)
    (p : ↥K.vertices → ↥L.vertices) (f : C(Sphere n, Sphere m)) : Prop :=
  ∀ (s : Finset (Euc a)) (hs : s ∈ K.faces) (ι : Type) [Fintype ι]
    (w : ι → ℝ) (z : ι → Euc a) (hz : ∀ i, z i ∈ s)
    (x : ↥K.space), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∑ i, w i • z i) = (x : Euc a) →
      (eL.symm (f (eK x)) : Euc b) = ∑ i, w i • (p (faceVertex hs (hz i)) : Euc b)

theorem main : ∀ (a b n m : ℕ)
    (K : Geometry.SimplicialComplex ℝ (Euc a))
    (L : Geometry.SimplicialComplex ℝ (Euc b))
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (eK : ↥K.space ≃ₜ Sphere n) (eL : ↥L.space ≃ₜ Sphere m)
    (h : ∀ f : C(Sphere n, Sphere m),
      ∃ (p : ↥K.vertices → ↥L.vertices) (g : C(Sphere n, Sphere m)),
        TakesFaces p ∧ Realizes eK eL p g ∧ f.Homotopic g),
    Finite (SphereMapClasses n m) ∧
      Nat.card (SphereMapClasses n m) ≤ Nat.card ↥L.vertices ^ Nat.card ↥K.vertices ∧
      Nat.clog (Nat.card ↥L.vertices) (Nat.card (SphereMapClasses n m)) ≤ Nat.card ↥K.vertices ∧
      Nat.clog (Nat.card ↥L.vertices) (Nat.card (SphereMapClasses n m)) ≤ Nat.card ↥K.faces := by
  sorry

theorem mo308400_det (eK : ↥K.space ≃ₜ Sphere n) (eL : ↥L.space ≃ₜ Sphere m)
    (p : ↥K.vertices → ↥L.vertices) (g1 g2 : C(Sphere n, Sphere m))
    (h1 : Realizes eK eL p g1) (h2 : Realizes eK eL p g2) : g1 = g2 := by
  refine ContinuousMap.ext fun y => ?_
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp (eK.symm y).2
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  have hsum1 : (∑ i : ↥s, w i.1) = 1 := by
    rw [Finset.sum_coe_sort s w]
    exact hw1
  have hsumx : (∑ i : ↥s, w i.1 • i.1) = ((eK.symm y : ↥K.space) : Euc a) := by
    rw [Finset.sum_coe_sort s (fun i => w i • i)]
    exact hwx
  have e1 := h1 s hs (↥s) (fun i => w i.1) (fun i => i.1) (fun i => i.2) (eK.symm y)
    (fun i => hw0 _ i.2) hsum1 hsumx
  have e2 := h2 s hs (↥s) (fun i => w i.1) (fun i => i.1) (fun i => i.2) (eK.symm y)
    (fun i => hw0 _ i.2) hsum1 hsumx
  rw [Homeomorph.apply_symm_apply] at e1 e2
  apply eL.symm.injective
  apply Subtype.ext
  rw [e1, e2]

theorem main_proof : ∀ (a b n m : ℕ)
    (K : Geometry.SimplicialComplex ℝ (Euc a))
    (L : Geometry.SimplicialComplex ℝ (Euc b))
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (eK : ↥K.space ≃ₜ Sphere n) (eL : ↥L.space ≃ₜ Sphere m)
    (h : ∀ f : C(Sphere n, Sphere m),
      ∃ (p : ↥K.vertices → ↥L.vertices) (g : C(Sphere n, Sphere m)),
        TakesFaces p ∧ Realizes eK eL p g ∧ f.Homotopic g),
    Finite (SphereMapClasses n m) ∧
      Nat.card (SphereMapClasses n m) ≤ Nat.card ↥L.vertices ^ Nat.card ↥K.vertices ∧
      Nat.clog (Nat.card ↥L.vertices) (Nat.card (SphereMapClasses n m)) ≤ Nat.card ↥K.vertices ∧
      Nat.clog (Nat.card ↥L.vertices) (Nat.card (SphereMapClasses n m)) ≤ Nat.card ↥K.faces := by
  intro a b n m K L hK hL eK eL h
  have : Finite ↥K.faces := hK.to_subtype
  have : Finite ↥L.faces := hL.to_subtype
  have injK : Function.Injective
      (fun v : ↥K.vertices => (⟨{v.1}, K.mem_vertices.mp v.2⟩ : ↥K.faces)) := by
    intro v w hvw
    apply Subtype.ext
    have := congrArg Subtype.val hvw
    simpa using this
  have injL : Function.Injective
      (fun v : ↥L.vertices => (⟨{v.1}, L.mem_vertices.mp v.2⟩ : ↥L.faces)) := by
    intro v w hvw
    apply Subtype.ext
    have := congrArg Subtype.val hvw
    simpa using this
  have : Finite ↥K.vertices := Finite.of_injective _ injK
  have : Finite ↥L.vertices := Finite.of_injective _ injL
  let φ : SphereMapClasses n m → (↥K.vertices → ↥L.vertices) :=
    fun c => Classical.choose (h (Quotient.out (s := sphereMapSetoid n m) c))
  have hφ : Function.Injective φ := by
    intro c1 c2 hc
    obtain ⟨g1, -, r1, ho1⟩ :=
      Classical.choose_spec (h (Quotient.out (s := sphereMapSetoid n m) c1))
    obtain ⟨g2, -, r2, ho2⟩ :=
      Classical.choose_spec (h (Quotient.out (s := sphereMapSetoid n m) c2))
    have hc' : Classical.choose (h (Quotient.out (s := sphereMapSetoid n m) c1)) =
        Classical.choose (h (Quotient.out (s := sphereMapSetoid n m) c2)) := hc
    rw [hc'] at r1
    have hg := mo308400_det eK eL _ g1 g2 r1 r2
    subst hg
    exact Quotient.out_equiv_out.mp (ho1.trans ho2.symm)
  have : Finite (SphereMapClasses n m) := Finite.of_injective φ hφ
  have hcard : Nat.card (SphereMapClasses n m) ≤
      Nat.card ↥L.vertices ^ Nat.card ↥K.vertices := by
    rw [← Nat.card_fun]
    exact Nat.card_le_card_of_injective φ hφ
  have hclog := Nat.clog_le_of_le_pow hcard
  have hvf : Nat.card ↥K.vertices ≤ Nat.card ↥K.faces := Nat.card_le_card_of_injective _ injK
  exact ⟨inferInstance, hcard, hclog, hclog.trans hvf⟩

#print axioms main_proof

end OMA.S_mo_308400
