import OMAStatements.S_mo_308400
import Mathlib.Tactic

-- Problem: mo-308400: Vertex bound for simplicial realizations of all homotopy classes of maps S^n -> S^m.
-- Upstream: formal-conjectures statements/mo-308400.lean:0 (declaration OMA.S_mo_308400.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Idea: every point of K.space is a convex combination of the vertices of one face, so a map that
-- realizes a vertex map p is determined by p. Choosing a vertex map per class is then injective,
-- giving at most w^v classes; clog follows from clog_le_of_le_pow, and v <= #faces via v -> {v}.
open OMA.S_mo_308400

section
variable {a b n m : ℕ}
variable {K : Geometry.SimplicialComplex ℝ (Euc a)}
variable {L : Geometry.SimplicialComplex ℝ (Euc b)}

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

end

theorem OMA.solution : type_of% @OMA.S_mo_308400.main := by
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

