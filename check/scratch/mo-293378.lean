import Mathlib.Tactic
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Nat.Find

/-!
# A block and independent-set test for potential countable colorability

Source: Otto, MathOverflow 293378
https://mathoverflow.net/questions/293378/combinatorial-characterizations-of-potentially-countably-chromatic-graphs

The test uses only sets, inclusions, ordinary functions, and independent
sets of the given graph. A block is a nonempty subset of an auxiliary set.
Intersecting blocks must contain a common subblock.
For each point of the auxiliary set give a sequence of independent sets, possibly
overlapping. Every vertex must occur uniformly in one column throughout
some subblock of each block. There is also a graph-independent test on
the block family. For any matrix with points as rows and I as columns,
if each symbol from K occurs on a constant column of a subblock of every
block below a given block, then I must already map onto K.

We use the usual ground-model decision presentation of forcing for names
of functions between ground sets. A stronger condition is smaller.
A decision persists, is single valued and can be made densely at each
input. Such data give the name whose graph consists of the indicated
pairs with the indicated conditions. Conversely use the decisions of a
name. Onto below p means that each target is hit densely below p.
Preserving cardinals is exactly not adding a surjection between ground
sets of strictly increasing cardinalities below any condition (in ZFC).
See T. Jech, Set Theory, 3rd millennium ed., ch. 14, on the forcing
theorem and names, or A. Karagila, Forcing, lecture notes,
https://karagila.org/files/Forcing-2023.pdf.

The Lean statement uses these decision semantics directly. It does
not formalize the metatheorem constructing generic extensions. All ground
sets and posets range over the same arbitrary universe. The criterion is
existential, with no definability or small size requirement on the blocks.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_293378

universe u v w

structure Decisions (P : Type u) [PartialOrder P] (I : Type v) (K : Type w)
    (D : P → I → K → Prop) : Prop where
  persists : ∀ {p q i k}, q ≤ p → D p i k → D q i k
  unique : ∀ {p i k l}, D p i k → D p i l → k = l
  dense : ∀ p i, ∃ q ≤ p, ∃ k, D q i k

def Preserves (P : Type u) [PartialOrder P] : Prop :=
  ∀ (I K : Type u) [Nonempty K] (D : P → I → K → Prop), Decisions P I K D →
  ∀ p : P, (∀ q ≤ p, ∀ k, ∃ r ≤ q, ∃ i, D r i k) → ∃ g : I → K, Function.Surjective g

def Potential {V : Type u} (E : V → V → Prop) : Prop :=
  ∃ (P : Type u) (_ : PartialOrder P), Nonempty P ∧ Preserves P ∧
    ∃ D : P → V → ℕ → Prop, Decisions P V ℕ D ∧
      ∀ p v w n, E v w → D p v n → D p w n → False

def MatrixTest {X : Type u} (B : Set (Set X)) : Prop :=
  ∀ (I K : Type u) [Nonempty K] (f : X → I → K) (b : Set X), b ∈ B →
    (∀ c ∈ B, c ⊆ b → ∀ k, ∃ d ∈ B, d ⊆ c ∧ ∃ i, ∀ x ∈ d, f x i = k) →
      ∃ g : I → K, Function.Surjective g

def BlockTest {V : Type u} (E : V → V → Prop) : Prop :=
  ∃ (X : Type u) (B : Set (Set X)), B.Nonempty ∧ (∀ b ∈ B, b.Nonempty) ∧
    (∀ b ∈ B, ∀ c ∈ B, (b ∩ c).Nonempty → ∃ d ∈ B, d ⊆ b ∧ d ⊆ c) ∧
    MatrixTest B ∧ ∃ A : X → ℕ → Set V,
      (∀ x n v w, E v w → v ∈ A x n → w ∈ A x n → False) ∧
      (∀ b ∈ B, ∀ v, ∃ c ∈ B, c ⊆ b ∧ ∃ n, ∀ x ∈ c, v ∈ A x n)

theorem main : ∀ (V : Type u) (E : V → V → Prop), Potential E ↔ BlockTest E := by
  sorry

end OMA.S_mo_293378
open OMA.S_mo_293378

universe u

theorem mo293378_surj {I K : Type u} [Nonempty K] (g' : Option I → Option K)
    (hg : Function.Surjective g') : ∃ g : I → K, Function.Surjective g := by
  classical
  obtain ⟨k0⟩ := ‹Nonempty K›
  refine ⟨fun i => match g' (some i) with | some k => k | none => (g' none).getD k0, ?_⟩
  intro k
  obtain ⟨o, ho⟩ := hg (some k)
  cases o with
  | some i => exact ⟨i, by simp [ho]⟩
  | none =>
    obtain ⟨o', ho'⟩ := hg none
    cases o' with
    | none => rw [ho] at ho'; exact absurd ho' (by simp)
    | some i => exact ⟨i, by simp [ho', ho]⟩

theorem mo293378_fwd {V : Type u} (E : V → V → Prop) (h : Potential E) : BlockTest E := by
  classical
  obtain ⟨P, _, ⟨p0⟩, hpres, D, hD, hcol⟩ := h
  refine ⟨P, Set.range fun p : P => Set.Iic p, ⟨_, p0, rfl⟩, ?_, ?_, ?_,
    fun x n => {v | D x v n}, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨p, le_refl p⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ ⟨x, hxp, hxq⟩
    exact ⟨Set.Iic x, ⟨x, rfl⟩, Set.Iic_subset_Iic.2 hxp, Set.Iic_subset_Iic.2 hxq⟩
  · intro I K _ f b hb hyp
    obtain ⟨p, rfl⟩ := hb
    let D' : P → Option I → Option K → Prop := fun x o k' =>
      match o, k' with
      | none, k' => k' = none
      | some i, some k => ∀ y ≤ x, f y i = k
      | some i, none => ∀ y ≤ x, ∀ k, ¬ ∀ z ≤ y, f z i = k
    have hD' : Decisions P (Option I) (Option K) D' := by
      refine ⟨?_, ?_, ?_⟩
      · intro p q o k' hqp h
        rcases o with _ | i <;> rcases k' with _ | k
        · exact h
        · exact h
        · exact fun y hy => h y (hy.trans hqp)
        · exact fun y hy => h y (hy.trans hqp)
      · intro p o k l hk hl
        rcases o with _ | i
        · have hk' : k = none := hk
          have hl' : l = none := hl
          rw [hk', hl']
        · rcases k with _ | k <;> rcases l with _ | l
          · rfl
          · exact absurd (fun z hz => hl z hz) (hk p le_rfl l)
          · exact absurd (fun z hz => hk z hz) (hl p le_rfl k)
          · have e1 : f p i = k := hk p le_rfl
            have e2 : f p i = l := hl p le_rfl
            rw [← e1, ← e2]
      · intro p o
        rcases o with _ | i
        · exact ⟨p, le_rfl, none, rfl⟩
        · by_cases hc : ∃ y ≤ p, ∃ k, ∀ z ≤ y, f z i = k
          · obtain ⟨y, hy, k, hk⟩ := hc
            exact ⟨y, hy, some k, hk⟩
          · push_neg at hc
            refine ⟨p, le_rfl, none, ?_⟩
            intro y hy k hall
            obtain ⟨z, hz, hne⟩ := hc y hy k
            exact hne (hall z hz)
    obtain ⟨g', hg'⟩ := hpres (Option I) (Option K) D' hD' p (by
      intro q hq k'
      rcases k' with _ | k
      · exact ⟨q, le_rfl, none, rfl⟩
      · obtain ⟨d, ⟨r, rfl⟩, hdq, i, hi⟩ :=
          hyp (Set.Iic q) ⟨q, rfl⟩ (Set.Iic_subset_Iic.2 hq) k
        exact ⟨r, Set.Iic_subset_Iic.1 hdq, some i, fun y hy => hi y hy⟩)
    exact mo293378_surj g' hg'
  · intro x n v w hvw hv hw
    exact hcol x v w n hvw hv hw
  · rintro _ ⟨p, rfl⟩ v
    obtain ⟨q, hq, n, hn⟩ := hD.dense p v
    exact ⟨Set.Iic q, ⟨q, rfl⟩, Set.Iic_subset_Iic.2 hq, n, fun x hx => hD.persists hx hn⟩

theorem mo293378_bwd {V : Type u} (E : V → V → Prop) (h : BlockTest E) : Potential E := by
  classical
  obtain ⟨X, B, ⟨b0, hb0⟩, hne, hdir, hmat, A, hind, hcov⟩ := h
  refine ⟨↥B, inferInstance, ⟨⟨b0, hb0⟩⟩, ?_,
    fun b v n => (∀ x ∈ (b : Set X), v ∈ A x n) ∧
      ∀ m < n, ¬ ∃ d ∈ B, d ⊆ (b : Set X) ∧ ∀ x ∈ d, v ∈ A x m, ?_, ?_⟩
  · intro I K _ D hD p hyp
    obtain ⟨k0⟩ := ‹Nonempty K›
    let f : X → I → K := fun x i =>
      if h : ∃ (d : ↥B) (k : K), x ∈ (d : Set X) ∧ D d i k then
        Classical.choose (Classical.choose_spec h) else k0
    have hf : ∀ (d : ↥B) i k, D d i k → ∀ x ∈ (d : Set X), f x i = k := by
      intro d i k hdk x hx
      have h : ∃ (d : ↥B) (k : K), x ∈ (d : Set X) ∧ D d i k := ⟨d, k, hx, hdk⟩
      simp only [f]
      rw [dif_pos h]
      obtain ⟨hx', hD'⟩ := Classical.choose_spec (Classical.choose_spec h)
      obtain ⟨e, he, hed, hed'⟩ := hdir d d.2 _ (Classical.choose h).2 ⟨x, hx, hx'⟩
      have h1 := hD.persists (q := ⟨e, he⟩) hed hdk
      have h2 := hD.persists (q := ⟨e, he⟩) hed' hD'
      exact hD.unique h2 h1
    exact hmat I K f p p.2 (fun c hc hcp k => by
      obtain ⟨r, hr, i, hri⟩ := hyp ⟨c, hc⟩ hcp k
      exact ⟨r, r.2, hr, i, hf r i k hri⟩)
  · refine ⟨?_, ?_, ?_⟩
    · intro b c v n hcb h
      obtain ⟨h1, h2⟩ := h
      refine ⟨fun x hx => h1 x (hcb hx), fun m hm hex => ?_⟩
      obtain ⟨d, hd, hdc, hdv⟩ := hex
      exact h2 m hm ⟨d, hd, hdc.trans hcb, hdv⟩
    · intro b v n l hn hl
      obtain ⟨hn1, hn2⟩ := hn
      obtain ⟨hl1, hl2⟩ := hl
      rcases lt_trichotomy n l with h | h | h
      · exact absurd ⟨b, b.2, subset_rfl, hn1⟩ (hl2 n h)
      · exact h
      · exact absurd ⟨b, b.2, subset_rfl, hl1⟩ (hn2 l h)
    · intro b v
      have hex : ∃ m, ∃ d ∈ B, d ⊆ (b : Set X) ∧ ∀ x ∈ d, v ∈ A x m := by
        obtain ⟨c, hc, hcb, n, hn⟩ := hcov b b.2 v
        exact ⟨n, c, hc, hcb, hn⟩
      obtain ⟨d, hd, hdb, hdv⟩ := Nat.find_spec hex
      refine ⟨⟨d, hd⟩, hdb, Nat.find hex, hdv, fun m hm hm' => ?_⟩
      obtain ⟨d', hd', hd'd, hd'v⟩ := hm'
      exact Nat.find_min hex hm ⟨d', hd', hd'd.trans hdb, hd'v⟩
  · intro b v w n hvw hv hw
    obtain ⟨x, hx⟩ := hne b b.2
    exact hind x n v w hvw (hv.1 x hx) (hw.1 x hx)

theorem OMA.solution : type_of% @OMA.S_mo_293378.main := by
  intro V E
  exact ⟨mo293378_fwd E, mo293378_bwd E⟩

#print axioms OMA.solution
