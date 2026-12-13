import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The centre of the almost-positive-root subset distribution

Source: Dr. Evil, MathOverflow 319442,
"Significance of half sum of non-simple positive roots".
https://mathoverflow.net/questions/319442/significance-of-half-sum-of-non-simple-positive-roots

The question asks where else the half sum ρ' occurs naturally. Take the
almost positive roots of the cluster complex (all positive roots together
with the negatives of the simple roots), as suggested in Sam Hopkins's
comment. Choose a subset uniformly and add its roots. We characterize
ρ' as the unique centre of symmetry of this distribution, counting each
subset separately even when several subsets have the same sum.

The second characterization gives its Dynkin labels in every type,
generalizing the classical-type examples in spin's comment. The pairing of
2ρ' with a simple coroot is the weighted degree of the corresponding
vertex, with edge weights read down the corresponding Cartan column.
Thus ρ' is dominant and lies on exactly the walls for isolated vertices.

The index sum type tags positive roots on the left and negated simple
roots on the right. The definitions use real weight and coweight spaces.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_319442

open scoped Classical

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N}

noncomputable def positive (b : P.Base) : Finset ι :=
  Finset.univ.filter b.IsPos

noncomputable def rhoPrime (b : P.Base) : M :=
  (2 : ℝ)⁻¹ • ∑ a ∈ positive b \ b.support, P.root a

noncomputable def multiplicity (b : P.Base) (x : M) : ℕ :=
  (((positive b).disjSum b.support).powerset.filter fun s =>
    ∑ a ∈ s, Sum.elim P.root (fun j => -P.root j) a = x).card

theorem main :
    ∀ {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
      [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
      [P.IsCrystallographic] [P.IsReduced] (b : P.Base),
      (∀ c : M, (∀ x, multiplicity b x = multiplicity b (c + c - x)) ↔
        c = rhoPrime b) ∧
      ∀ i ∈ b.support,
        let label := P.coroot' i (rhoPrime b + rhoPrime b)
        label = -∑ j ∈ b.support.erase i, P.pairing j i ∧
        0 ≤ label ∧
        (label = 0 ↔ ∀ j ∈ b.support.erase i, P.pairing j i = 0) := by
  sorry

end OMA.S_mo_319442

open OMA.S_mo_319442
open scoped Classical

namespace OMA.P_mo_319442

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N]

lemma support_sub (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) : b.support ⊆ positive b := by
  intro j hj
  simp only [positive, Finset.mem_filter, Finset.mem_univ, true_and]
  exact RootPairing.Base.isPos_of_mem_support hj

lemma two_rho (P : RootPairing ι ℝ M N) (b : P.Base) :
    rhoPrime b + rhoPrime b = ∑ a ∈ positive b \ b.support, P.root a := by
  rw [rhoPrime, ← add_smul]; norm_num

lemma sum_pos_erase (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {i : ι} (hi : i ∈ b.support) :
    P.coroot' i (∑ a ∈ (positive b).erase i, P.root a) = 0 := by
  have key : ∀ a ∈ (positive b).erase i, P.reflectionPerm i a ∈ (positive b).erase i := by
    intro a ha
    simp only [Finset.mem_erase, positive, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨hai, hapos⟩ := ha
    refine ⟨?_, hapos.reflectionPerm hi hai⟩
    intro h
    have ha' : a = P.reflectionPerm i i := by rw [← h, P.reflectionPerm_self]
    have h1 := RootPairing.Base.height_one_of_mem_support hi
    have h2 := b.height_reflectionPerm_self i
    simp only [RootPairing.indexNeg_neg] at h2
    rw [← ha', h1] at h2
    have h3 : 0 < b.height a := hapos
    omega
  have hperm : ∑ a ∈ (positive b).erase i, P.root (P.reflectionPerm i a)
      = ∑ a ∈ (positive b).erase i, P.root a := by
    refine Finset.sum_nbij' (P.reflectionPerm i) (P.reflectionPerm i) ?_ ?_ ?_ ?_ ?_
    · intro a ha; exact key a ha
    · intro a ha; exact key a ha
    · intro a _; exact P.reflectionPerm_self i a
    · intro a _; exact P.reflectionPerm_self i a
    · intro a _; rfl
  have hfix : P.reflection i (∑ a ∈ (positive b).erase i, P.root a)
      = ∑ a ∈ (positive b).erase i, P.root a := by
    rw [map_sum]
    simp only [← RootPairing.root_reflectionPerm]
    exact hperm
  rw [P.reflection_apply, sub_eq_self] at hfix
  exact (smul_eq_zero.mp hfix).resolve_right (P.ne_zero i)

lemma label_eq (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {i : ι} (hi : i ∈ b.support) :
    P.coroot' i (rhoPrime b + rhoPrime b) = -∑ j ∈ b.support.erase i, P.pairing j i := by
  have hsub := support_sub P b
  have hipos : i ∈ positive b := hsub hi
  rw [two_rho, Finset.sum_sdiff_eq_sub hsub, ← Finset.add_sum_erase _ _ hipos,
    ← Finset.add_sum_erase _ _ hi, map_sub, map_add, map_add, sum_pos_erase P b hi]
  simp only [map_sum, P.root_coroot'_eq_pairing, P.pairing_same]
  ring

lemma total (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base) :
    ∑ a ∈ (positive b).disjSum b.support, Sum.elim P.root (fun j => -P.root j) a
      = rhoPrime b + rhoPrime b := by
  rw [Finset.sum_disjSum, two_rho, Finset.sum_sdiff_eq_sub (support_sub P b)]
  simp [sub_eq_add_neg]

lemma mult_symm (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (x : M) :
    multiplicity b x = multiplicity b (rhoPrime b + rhoPrime b - x) := by
  have hT := total P b
  unfold multiplicity
  apply Finset.card_nbij' (fun s => (positive b).disjSum b.support \ s)
    (fun s => (positive b).disjSum b.support \ s)
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hs ⊢
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.sum_sdiff_eq_sub hs.1, hT, hs.2]
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hs ⊢
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.sum_sdiff_eq_sub hs.1, hT, hs.2]; abel
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hs
    exact Finset.sdiff_sdiff_eq_self hs.1
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hs
    exact Finset.sdiff_sdiff_eq_self hs.1

lemma unique_centre (P : RootPairing ι ℝ M N) [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (c : M) (hc : ∀ x, multiplicity b x = multiplicity b (c + c - x)) :
    c = rhoPrime b := by
  have hshift : ∀ x, multiplicity b x
      = multiplicity b (x + (rhoPrime b + rhoPrime b - (c + c))) := by
    intro x
    rw [hc x, mult_symm P b (c + c - x)]
    congr 1; abel
  have h0 : 0 < multiplicity b 0 := by
    unfold multiplicity
    exact Finset.card_pos.mpr ⟨∅, by simp⟩
  have hpos : ∀ n : ℕ, 0 < multiplicity b (n • (rhoPrime b + rhoPrime b - (c + c))) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [succ_nsmul, ← hshift]; exact ih
  let F : Finset M := ((positive b).disjSum b.support).powerset.image
    (fun s => ∑ a ∈ s, Sum.elim P.root (fun j => -P.root j) a)
  have hmem : ∀ x, 0 < multiplicity b x → x ∈ F := by
    intro x hx
    unfold multiplicity at hx
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hx
    rw [Finset.mem_filter] at hs
    exact Finset.mem_image.mpr ⟨s, hs.1, hs.2⟩
  have ht : rhoPrime b + rhoPrime b - (c + c) = 0 := by
    by_contra hne
    have hinj : Function.Injective
        (fun n : ℕ => (⟨n • (rhoPrime b + rhoPrime b - (c + c)), hmem _ (hpos n)⟩ : F)) := by
      intro n m hnm
      simp only [Subtype.mk.injEq] at hnm
      have h' : ((n : ℝ) - m) • (rhoPrime b + rhoPrime b - (c + c)) = 0 := by
        rw [sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hnm, sub_self]
      rcases smul_eq_zero.mp h' with h | h
      · exact_mod_cast sub_eq_zero.mp h
      · exact absurd h hne
    exact not_injective_infinite_finite _ hinj
  have h2 : (2 : ℝ) • c = (2 : ℝ) • rhoPrime b := by
    rw [two_smul, two_smul]; exact (sub_eq_zero.mp ht).symm
  exact smul_right_injective M two_ne_zero h2

end OMA.P_mo_319442

open OMA.P_mo_319442 in
theorem OMA.solution : type_of% @OMA.S_mo_319442.main := by
  intro ι M N _ _ _ _ _ P _ _ b
  refine ⟨fun c => ⟨unique_centre P b c, ?_⟩, ?_⟩
  · rintro rfl x; exact mult_symm P b x
  · intro i hi
    have hle : ∀ j ∈ b.support.erase i, P.pairing j i ≤ 0 := by
      intro j hj
      rw [Finset.mem_erase] at hj
      rw [← P.algebraMap_pairingIn ℤ]
      have := b.pairingIn_le_zero_of_ne hj.1 hj.2 hi
      simpa using (Int.cast_nonpos (R := ℝ)).mpr this
    dsimp only
    rw [label_eq P b hi]
    refine ⟨rfl, neg_nonneg.mpr (Finset.sum_nonpos hle), ?_⟩
    rw [neg_eq_zero]
    exact Finset.sum_eq_zero_iff_of_nonpos hle

#print axioms OMA.solution
