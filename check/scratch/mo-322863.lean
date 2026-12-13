import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Evolving finite lattices by one-bit mutations

Source: Joseph Van Name, MathOverflow 322863,
https://mathoverflow.net/questions/322863
Credit: @fallen-blossom

Here is a (1+1) evolutionary algorithm for lattices. The chromosome is
the membership bit vector of a family of subsets of a finite set. Lock a
prescribed collection P, including the whole set. Try a bit flip, keeping
it only when fitness increases strictly. In each sweep visit the bits in
a fresh random permutation. More generally, any order covering every bit
works. Fitness is 1/(1+loss). The loss uses only intersections of pairs
in the current family. Prioritize missing intersections by size, breaking
ties with any injective numbering. The largest priority is the loss,
with zero for no missing intersections.

For example, on five points encode subsets as masks with the low bit first.
In one run, with the mask number breaking ties and {3,10,11,29,31}
locked, we started at {2,3,6,8,10,11,22,29,30,31}. Accepted flips were
30 (delete), then 20,9,4,1,0 (insert). Losses were 125,85,74,37,34,1,0.
The result is a 14-element nondistributive lattice. In mask notation,
1 meet (4 join 8) is 1, whereas (1 meet 4) join (1 meet 8) is 0.
The theorem below gives the convergence guarantee for all initial
chromosomes, tie breakers and random draws of the sweeps.

The output order is inclusion. Meets are intersections. A join is found
by taking a smallest-cardinality common upper bound in the output family.
The procedure need not yield the least closure system containing P.
-/

namespace OMA.S_mo_322863

open Finset

abbrev Family (α : Type) := Finset (Finset α)

variable {α : Type} [DecidableEq α] {N : ℕ}

def gaps (F : Family α) : Family α :=
  ((F ×ˢ F).image fun p => p.1 ∩ p.2) \ F

def priority (code : Finset α → Fin N) (x : Finset α) : ℕ :=
  x.card * N + (code x).val + 1

def loss (code : Finset α → Fin N) (F : Family α) : ℕ :=
  (gaps F).sup (priority code)

def flip (F : Family α) (x : Finset α) : Family α :=
  if x ∈ F then F.erase x else insert x F

def step (code : Finset α → Fin N) (P F : Family α) (x : Finset α) : Family α :=
  if x ∈ P then F
  else if loss code (flip F x) < loss code F then flip F x else F

def evolve (code : Finset α → Fin N) (P F : Family α)
    (order : ℕ → List (Finset α)) : ℕ → Family α
  | 0 => F
  | i+1 => (order i).foldl (step code P) (evolve code P F order i)

/-- Explicit lattice laws in the inherited order. -/
def IsOutput (F : Family α) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ∩ b ∈ F ∧
    ∃ c ∈ F, a ⊆ c ∧ b ⊆ c ∧ ∀ d ∈ F, a ⊆ d → b ⊆ d → c ⊆ d

theorem main :
    ∀ (α : Type) [DecidableEq α] [Fintype α] (N : ℕ) (code : Finset α → Fin N),
      Function.Injective code → ∀ P F : Family α, Finset.univ ∈ P → P ⊆ F →
      ((loss code F = 0 ↔ IsOutput F) ∧
       (loss code F ≠ 0 → ∃ x, loss code (step code P F x) < loss code F) ∧
       (∀ order : ℕ → List (Finset α), (∀ i x, x ∈ order i) →
         ∀ n, let G := evolve code P F order n
              P ⊆ G ∧ loss code G ≤ loss code F - n ∧
              (loss code F ≤ n → IsOutput G ∧ ∀ x, step code P G x = G))) := by
  sorry

end OMA.S_mo_322863

open OMA.S_mo_322863

namespace OMA.P_mo_322863

variable {α : Type} [DecidableEq α] {N : ℕ}

lemma priority_lt_of_card_lt (code : Finset α → Fin N) {x y : Finset α}
    (h : x.card < y.card) : priority code x < priority code y := by
  unfold priority
  have hx := (code x).isLt
  have h2 : (x.card + 1) * N ≤ y.card * N := Nat.mul_le_mul_right N h
  rw [add_mul, one_mul] at h2
  linarith

lemma priority_inj (code : Finset α → Fin N) (hc : Function.Injective code) {x y : Finset α}
    (h : priority code x = priority code y) : x = y := by
  rcases lt_trichotomy x.card y.card with h' | h' | h'
  · exact absurd h (priority_lt_of_card_lt code h').ne
  · apply hc; apply Fin.ext; unfold priority at h; rw [h'] at h; linarith
  · exact absurd h (priority_lt_of_card_lt code h').ne'

lemma mem_gaps {F : Family α} {y : Finset α} :
    y ∈ gaps F ↔ (∃ a ∈ F, ∃ b ∈ F, a ∩ b = y) ∧ y ∉ F := by
  unfold gaps
  rw [Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hn⟩
    rw [Finset.mem_product] at hp
    exact ⟨⟨p.1, hp.1, p.2, hp.2, rfl⟩, hn⟩
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hn⟩
    exact ⟨⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, hn⟩

lemma loss_eq_zero_iff (code : Finset α → Fin N) (F : Family α) :
    loss code F = 0 ↔ ∀ a ∈ F, ∀ b ∈ F, a ∩ b ∈ F := by
  unfold loss
  rw [← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]
  constructor
  · intro h a ha b hb
    by_contra hn
    have := h (a ∩ b) (mem_gaps.mpr ⟨⟨a, ha, b, hb, rfl⟩, hn⟩)
    rw [Nat.bot_eq_zero] at this
    exact Nat.add_one_ne_zero _ this
  · intro h y hy
    obtain ⟨⟨a, ha, b, hb, rfl⟩, hn⟩ := mem_gaps.mp hy
    exact absurd (h a ha b hb) hn

lemma isOutput_of [Fintype α] (F : Family α) (hu : Finset.univ ∈ F)
    (h : ∀ a ∈ F, ∀ b ∈ F, a ∩ b ∈ F) : IsOutput F := by
  intro a ha b hb
  refine ⟨h a ha b hb, ?_⟩
  let U := F.filter (fun d => a ⊆ d ∧ b ⊆ d)
  have hU : U.Nonempty := ⟨Finset.univ, by simp [U, hu]⟩
  refine ⟨U.inf' hU id, ?_, ?_, ?_, ?_⟩
  · exact Finset.inf'_mem (F : Set (Finset α)) (fun x hx y hy => h x hx y hy) U hU id
      (fun d hd => (Finset.mem_filter.mp hd).1)
  · exact Finset.le_inf' hU id (fun d hd => (Finset.mem_filter.mp hd).2.1)
  · exact Finset.le_inf' hU id (fun d hd => (Finset.mem_filter.mp hd).2.2)
  · intro d hd had hbd
    exact Finset.inf'_le id (Finset.mem_filter.mpr ⟨hd, had, hbd⟩)

lemma decrease (code : Finset α → Fin N) (hc : Function.Injective code) (P F : Family α)
    (hPF : P ⊆ F) (h : loss code F ≠ 0) :
    ∃ g, g ∉ F ∧ g ∉ P ∧ loss code (step code P F g) < loss code F := by
  have hne : (gaps F).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he; apply h; simp [loss, he]
  obtain ⟨g, hg, hgmax⟩ := Finset.exists_mem_eq_sup _ hne (priority code)
  obtain ⟨-, hgF⟩ := mem_gaps.mp hg
  have hgP : g ∉ P := fun hp => hgF (hPF hp)
  have hlt : loss code (insert g F) < loss code F := by
    unfold loss
    rw [hgmax]
    refine (Finset.sup_lt_iff (show (⊥ : ℕ) < priority code g from Nat.succ_pos _)).mpr ?_
    intro y hy
    obtain ⟨⟨p, hp, q, hq, rfl⟩, hyn⟩ := mem_gaps.mp hy
    rw [Finset.mem_insert] at hp hq hyn
    push_neg at hyn
    rcases hp with rfl | hp
    · apply priority_lt_of_card_lt
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hyn.1⟩)
    · rcases hq with rfl | hq
      · apply priority_lt_of_card_lt
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hyn.1⟩)
      · have hmem : p ∩ q ∈ gaps F := mem_gaps.mpr ⟨⟨p, hp, q, hq, rfl⟩, hyn.2⟩
        have hle : priority code (p ∩ q) ≤ priority code g := hgmax ▸ Finset.le_sup hmem
        refine lt_of_le_of_ne hle ?_
        intro heq; exact hyn.1 (priority_inj code hc heq)
  refine ⟨g, hgF, hgP, ?_⟩
  have hflip : OMA.S_mo_322863.flip F g = insert g F := by
    simp [OMA.S_mo_322863.flip, hgF]
  have hstep : step code P F g = insert g F := by
    unfold step; rw [if_neg hgP, hflip, if_pos hlt]
  rw [hstep]; exact hlt

lemma step_cases (code : Finset α → Fin N) (P F : Family α) (x : Finset α) :
    step code P F x = F ∨ loss code (step code P F x) < loss code F := by
  unfold step
  split_ifs with h1 h2
  · exact Or.inl rfl
  · exact Or.inr h2
  · exact Or.inl rfl

lemma step_sub (code : Finset α → Fin N) (P F : Family α) (hPF : P ⊆ F) (x : Finset α) :
    P ⊆ step code P F x := by
  unfold step
  split_ifs with h1 h2
  · exact hPF
  · unfold OMA.S_mo_322863.flip
    split_ifs with h3
    · intro y hy
      rw [Finset.mem_erase]
      exact ⟨fun h => h1 (by subst h; exact hy), hPF hy⟩
    · exact hPF.trans (Finset.subset_insert _ _)
  · exact hPF

lemma fold_props (code : Finset α → Fin N) (P : Family α) :
    ∀ (l : List (Finset α)) (G : Family α), P ⊆ G →
      P ⊆ l.foldl (step code P) G ∧ loss code (l.foldl (step code P) G) ≤ loss code G := by
  intro l
  induction l with
  | nil => intro G h; exact ⟨h, le_rfl⟩
  | cons x l ih =>
    intro G h
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (step code P G x) (step_sub code P G h x)
    refine ⟨h1, h2.trans ?_⟩
    rcases step_cases code P G x with he | he
    · rw [he]
    · exact he.le

lemma fold_lt (code : Finset α → Fin N) (P : Family α) (g : Finset α) :
    ∀ (l : List (Finset α)) (G : Family α), P ⊆ G → g ∈ l →
      loss code (step code P G g) < loss code G →
      loss code (l.foldl (step code P) G) < loss code G := by
  intro l
  induction l with
  | nil => intro G _ hg; simp at hg
  | cons x l ih =>
    intro G hPG hg hdec
    rw [List.foldl_cons]
    rcases step_cases code P G x with he | he
    · rw [he]
      rcases List.mem_cons.mp hg with hgx | hg'
      · subst hgx; rw [he] at hdec; exact absurd hdec (lt_irrefl _)
      · exact ih G hPG hg' hdec
    · exact lt_of_le_of_lt (fold_props code P l _ (step_sub code P G hPG x)).2 he

lemma evolve_props (code : Finset α → Fin N) (hc : Function.Injective code) (P F : Family α)
    (hPF : P ⊆ F) (order : ℕ → List (Finset α)) (hord : ∀ i x, x ∈ order i) :
    ∀ n, P ⊆ evolve code P F order n ∧ loss code (evolve code P F order n) ≤ loss code F - n := by
  intro n
  induction n with
  | zero => exact ⟨hPF, by show loss code F ≤ loss code F - 0; omega⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hev : evolve code P F order (n + 1)
        = (order n).foldl (step code P) (evolve code P F order n) := rfl
    rw [hev]
    obtain ⟨h3, h4⟩ := fold_props code P (order n) _ h1
    refine ⟨h3, ?_⟩
    by_cases h0 : loss code (evolve code P F order n) = 0
    · rw [h0] at h4; omega
    · obtain ⟨g, -, -, hg⟩ := decrease code hc P _ h1 h0
      have := fold_lt code P g (order n) _ h1 (hord n g) hg
      omega

end OMA.P_mo_322863

open OMA.P_mo_322863 in
theorem OMA.solution : type_of% @OMA.S_mo_322863.main := by
  intro α _ _ N code hc P F hu hPF
  have huF : Finset.univ ∈ F := hPF hu
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; exact isOutput_of F huF ((loss_eq_zero_iff code F).mp h)
    · intro h; exact (loss_eq_zero_iff code F).mpr (fun a ha b hb => (h a ha b hb).1)
  · intro h
    obtain ⟨g, -, -, hg⟩ := decrease code hc P F hPF h
    exact ⟨g, hg⟩
  · intro order hord n
    dsimp only
    obtain ⟨h1, h2⟩ := evolve_props code hc P F hPF order hord n
    refine ⟨h1, h2, ?_⟩
    intro hn
    have h0 : loss code (evolve code P F order n) = 0 := by omega
    refine ⟨isOutput_of _ (h1 hu) ((loss_eq_zero_iff code _).mp h0), ?_⟩
    intro x
    rcases step_cases code P (evolve code P F order n) x with he | he
    · exact he
    · rw [h0] at he; exact absurd he (Nat.not_lt_zero _)

#print axioms OMA.solution
