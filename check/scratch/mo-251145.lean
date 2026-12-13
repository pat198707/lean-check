import Mathlib

/-!
Source: https://mathoverflow.net/questions/251145

The question asks for an argument against requiring injectivity in the definition
of NP-completeness under Karp reductions. We formalize the obstruction in Andreas
Blass's answer (https://mathoverflow.net/a/251147). A singleton language and its
complement are in P, and the complement reduces to the singleton by an ordinary
Karp reduction. No injective map can give such a reduction. If P = NP, both
languages are ordinarily NP-complete. Thus the hypothesis that Karp reductions
between NP-complete languages can always be replaced by injective Karp reductions
implies P ≠ NP.

We use the one-bit word [true] as the fixed singleton word. Polynomial time uses
Mathlib's finite multitape Turing machines. A verifier reads the input and
certificate with a separator between them.
-/

namespace OMA.S_mo_251145

abbrev Word := List Bool
abbrev Language := Set Word

def InP (A : Language) : Prop :=
  ∃ d : Word → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool d) ∧
    ∀ x, x ∈ A ↔ d x = true

/-- Encode the input and certificate over a three-symbol alphabet with a separator. -/
def encodePair (p : Word × Word) : List (Option Bool) :=
  p.1.map some ++ none :: p.2.map some

def InNP (A : Language) : Prop :=
  ∃ (v : Word × Word → Bool) (p : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encodePair Computability.encodeBool v) ∧
    ∀ x, x ∈ A ↔ ∃ w : Word, w.length ≤ p.eval x.length ∧ v (x, w) = true

def Reduces (A B : Language) (f : Word → Word) : Prop :=
  ∀ x, x ∈ A ↔ f x ∈ B

def Karp (A B : Language) : Prop :=
  ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ Reduces A B f

def InjectiveKarp (A B : Language) : Prop :=
  ∃ f : Word → Word,
    Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ Reduces A B f ∧ Function.Injective f

def NPComplete (B : Language) : Prop :=
  InNP B ∧ ∀ A : Language, InNP A → Karp A B

/-- Since P is contained in NP, equality is equivalent to this inclusion. -/
def Collapse : Prop := ∀ A : Language, InNP A → InP A

def oneWord : Language := {[true]}

theorem main :
    InP oneWord ∧ InP oneWordᶜ ∧
    Karp oneWordᶜ oneWord ∧
    (¬ ∃ f : Word → Word, Reduces oneWordᶜ oneWord f ∧ Function.Injective f) ∧
    (Collapse → NPComplete oneWord ∧ NPComplete oneWordᶜ) ∧
    ((∀ A B : Language, NPComplete A → NPComplete B → Karp A B → InjectiveKarp A B) →
      ¬ Collapse) := by
  sorry

section
open Turing

def mo251145_Γ (G : Type) : Bool → Type := fun k => cond k Bool G

def mo251145_stmt (G : Type) (δ : Fin 5 → G → Fin 5) (out : Fin 5 → Bool) :
    TM2.Stmt (mo251145_Γ G) Unit (Fin 5 × Bool) :=
  TM2.Stmt.pop false
    (fun v o => match o with
      | none => (v.1, true)
      | some g => (δ v.1 g, false))
    (TM2.Stmt.branch (fun v => v.2)
      (TM2.Stmt.push true (fun v => out v.1)
        (TM2.Stmt.load (fun _ => ((0 : Fin 5), false)) TM2.Stmt.halt))
      (TM2.Stmt.goto (fun _ => ())))

def mo251145_tm (G : Type) [Fintype G] (δ : Fin 5 → G → Fin 5) (out : Fin 5 → Bool) :
    FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := mo251145_Γ G
  Λ := Unit
  main := ()
  σ := Fin 5 × Bool
  initialState := ((0 : Fin 5), false)
  Γk₀Fin := inferInstanceAs (Fintype G)
  m := fun _ => mo251145_stmt G δ out

def mo251145_cfgAt (G : Type) (s : Fin 5) (l : List G) :
    TM2.Cfg (mo251145_Γ G) Unit (Fin 5 × Bool) :=
  ⟨some (), (s, false), fun k => Bool.rec (motive := fun k => List (mo251145_Γ G k)) l [] k⟩

def mo251145_haltCfg (G : Type) (b : Bool) : TM2.Cfg (mo251145_Γ G) Unit (Fin 5 × Bool) :=
  ⟨none, ((0 : Fin 5), false),
    fun k => Bool.rec (motive := fun k => List (mo251145_Γ G k)) [] [b] k⟩

variable {G : Type} [Fintype G] (δ : Fin 5 → G → Fin 5) (out : Fin 5 → Bool)

theorem mo251145_step_cons (s : Fin 5) (g : G) (l : List G) :
    (mo251145_tm G δ out).step (mo251145_cfgAt G s (g :: l)) =
      some (mo251145_cfgAt G (δ s g) l) := by
  have hstk : Function.update (mo251145_cfgAt G s (g :: l)).stk false l =
      (mo251145_cfgAt G (δ s g) l).stk := by
    funext k; cases k <;> first | rfl | simp [Function.update, mo251145_cfgAt]
  show some (TM2.Cfg.mk (some ()) (δ s g, false)
      (Function.update (mo251145_cfgAt G s (g :: l)).stk false l)) =
    some (TM2.Cfg.mk (some ()) (δ s g, false) (mo251145_cfgAt G (δ s g) l).stk)
  rw [hstk]

theorem mo251145_step_nil (s : Fin 5) :
    (mo251145_tm G δ out).step (mo251145_cfgAt G s []) = some (mo251145_haltCfg G (out s)) := by
  have hstk : Function.update (Function.update (mo251145_cfgAt G s []).stk false []) true
      [out s] = (mo251145_haltCfg G (out s)).stk := by
    funext k; cases k <;> first | rfl | simp [Function.update, mo251145_cfgAt, mo251145_haltCfg]
  show some (TM2.Cfg.mk none ((0 : Fin 5), false)
      (Function.update (Function.update (mo251145_cfgAt G s []).stk false []) true [out s])) =
    some (TM2.Cfg.mk none ((0 : Fin 5), false) (mo251145_haltCfg G (out s)).stk)
  rw [hstk]

theorem mo251145_loop (l : List G) : ∀ s : Fin 5,
    (flip bind (mo251145_tm G δ out).step)^[l.length + 1] (some (mo251145_cfgAt G s l)) =
      some (mo251145_haltCfg G (out (l.foldl δ s))) := by
  induction l with
  | nil => intro s; exact mo251145_step_nil δ out s
  | cons g l ih =>
    intro s
    show (flip bind (mo251145_tm G δ out).step)^[l.length + 1]
      ((mo251145_tm G δ out).step (mo251145_cfgAt G s (g :: l))) = _
    rw [mo251145_step_cons δ out s g l]
    exact ih (δ s g)

theorem mo251145_init (l : List G) :
    initList (mo251145_tm G δ out) (List.map (Equiv.refl G).invFun l) =
      mo251145_cfgAt G 0 l := by
  have e : List.map (Equiv.refl G).invFun l = l := List.map_id l
  rw [e]
  show TM2.Cfg.mk (some ()) ((0 : Fin 5), false) _ =
    TM2.Cfg.mk (some ()) ((0 : Fin 5), false) _
  congr 1
  funext k; cases k <;> rfl

theorem mo251145_halt (b : Bool) :
    haltList (mo251145_tm G δ out) (List.map (Equiv.refl Bool).invFun [b]) =
      mo251145_haltCfg G b := by
  show TM2.Cfg.mk none ((0 : Fin 5), false) _ = TM2.Cfg.mk none ((0 : Fin 5), false) _
  congr 1
  funext k; cases k <;> rfl

noncomputable def mo251145_comp {α β : Type} (ea : α → List G) (eb : β → List Bool) (f : α → β)
    (h : ∀ a, eb (f a) = [out ((ea a).foldl δ 0)]) : TM2ComputableInPolyTime ea eb f where
  tm := mo251145_tm G δ out
  inputAlphabet := Equiv.refl G
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun a :=
    { steps := (ea a).length + 1
      evals_in_steps := by
        rw [h a]
        show (flip bind (mo251145_tm G δ out).step)^[(ea a).length + 1]
            (some (initList (mo251145_tm G δ out) (List.map (Equiv.refl G).invFun (ea a)))) =
          some (haltList (mo251145_tm G δ out)
            (List.map (Equiv.refl Bool).invFun [out ((ea a).foldl δ 0)]))
        rw [mo251145_init δ out, mo251145_halt δ out]
        exact mo251145_loop δ out (ea a) 0
      steps_le_m := by simp }

def mo251145_notEquiv : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

noncomputable def mo251145_neg {d : List Bool → Bool}
    (M : TM2ComputableInPolyTime (id : List Bool → List Bool) Computability.encodeBool d) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id (fun x => [!d x]) where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet.trans mo251145_notEquiv
  time := M.time
  outputsFun a :=
    { steps := (M.outputsFun a).steps
      evals_in_steps := (M.outputsFun a).evals_in_steps.trans (by
        show Option.map (haltList M.tm) (some (List.map M.outputAlphabet.invFun [d a])) =
          Option.map (haltList M.tm) (some (List.map M.outputAlphabet.invFun [!!d a]))
        rw [Bool.not_not])
      steps_le_m := (M.outputsFun a).steps_le_m }

def mo251145_δ1 (s : Fin 5) (b : Bool) : Fin 5 :=
  if s = 0 then (if b then 1 else 2) else if s = 1 then 2 else s

def mo251145_δ2 (s : Fin 5) (o : Option Bool) : Fin 5 :=
  match o with
  | some b => mo251145_δ1 s b
  | none => if s = 1 then 3 else 4

theorem mo251145_abs (l : List Bool) (s : Fin 5) (hs : s ≠ 0 ∧ s ≠ 1) :
    l.foldl mo251145_δ1 s = s := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons]
    have : mo251145_δ1 s b = s := by simp [mo251145_δ1, hs.1, hs.2]
    rw [this]; exact ih

theorem mo251145_fold1 (x : List Bool) : x.foldl mo251145_δ1 0 = 1 ↔ x = [true] := by
  rcases x with _ | ⟨b, l⟩
  · decide
  · cases b
    · rw [List.foldl_cons, mo251145_abs l (mo251145_δ1 0 false) (by decide)]
      exact ⟨fun h => absurd h (by decide), fun h => by simp at h⟩
    · rcases l with _ | ⟨c, l⟩
      · decide
      · have hc : mo251145_δ1 (mo251145_δ1 0 true) c = 2 := by cases c <;> rfl
        rw [List.foldl_cons, List.foldl_cons, hc, mo251145_abs l 2 (by decide)]
        exact ⟨fun h => absurd h (by decide), fun h => by simp at h⟩

theorem mo251145_fold2 (x w : List Bool) :
    (x.map some ++ none :: w.map some).foldl mo251145_δ2 0 = if x = [true] then 3 else 4 := by
  have hmap : ∀ (l : List Bool) (s : Fin 5), (l.map some).foldl mo251145_δ2 s =
      l.foldl mo251145_δ1 s := by
    intro l; induction l with
    | nil => intro s; rfl
    | cons b l ih => intro s; exact ih (mo251145_δ1 s b)
  simp only [List.foldl_append, List.foldl_cons, hmap]
  by_cases hx : x = [true]
  · have h1 : x.foldl mo251145_δ1 0 = 1 := (mo251145_fold1 x).2 hx
    have h3 : mo251145_δ2 1 none = 3 := by decide
    rw [h1, if_pos hx, h3]
    exact mo251145_abs w 3 (by decide)
  · have h1 : x.foldl mo251145_δ1 0 ≠ 1 := fun h => hx ((mo251145_fold1 x).1 h)
    have h4 : mo251145_δ2 (x.foldl mo251145_δ1 0) none = 4 := by
      show (if x.foldl mo251145_δ1 0 = 1 then 3 else 4) = 4
      rw [if_neg h1]
    rw [if_neg hx, h4]
    exact mo251145_abs w 4 (by decide)

end

theorem main_proof :
    InP oneWord ∧ InP oneWordᶜ ∧
    Karp oneWordᶜ oneWord ∧
    (¬ ∃ f : Word → Word, Reduces oneWordᶜ oneWord f ∧ Function.Injective f) ∧
    (Collapse → NPComplete oneWord ∧ NPComplete oneWordᶜ) ∧
    ((∀ A B : Language, NPComplete A → NPComplete B → Karp A B → InjectiveKarp A B) →
      ¬ Collapse) := by
  have hP1 : InP oneWord :=
    ⟨_, ⟨mo251145_comp mo251145_δ1 (fun s => decide (s = 1)) id Computability.encodeBool
      (fun x : Word => decide (x = [true])) (fun a => by
        show [decide (a = [true])] = [decide (a.foldl mo251145_δ1 0 = 1)]
        simp only [mo251145_fold1])⟩, fun x => by simp [oneWord]⟩
  have hP2 : InP oneWordᶜ :=
    ⟨_, ⟨mo251145_comp mo251145_δ1 (fun s => decide (s ≠ 1)) id Computability.encodeBool
      (fun x : Word => decide (x ≠ [true])) (fun a => by
        show [decide (a ≠ [true])] = [decide (a.foldl mo251145_δ1 0 ≠ 1)]
        simp only [ne_eq, mo251145_fold1])⟩, fun x => by simp [oneWord]⟩
  have hK : Karp oneWordᶜ oneWord :=
    ⟨fun x => [decide (x ≠ [true])],
      ⟨mo251145_comp mo251145_δ1 (fun s => decide (s ≠ 1)) id id
        (fun x : Word => [decide (x ≠ [true])]) (fun a => by
          show [decide (a ≠ [true])] = [decide (a.foldl mo251145_δ1 0 ≠ 1)]
          simp only [ne_eq, mo251145_fold1])⟩, fun x => by simp [oneWord]⟩
  have hNI : ¬ ∃ f : Word → Word, Reduces oneWordᶜ oneWord f ∧ Function.Injective f := by
    rintro ⟨f, hf, hinj⟩
    have h1 : f [] = [true] := by
      have := (hf []).1 (by simp [oneWord])
      simpa [oneWord] using this
    have h2 : f [false] = [true] := by
      have := (hf [false]).1 (by simp [oneWord])
      simpa [oneWord] using this
    exact absurd (hinj (h1.trans h2.symm)) (by simp)
  have hNP1 : InNP oneWord :=
    ⟨fun p => decide (p.1 = [true]), 0,
      ⟨mo251145_comp mo251145_δ2 (fun s => decide (s = 3)) encodePair Computability.encodeBool
        (fun p : Word × Word => decide (p.1 = [true])) (fun p => by
          obtain ⟨x, w⟩ := p
          show [decide (x = [true])] =
            [decide ((x.map some ++ none :: w.map some).foldl mo251145_δ2 0 = 3)]
          rw [mo251145_fold2]
          split_ifs with hx <;> simp [hx])⟩,
      fun x => ⟨fun hx => ⟨[], by simp, by simpa [oneWord] using hx⟩,
        fun ⟨w, _, hw⟩ => by simpa [oneWord] using hw⟩⟩
  have hNP2 : InNP oneWordᶜ :=
    ⟨fun p => decide (p.1 ≠ [true]), 0,
      ⟨mo251145_comp mo251145_δ2 (fun s => decide (s = 4)) encodePair Computability.encodeBool
        (fun p : Word × Word => decide (p.1 ≠ [true])) (fun p => by
          obtain ⟨x, w⟩ := p
          show [decide (x ≠ [true])] =
            [decide ((x.map some ++ none :: w.map some).foldl mo251145_δ2 0 = 4)]
          rw [mo251145_fold2]
          split_ifs with hx <;> simp [hx])⟩,
      fun x => ⟨fun hx => ⟨[], by simp, by simpa [oneWord] using hx⟩,
        fun ⟨w, _, hw⟩ => by simpa [oneWord] using hw⟩⟩
  have hcol : Collapse → NPComplete oneWord ∧ NPComplete oneWordᶜ := by
    intro hc
    refine ⟨⟨hNP1, fun A hA => ?_⟩, ⟨hNP2, fun A hA => ?_⟩⟩
    · obtain ⟨d, ⟨M⟩, hd⟩ := hc A hA
      exact ⟨fun x => [d x], ⟨⟨M.toTM2ComputableAux, M.time, M.outputsFun⟩⟩,
        fun x => by simp [oneWord, hd]⟩
    · obtain ⟨d, ⟨M⟩, hd⟩ := hc A hA
      exact ⟨fun x => [!d x], ⟨mo251145_neg M⟩, fun x => by simp [oneWord, hd]⟩
  have hlast : (∀ A B : Language, NPComplete A → NPComplete B → Karp A B →
      InjectiveKarp A B) → ¬ Collapse := by
    intro H hc
    obtain ⟨h1, h2⟩ := hcol hc
    obtain ⟨f, _, hr, hinj⟩ := H _ _ h2 h1 hK
    exact hNI ⟨f, hr, hinj⟩
  exact ⟨hP1, hP2, hK, hNI, hcol, hlast⟩

#print axioms main_proof

end OMA.S_mo_251145
