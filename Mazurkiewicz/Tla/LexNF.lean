import Mazurkiewicz.Tla.Reference
import Mathlib.Data.Prod.Lex
import Mathlib.Data.List.Permutation

/-!
# An exploration without repetition

`tla-popl`, Section 7.2: the least linear extension (Definition 7.3), Lemma
7.4 (2), the exploration by least linear extensions (Definition 7.5) and
Theorem 7.6.

The first part is more general than the text. A *selector* `top` gives, for
every non-empty graph with (C1), one of its events without successor. A run
is a `TopRun` if every append adds the event that `top` selects in the new
graph. For every selector, every consistent graph is the graph of exactly one
`TopRun` (`topRun_existsUnique`); so the appends of this kind visit every
consistent graph once.

The second part gives the selector of the text: the last event of the least
linear extension `lex G`, for the order of the events by token and index
(`lexTop`, `isTop_lexTop`). `lex G` is defined as the least linear extension;
`Wf.isLex_iff_greedy` proves that the least linear extension is the result of
the greedy construction of Definition 7.3 (Lemma 7.4 (1)), and `IsLex.head`
is its first step.
Lemma 7.4 (2) is `IsLex.dropLast`, and the events of the
unique run are appended in the order `lex G` (`lexNF_order`).

The last claims of Theorem 7.6 are `topRun_reach_iff`, `topRun_finite` and
`topRun_sem`.
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

/-! ### Selectors -/

/-- A selector of a last event: for a non-empty graph with (C1), an event
without successor. -/
def IsTop (top : Graph C V T → Option (TEv C V T)) : Prop :=
  ∀ G : Graph C V T, G.Wf → Maz.Acyclic G.base → G.E.Nonempty →
    ∃ e, top G = some e ∧ e ∈ G.E ∧ ∀ y, ¬ G.base e y

/-- The runs from `s` in which every append adds the event that `top` selects
in the new graph (Definition 7.5, for a selector). -/
inductive TopRun (M : System C V T) (top : Graph C V T → Option (TEv C V T)) (s : State C V) :
    List (Action C V T) → Prop
  | nil : TopRun M top s []
  | snoc {σ : List (Action C V T)} {a : Action C V T} :
      TopRun M top s σ → M.IsAct (after s σ) a →
      top (gr s (σ ++ [a])) = some ((gr s σ).newEv a) → TopRun M top s (σ ++ [a])

theorem TopRun.isRun {M : System C V T} {top : Graph C V T → Option (TEv C V T)}
    {s : State C V} {σ : List (Action C V T)} (h : TopRun M top s σ) : M.IsRun s σ := by
  induction h with
  | nil => trivial
  | snoc _ ha _ ih => exact System.isRun_append.mpr ⟨ih, ha, trivial⟩

namespace Graph

variable {G : Graph C V T}

/-- An execution graph without events is the initial graph. -/
theorem Wf.eq_initial (hW : G.Wf) (h : G.E = ∅) : G = Graph.initial G.s0 := by
  classical
  have h1 := hW.restrict_self
  rw [h, restrict_empty] at h1
  exact h1.symm

open Classical in
/-- Removing the new event of an append gives the old graph. -/
theorem Wf.app_restrict_erase (hW : G.Wf) (a : Action C V T) :
    (G.app a).restrict ((G.app a).E.erase (G.newEv a)) = G := by
  have h : (G.app a).E.erase (G.newEv a) = G.E := by
    change (insert (G.newEv a) G.E).erase (G.newEv a) = G.E
    exact Finset.erase_insert (hW.newEv_notMem a)
  rw [h]
  exact (hW.restrict_app_self a).1

end Graph

/-- Every consistent graph is the graph of a `TopRun`. -/
theorem topRun_exists {M : System C V T} {top : Graph C V T → Option (TEv C V T)}
    (htop : IsTop top) :
    ∀ (n : ℕ) (G : Graph C V T), G.Valid M → G.E.card = n →
      ∃ σ, TopRun M top G.s0 σ ∧ gr G.s0 σ = G := by
  classical
  intro n
  induction n with
  | zero =>
    intro G hG hc
    refine ⟨[], TopRun.nil, ?_⟩
    rw [gr_nil]
    exact (hG.wf.eq_initial (Finset.card_eq_zero.mp hc)).symm
  | succ n ih =>
    intro G hG hc
    have hne : G.E.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, het, heE, hmax⟩ := htop G hG.wf hG.cons.c1 hne
    have hD : G.IsDown (G.E.erase e) :=
      ⟨Finset.erase_subset _ _, fun y z hyz _ =>
        Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun h => hmax z (by rw [← h]; exact hyz), (hG.wf.base_mem hyz).1⟩)⟩
    have heD : e ∉ G.E.erase e := Finset.notMem_erase e G.E
    have hmin : ∀ y, G.base y e → y ∈ G.E.erase e := fun y hy =>
      Finset.mem_erase.mpr
        ⟨fun h => hG.cons.c1.irrefl e (by rw [h] at hy; exact hy), (hG.wf.base_mem hy).1⟩
    have hcard : (G.restrict (G.E.erase e)).E.card = n := by
      change (G.E.erase e).card = n
      rw [Finset.card_erase_of_mem heE]
      omega
    obtain ⟨σ, hσ, hgr⟩ := ih (G.restrict (G.E.erase e)) (hG.restrict hD) hcard
    have hgr' : gr G.s0 σ = G.restrict (G.E.erase e) := hgr
    have hσ' : TopRun M top G.s0 σ := hσ
    have hact := Graph.isAct_restrict hG hD heE heD hmin
    have happ := Graph.restrict_app hG.wf hD heE heD hmin
    rw [Finset.insert_erase heE, hG.wf.restrict_self] at happ
    have hnew := Graph.restrict_newEv hG.wf hD heE heD hmin
    refine ⟨σ ++ [e.act], TopRun.snoc hσ' ?_ ?_, ?_⟩
    · rw [← gr_final, hgr']
      exact hact
    · rw [gr_append_singleton, hgr', happ, hnew]
      exact het
    · rw [gr_append_singleton, hgr', happ]

/-- Two `TopRun`s with the same graph are equal. -/
theorem topRun_unique {M : System C V T} {top : Graph C V T → Option (TEv C V T)}
    {s : State C V} {σ : List (Action C V T)} (h : TopRun M top s σ) :
    ∀ {σ' : List (Action C V T)}, TopRun M top s σ' → gr s σ = gr s σ' → σ = σ' := by
  classical
  induction h with
  | nil =>
    intro σ' h' hgr
    cases h' with
    | nil => rfl
    | @snoc σ₁ a₁ _ _ _ =>
      exfalso
      have hmem : (gr s σ₁).newEv a₁ ∈ (gr s (σ₁ ++ [a₁])).E := by
        rw [gr_append_singleton]
        exact Graph.mem_app_E.mpr (Or.inl rfl)
      rw [← hgr] at hmem
      simp [Graph.initial] at hmem
  | @snoc σ a hσ _ htop ih =>
    intro σ' h' hgr
    cases h' with
    | nil =>
      exfalso
      have hmem : (gr s σ).newEv a ∈ (gr s (σ ++ [a])).E := by
        rw [gr_append_singleton]
        exact Graph.mem_app_E.mpr (Or.inl rfl)
      rw [hgr] at hmem
      simp [Graph.initial] at hmem
    | @snoc σ₁ a₁ hσ₁ _ htop₁ =>
      have hnewEq : (gr s σ).newEv a = (gr s σ₁).newEv a₁ := by
        rw [hgr, htop₁] at htop
        exact (Option.some.inj htop).symm
      have ha : a = a₁ := by
        have := congrArg TEv.act hnewEq
        simpa using this
      have h1 := (gr_wf s σ).app_restrict_erase a
      have h2 := (gr_wf s σ₁).app_restrict_erase a₁
      rw [← gr_append_singleton] at h1 h2
      rw [hgr, hnewEq] at h1
      have hEq : gr s σ = gr s σ₁ := h1.symm.trans h2
      rw [ih hσ₁ hEq, ha]

/-- Theorem 7.6, first claim, for a selector: every consistent graph is the
graph of exactly one `TopRun` from its initial state. -/
theorem topRun_existsUnique {M : System C V T} {top : Graph C V T → Option (TEv C V T)}
    (htop : IsTop top) {G : Graph C V T} (hG : G.Valid M) :
    ∃! σ, TopRun M top G.s0 σ ∧ gr G.s0 σ = G := by
  obtain ⟨σ, hσ, hgr⟩ := topRun_exists htop _ G hG rfl
  exact ⟨σ, ⟨hσ, hgr⟩, fun σ' h => (topRun_unique hσ h.1 (hgr.trans h.2.symm)).symm⟩

/-- Theorem 7.6: the graphs reached are the consistent graphs with an initial
state of the system. -/
theorem topRun_reach_iff {M : System C V T} {top : Graph C V T → Option (TEv C V T)}
    (htop : IsTop top) {G : Graph C V T} :
    (∃ s₀ ∈ M.init, ∃ σ, TopRun M top s₀ σ ∧ gr s₀ σ = G) ↔ G.Valid M ∧ G.s0 ∈ M.init := by
  constructor
  · rintro ⟨s₀, hs, σ, hσ, rfl⟩
    exact ⟨gr_valid hσ.isRun, by rw [gr_s0]; exact hs⟩
  · rintro ⟨hG, hs⟩
    obtain ⟨σ, hσ, hgr⟩ := topRun_exists htop _ G hG rfl
    exact ⟨G.s0, hs, σ, hσ, hgr⟩

/-- Theorem 7.6: in a bounded and finitely branching system the graphs reached
are finitely many. -/
theorem topRun_finite {M : System C V T} {top : Graph C V T → Option (TEv C V T)}
    (hb : M.Bounded) (hf : M.FinBranching) :
    {G : Graph C V T | ∃ s₀ ∈ M.init, ∃ σ, TopRun M top s₀ σ ∧ gr s₀ σ = G}.Finite := by
  refine (System.finite_valid hb hf).subset ?_
  rintro G ⟨s₀, hs, σ, hσ, rfl⟩
  exact ⟨gr_valid hσ.isRun, by rw [gr_s0]; exact hs⟩

/-- Theorem 7.6: the complete graphs among the reached ones are the graphs of
the semantics (sound and complete); by `topRun_unique` each is reached once
(optimal). -/
theorem topRun_sem {M : System C V T} {top : Graph C V T → Option (TEv C V T)}
    (htop : IsTop top) {G : Graph C V T} :
    G ∈ M.sem ↔ (∃ s₀ ∈ M.init, ∃ σ, TopRun M top s₀ σ ∧ gr s₀ σ = G) ∧ G.Complete M := by
  rw [topRun_reach_iff htop]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

/-! ### The least linear extension -/

/-- If `u` is lexicographically before `v` and they have the same length, a
common suffix keeps this. -/
theorem lex_append_of_length_eq {α : Type*} {r : α → α → Prop} {u v : List α}
    (h : List.Lex r u v) (hl : u.length = v.length) (w : List α) :
    List.Lex r (u ++ w) (v ++ w) := by
  induction h with
  | nil => simp at hl
  | cons _ ih => exact List.Lex.cons (ih (by simpa using hl))
  | rel h => exact List.Lex.rel h

/-- If the image of `u` is lexicographically before the image of `v` and they
have the same length, they differ first at a position where the image of the
element of `u` is smaller. -/
theorem lex_map_split {α β : Type*} {f : α → β} {r : β → β → Prop} :
    ∀ {u v : List α}, List.Lex r (u.map f) (v.map f) → u.length = v.length →
      ∃ P₁ P₂ a b Q₁ Q₂, u = P₁ ++ a :: Q₁ ∧ v = P₂ ++ b :: Q₂ ∧
        P₁.map f = P₂.map f ∧ r (f a) (f b) := by
  intro u
  induction u with
  | nil =>
    intro v h hl
    cases v with
    | nil =>
      rw [List.map_nil] at h
      cases h
    | cons b v => simp at hl
  | cons a u ih =>
    intro v h hl
    cases v with
    | nil => simp at hl
    | cons b v =>
      rw [List.map_cons, List.map_cons, List.cons_lex_cons_iff] at h
      rcases h with h | ⟨hab, h⟩
      · exact ⟨[], [], a, b, u, v, rfl, rfl, rfl, h⟩
      · obtain ⟨P₁, P₂, a', b', Q₁, Q₂, rfl, rfl, hP, hr⟩ := ih h (by simpa using hl)
        exact ⟨a :: P₁, b :: P₂, a', b', Q₁, Q₂, rfl, rfl,
          by rw [List.map_cons, List.map_cons, hab, hP], hr⟩

section Lex

variable [LinearOrder T]

/-- The key of an event: its token, then its index. The order of the keys is
the order `⊲` of the text on token events. -/
def TEv.key (e : TEv C V T) : T ×ₗ ℕ := toLex (e.tok, e.idx)

/-- `L` is lexicographically before `L'`, by the keys of the events. -/
def KeyLt (L L' : List (TEv C V T)) : Prop :=
  List.Lex (· < ·) (L.map TEv.key) (L'.map TEv.key)

namespace Graph

variable {G : Graph C V T}

omit [LinearOrder T] in
theorem Wf.key_inj (hW : G.Wf) {e e' : TEv C V T} (he : e ∈ G.E) (he' : e' ∈ G.E)
    (h : e.key = e'.key) : e = e' := by
  have h' : (e.tok, e.idx) = (e'.tok, e'.idx) := toLex_inj.mp h
  exact hW.idx_inj e he e' he' (congrArg Prod.fst h') (congrArg Prod.snd h')

omit [LinearOrder T] in
theorem Wf.map_key_inj (hW : G.Wf) :
    ∀ {L L' : List (TEv C V T)}, (∀ x ∈ L, x ∈ G.E) → (∀ x ∈ L', x ∈ G.E) →
      L.map TEv.key = L'.map TEv.key → L = L' := by
  intro L
  induction L with
  | nil =>
    intro L' _ _ h
    cases L' with
    | nil => rfl
    | cons b l => simp at h
  | cons a l ih =>
    intro L' h1 h2 h
    cases L' with
    | nil => simp at h
    | cons b l' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      have hab := hW.key_inj (h1 a List.mem_cons_self) (h2 b List.mem_cons_self) h.1
      rw [hab, ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) h.2]

/-- `L` is the least linear extension of `G` (Lemma 7.4 (1)). -/
def IsLex (G : Graph C V T) (L : List (TEv C V T)) : Prop :=
  G.IsLin L ∧ ∀ L', G.IsLin L' → ¬ KeyLt L' L

/-- A graph with (C1) has a least linear extension. -/
theorem Wf.exists_isLex (hW : G.Wf) (h1 : Maz.Acyclic G.base) : ∃ L, G.IsLex L := by
  classical
  obtain ⟨L₀, hL₀⟩ := hW.exists_isLin h1
  have hfin : {L : List (TEv C V T) | G.IsLin L}.Finite := by
    refine (List.finite_toSet L₀.permutations).subset ?_
    intro L hL
    exact List.mem_permutations.mpr
      ((List.perm_ext_iff_of_nodup hL.1 hL₀.1).mpr fun x => (hL.2.1 x).trans (hL₀.2.1 x).symm)
  obtain ⟨L, hL, hmin⟩ :=
    Set.exists_min_image _ (fun L : List (TEv C V T) => L.map TEv.key) hfin ⟨L₀, hL₀⟩
  exact ⟨L, hL, fun L' hL' hlt => not_lt.mpr (hmin L' hL') hlt⟩

/-- The least linear extension is unique. -/
theorem IsLex.unique (hW : G.Wf) {L L' : List (TEv C V T)} (h : G.IsLex L) (h' : G.IsLex L') :
    L = L' := by
  have h1 : ¬ (L'.map TEv.key < L.map TEv.key) := h.2 L' h'.1
  have h2 : ¬ (L.map TEv.key < L'.map TEv.key) := h'.2 L h.1
  exact hW.map_key_inj (fun x hx => (h.1.2.1 x).mp hx) (fun x hx => (h'.1.2.1 x).mp hx)
    (le_antisymm (not_lt.mp h1) (not_lt.mp h2))

open Classical in
/-- The least linear extension of `G` (Definition 7.3), and the empty word if
there is none. -/
def lex (G : Graph C V T) : List (TEv C V T) :=
  if h : ∃ L, G.IsLex L then Classical.choose h else []

theorem Wf.lex_isLex (hW : G.Wf) (h1 : Maz.Acyclic G.base) : G.IsLex G.lex := by
  unfold lex
  rw [dite_eq_left (hW.exists_isLex h1)]
  exact Classical.choose_spec (hW.exists_isLex h1)

/-- Lemma 7.4 (1), one step of the greedy construction of Definition 7.3: the
first event of the least linear extension has no predecessor, its key is least
among the events without predecessor, and the rest is least among the words
that continue it to a linear extension. -/
theorem IsLex.head (hW : G.Wf) (h1 : Maz.Acyclic G.base) {e : TEv C V T}
    {L : List (TEv C V T)} (h : G.IsLex (e :: L)) :
    (∀ y, ¬ G.base y e) ∧ (∀ e' ∈ G.E, (∀ y, ¬ G.base y e') → e.key ≤ e'.key) ∧
      ∀ L', G.IsLin (e :: L') → ¬ KeyLt L' L := by
  classical
  refine ⟨fun y hy => ?_, fun e' he' hmin => ?_, fun L' hL' hlt => ?_⟩
  · have hb := (h.1.2.2 y e hy).2.2
    rw [List.idxOf_cons_self] at hb
    exact Nat.not_lt_zero _ hb
  · by_contra hle
    have hlt : e'.key < e.key := not_le.mp hle
    have hb := (hW.isLin_iff_linExt_base h1).mp h.1
    have hL'' : G.IsLin (e' :: (e :: L).erase e') := by
      refine (hW.isLin_iff_linExt_base h1).mpr ⟨?_, fun x => ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨fun hm => (hb.1.mem_erase_iff.mp hm).1 rfl, hb.1.erase e'⟩
      · rw [List.mem_cons, hb.1.mem_erase_iff, hb.2.1]
        constructor
        · rintro (hx | ⟨-, hx⟩)
          · exact hx ▸ he'
          · exact hx
        · intro hx
          by_cases hxe : x = e'
          · exact Or.inl hxe
          · exact Or.inr ⟨hxe, hx⟩
      · unfold LinExt
        exact List.pairwise_cons.mpr
          ⟨fun b _ hbe => hmin b hbe, hb.2.2.sublist List.erase_sublist⟩
    apply h.2 _ hL''
    unfold KeyLt
    rw [List.map_cons, List.map_cons]
    exact List.Lex.rel hlt
  · apply h.2 _ hL'
    unfold KeyLt at hlt ⊢
    rw [List.map_cons, List.map_cons]
    exact List.Lex.cons hlt

/-- Definition 7.3, the greedy construction: `L` is a linear extension in
which every event has the least key among the remaining events that have no
`hb`-predecessor among the remaining events. -/
def Greedy (G : Graph C V T) (L : List (TEv C V T)) : Prop :=
  G.IsLin L ∧ ∀ P e Q, L = P ++ e :: Q → ∀ e' ∈ G.E, e' ∉ P →
    (∀ y ∈ G.E, y ∉ P → ¬ G.hb y e') → e.key ≤ e'.key

/-- Lemma 7.4 (1), first direction: the least linear extension is greedy. -/
theorem IsLex.greedy (hW : G.Wf) (h1 : Maz.Acyclic G.base) {L : List (TEv C V T)}
    (h : G.IsLex L) : G.Greedy L := by
  classical
  refine ⟨h.1, ?_⟩
  rintro P e Q rfl e' he' he'P hmin
  by_contra hle
  have hlt : e'.key < e.key := not_le.mp hle
  have hb := (hW.isLin_iff_linExt_base h1).mp h.1
  have he'L : e' ∈ e :: Q := by
    rcases List.mem_append.mp ((hb.2.1 e').mpr he') with h' | h'
    · exact absurd h' he'P
    · exact h'
  have hperm : (P ++ e :: Q).Perm (P ++ e' :: (e :: Q).erase e') :=
    List.Perm.append_left P (List.perm_cons_erase he'L)
  have hdisj : ∀ x ∈ e :: Q, x ∉ P := fun x hx hxP =>
    (List.nodup_append.mp hb.1).2.2 x hxP x hx rfl
  have hL'' : G.IsLin (P ++ e' :: (e :: Q).erase e') := by
    refine (hW.isLin_iff_linExt_base h1).mpr
      ⟨hperm.nodup_iff.mp hb.1, fun x => hperm.mem_iff.symm.trans (hb.2.1 x), ?_⟩
    have hlin := hb.2.2
    unfold LinExt at hlin ⊢
    rw [List.pairwise_append] at hlin ⊢
    obtain ⟨hP, hQ, hcross⟩ := hlin
    refine ⟨hP, List.pairwise_cons.mpr
      ⟨fun b hbR hbe => ?_, hQ.sublist List.erase_sublist⟩, fun a ha b hbm => ?_⟩
    · have hbQ : b ∈ e :: Q := List.mem_of_mem_erase hbR
      exact hmin b ((hb.2.1 b).mp (List.mem_append_right _ hbQ)) (hdisj b hbQ)
        (Relation.TransGen.single hbe)
    · apply hcross a ha b
      rcases List.mem_cons.mp hbm with h' | hbR
      · rw [h']
        exact he'L
      · exact List.mem_of_mem_erase hbR
  apply h.2 _ hL''
  unfold KeyLt
  rw [List.map_append, List.map_append, List.map_cons, List.map_cons]
  exact List.Lex.append_left _ (List.Lex.rel hlt) _

/-- Lemma 7.4 (1), second direction: a greedy linear extension is the least. -/
theorem Greedy.isLex (hW : G.Wf) {L : List (TEv C V T)} (h : G.Greedy L) : G.IsLex L := by
  classical
  refine ⟨h.1, fun L' hL' hlt => ?_⟩
  have hlen : L'.length = L.length :=
    List.Perm.length_eq ((List.perm_ext_iff_of_nodup hL'.1 h.1.1).mpr fun x =>
      (hL'.2.1 x).trans (h.1.2.1 x).symm)
  unfold KeyLt at hlt
  obtain ⟨P₁, P₂, a, b, Q₁, Q₂, rfl, rfl, hP, hab⟩ := lex_map_split hlt hlen
  have hPeq : P₁ = P₂ :=
    hW.map_key_inj (fun x hx => (hL'.2.1 x).mp (List.mem_append_left _ hx))
      (fun x hx => (h.1.2.1 x).mp (List.mem_append_left _ hx)) hP
  subst hPeq
  have haE : a ∈ G.E := (hL'.2.1 a).mp (by simp)
  have haP : a ∉ P₁ := fun hm =>
    (List.nodup_append.mp hL'.1).2.2 a hm a List.mem_cons_self rfl
  have hmin : ∀ y ∈ G.E, y ∉ P₁ → ¬ G.hb y a := by
    intro y _ hyP hya
    have hbf := hL'.hb_before hya
    rw [before_append_right_iff hyP haP] at hbf
    have hidx := hbf.2.2
    rw [List.idxOf_cons_self] at hidx
    exact Nat.not_lt_zero _ hidx
  exact absurd (h.2 P₁ b Q₂ rfl a haE haP hmin) (not_le.mpr hab)

/-- Lemma 7.4 (1): the least linear extension is the greedy one. With
`Wf.exists_isLex` and `IsLex.unique`, the greedy construction of Definition
7.3 has exactly one result, and it is `lex G`. -/
theorem Wf.isLex_iff_greedy (hW : G.Wf) (h1 : Maz.Acyclic G.base) {L : List (TEv C V T)} :
    G.IsLex L ↔ G.Greedy L :=
  ⟨fun h => h.greedy hW h1, fun h => h.isLex hW⟩

/-- The selector of the text: the last event of the least linear extension. -/
def lexTop (G : Graph C V T) : Option (TEv C V T) := G.lex.getLast?

open Classical in
/-- Lemma 7.4 (2): if the least linear extension is `L₀ · e`, the other events
are prefix-closed, and `L₀` is the least linear extension of the restriction
to them. -/
theorem IsLex.dropLast (hW : G.Wf) {L₀ : List (TEv C V T)} {e : TEv C V T}
    (h : G.IsLex (L₀ ++ [e])) :
    G.IsDown (G.E.erase e) ∧ (G.restrict (G.E.erase e)).IsLex L₀ := by
  have hL := h.1
  have heL : e ∉ L₀ := fun hm =>
    (List.nodup_append.mp hL.1).2.2 e hm e (List.mem_singleton_self e) rfl
  have heE : e ∈ G.E := (hL.2.1 e).mp (by simp)
  have hfin : L₀.toFinset = G.E.erase e := by
    ext x
    rw [List.mem_toFinset, Finset.mem_erase, ← hL.2.1 x, List.mem_append, List.mem_singleton]
    constructor
    · intro hx
      exact ⟨fun hxe => heL (hxe ▸ hx), Or.inl hx⟩
    · rintro ⟨hne, hx | hx⟩
      · exact hx
      · exact absurd hx hne
  have hD : G.IsDown L₀.toFinset := hL.isDown
  have hlin : (G.restrict L₀.toFinset).IsLin L₀ := hL.restrict_isLin
  rw [hfin] at hD hlin
  refine ⟨hD, hlin, fun L₁ hL₁ hlt => ?_⟩
  have heL₁ : e ∉ L₁ := fun hm => Finset.notMem_erase e G.E ((hL₁.2.1 e).mp hm)
  have hno : ∀ y, ¬ G.base e y := by
    intro y hy
    have hb := hL.2.2 e y hy
    rw [List.before_append_singleton_iff heL] at hb
    rcases hb with hb | ⟨hb, -⟩
    · exact heL hb.1
    · exact heL hb
  have hL₁' : G.IsLin (L₁ ++ [e]) := by
    refine ⟨?_, fun x => ?_, fun x y hxy => ?_⟩
    · refine List.Nodup.append hL₁.1 (List.nodup_singleton e) ?_
      intro x hx hx'
      rw [List.mem_singleton] at hx'
      exact heL₁ (hx' ▸ hx)
    · rw [List.mem_append, List.mem_singleton, hL₁.2.1 x]
      change x ∈ G.E.erase e ∨ x = e ↔ x ∈ G.E
      rw [Finset.mem_erase]
      constructor
      · rintro (⟨-, hx⟩ | hx)
        · exact hx
        · exact hx ▸ heE
      · intro hx
        by_cases hxe : x = e
        · exact Or.inr hxe
        · exact Or.inl ⟨hxe, hx⟩
    · rw [List.before_append_singleton_iff heL₁]
      obtain ⟨hxE, hyE⟩ := hW.base_mem hxy
      have hxe : x ≠ e := fun hh => hno y (by rw [← hh]; exact hxy)
      have hxD : x ∈ G.E.erase e := Finset.mem_erase.mpr ⟨hxe, hxE⟩
      by_cases hye : y = e
      · exact Or.inr ⟨(hL₁.2.1 x).mpr hxD, hye⟩
      · exact Or.inl (hL₁.2.2 x y
          (hD.restrict_base.mpr ⟨hxy, hxD, Finset.mem_erase.mpr ⟨hye, hyE⟩⟩))
  apply h.2 (L₁ ++ [e]) hL₁'
  unfold KeyLt at hlt ⊢
  rw [List.map_append, List.map_append]
  apply lex_append_of_length_eq hlt
  rw [List.length_map, List.length_map]
  exact List.Perm.length_eq
    ((List.perm_ext_iff_of_nodup hL₁.1 hlin.1).mpr fun x => (hL₁.2.1 x).trans (hlin.2.1 x).symm)

end Graph

/-- The last event of the least linear extension is a selector. -/
theorem isTop_lexTop : IsTop (Graph.lexTop : Graph C V T → Option (TEv C V T)) := by
  classical
  intro G hW h1 hne
  have hL := (hW.lex_isLex h1).1
  have hnil : G.lex ≠ [] := by
    intro h0
    obtain ⟨x, hx⟩ := hne
    have hx' := (hL.2.1 x).mpr hx
    rw [h0] at hx'
    cases hx'
  refine ⟨G.lex.getLast hnil, List.getLast?_eq_some_getLast hnil,
    (hL.2.1 _).mp (List.getLast_mem hnil), fun y hy => ?_⟩
  exact List.not_before_getLast hL.1 hnil y (hL.2.2 _ _ hy)

/-- The events of a run of the exploration by least linear extensions, in the
order of their addition, are the least linear extension of its graph. -/
theorem TopRun.lex {M : System C V T} {s : State C V} {σ : List (Action C V T)}
    (h : TopRun M Graph.lexTop s σ) : ∃ L, (gr s σ).IsLex L ∧ L.map TEv.act = σ := by
  classical
  induction h with
  | nil =>
    obtain ⟨L, hL, hmap⟩ := gr_isLin s ([] : List (Action C V T))
    have hL0 : L = [] := List.map_eq_nil_iff.mp hmap
    subst hL0
    refine ⟨[], ⟨hL, fun L' _ hlt => ?_⟩, rfl⟩
    change List.Lex (· < ·) (L'.map TEv.key) [] at hlt
    generalize L'.map TEv.key = u at hlt
    cases hlt
  | @snoc σ a hσ ha htop ih =>
    obtain ⟨L, hL, hmap⟩ := ih
    have hrun : M.IsRun s (σ ++ [a]) := (TopRun.snoc hσ ha htop).isRun
    have hV := gr_valid hrun
    have hX := hV.wf.lex_isLex hV.cons.c1
    have hlast : (gr s (σ ++ [a])).lex.getLast? = some ((gr s σ).newEv a) := htop
    obtain ⟨L₀, hL₀⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [hL₀] at hX
    obtain ⟨-, hX₀⟩ := hX.dropLast hV.wf
    have hres : (gr s (σ ++ [a])).restrict ((gr s (σ ++ [a])).E.erase ((gr s σ).newEv a)) =
        gr s σ := by
      rw [gr_append_singleton]
      exact (gr_wf s σ).app_restrict_erase a
    rw [hres] at hX₀
    have hEq : L₀ = L := hX₀.unique (gr_wf s σ) hL
    refine ⟨L ++ [(gr s σ).newEv a], ?_, ?_⟩
    · rw [← hEq]
      exact hX
    · rw [List.map_append, hmap]
      rfl

/-- Theorem 7.6, first claim: for every consistent graph there is exactly one
sequence of steps of the exploration by least linear extensions from the
initial graph to it. -/
theorem lexNF_existsUnique {M : System C V T} {G : Graph C V T} (hG : G.Valid M) :
    ∃! σ, TopRun M Graph.lexTop G.s0 σ ∧ gr G.s0 σ = G :=
  topRun_existsUnique isTop_lexTop hG

/-- Theorem 7.6, first claim: the sequence appends the events of the graph in
the order of its least linear extension. -/
theorem lexNF_order {M : System C V T} {G : Graph C V T} (hG : G.Valid M)
    {σ : List (Action C V T)} (h : TopRun M Graph.lexTop G.s0 σ) (hgr : gr G.s0 σ = G) :
    σ = G.lex.map TEv.act := by
  obtain ⟨L, hL, hmap⟩ := h.lex
  rw [hgr] at hL
  rw [← hmap, hL.unique hG.wf (hG.wf.lex_isLex hG.cons.c1)]

end Lex

end Tla
