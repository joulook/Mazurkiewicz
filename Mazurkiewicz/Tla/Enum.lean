import Mazurkiewicz.Tla.LexNF

/-!
# A computable enumeration

`Tla/Reference.lean` proves that an enumeration of the semantics exists
(`System.exists_enumeration`); it does not compute one. This file gives one
that can be evaluated.

The exploration of `Tla/LexNF.lean` is defined for any selector of an event
without successor (`IsTop`, `TopRun`). Here the selector is `keyTop`: among
the events without successor, the one with the greatest key (token, then
index). For this selector the test "the appended event is the selected one"
can be made on the word of actions alone:

* `stepTops`, `TopsOf`: the actions of the events without successor of the
  graph of a word, maintained along the word;
* `acceptB`, `keyTop_app_iff`: the appended action is accepted iff every such
  action that is independent of it has a smaller token.

The system is given with a list of its cells and a list of its tokens, and
the values have decidable equality. Then:

* `nodes n s₀` lists the runs of the exploration of length at most `n`
  (`mem_nodes_iff`), without repetition (`nodes_nodup`);
* `boundedC n` is a test that implies `BoundedBy n` (`boundedBy_of_boundedC`);
* `enumC n s₀` keeps the maximal runs; for a system with the one initial
  state `s₀` that is bounded by `n`, their graphs are the graphs of the
  semantics, each once (`enumC_spec`);
* `sem_card`, `valid_card`: the number of graphs of the semantics, and of
  consistent graphs, from the lengths of the two lists.

The selector differs from the one of the text (the last event of the least
linear extension). Both are instances of the same theorem, and they visit the
same graphs: every consistent graph, once.
-/

namespace Tla

variable {C V T : Type*}

/-! ### The selector by key -/

section KeyTop

variable [LinearOrder T]

open Classical in
/-- The selector by key: among the events without successor, the one with the
greatest key. -/
noncomputable def keyTop (G : Graph C V T) : Option (TEv C V T) :=
  if h : ∃ e, e ∈ G.E ∧ (∀ y, ¬ G.base e y) ∧
      ∀ f ∈ G.E, (∀ y, ¬ G.base f y) → f.key ≤ e.key then
    some (Classical.choose h)
  else none

theorem keyTop_eq_some_iff {G : Graph C V T} (hW : G.Wf) {e : TEv C V T} (he : e ∈ G.E) :
    keyTop G = some e ↔
      (∀ y, ¬ G.base e y) ∧ ∀ f ∈ G.E, (∀ y, ¬ G.base f y) → f.key ≤ e.key := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ e, e ∈ G.E ∧ (∀ y, ¬ G.base e y) ∧
        ∀ f ∈ G.E, (∀ y, ¬ G.base f y) → f.key ≤ e.key
    · rw [keyTop, dite_eq_left hex] at h
      have hc := Classical.choose_spec hex
      rw [Option.some.inj h] at hc
      exact hc.2
    · rw [keyTop, dite_eq_right hex] at h
      cases h
  · rintro ⟨h1, h2⟩
    have hex : ∃ e, e ∈ G.E ∧ (∀ y, ¬ G.base e y) ∧
        ∀ f ∈ G.E, (∀ y, ¬ G.base f y) → f.key ≤ e.key := ⟨e, he, h1, h2⟩
    rw [keyTop, dite_eq_left hex]
    have hc := Classical.choose_spec hex
    exact congrArg some
      (hW.key_inj hc.1 he (le_antisymm (h2 _ hc.1 hc.2.1) (hc.2.2 e he h1)))

/-- `keyTop` is a selector. -/
theorem isTop_keyTop : IsTop (keyTop : Graph C V T → Option (TEv C V T)) := by
  classical
  intro G hW h1 hne
  obtain ⟨m, hm, hmax⟩ := h1.exists_maximal G.E hne
  have hmS : m ∈ G.E.filter (fun e => ∀ y, ¬ G.base e y) :=
    Finset.mem_filter.mpr ⟨hm, fun y hy => hmax y (hW.base_mem hy).2 hy⟩
  obtain ⟨e, heS, hemax⟩ :=
    (G.E.filter (fun e => ∀ y, ¬ G.base e y)).exists_max_image TEv.key ⟨m, hmS⟩
  obtain ⟨heE, hetop⟩ := Finset.mem_filter.mp heS
  exact ⟨e, (keyTop_eq_some_iff hW heE).mpr
    ⟨hetop, fun f hf hft => hemax f (Finset.mem_filter.mpr ⟨hf, hft⟩)⟩, heE, hetop⟩

end KeyTop

/-! ### Events without successor after an append -/

namespace Graph

variable {G : Graph C V T}

/-- An old event has no successor in `G ⊕ a` iff it has none in `G` and its
action is independent of `a`. -/
theorem top_app_iff (hW : G.Wf) (a : Action C V T) {f : TEv C V T} (hf : f ∈ G.E) :
    (∀ y, ¬ (G.app a).base f y) ↔ (∀ y, ¬ G.base f y) ∧ f.act.Indep a := by
  classical
  have hWa := hW.app a
  have hnew : G.newEv a ∈ (G.app a).E := mem_app_E.mpr (Or.inl rfl)
  have hfa : f ∈ (G.app a).E := mem_app_E.mpr (Or.inr hf)
  have hne : f ≠ G.newEv a := fun h => hW.newEv_notMem a (h ▸ hf)
  obtain ⟨hres, hdown⟩ := hW.restrict_app_self a
  constructor
  · intro h
    refine ⟨fun y hy => h y ?_, ?_⟩
    · have hy' : ((G.app a).restrict G.E).base f y := by rw [hres]; exact hy
      exact (hdown.restrict_base.mp hy').1
    · by_contra hd
      have hd' : ¬ f.act.Indep (G.newEv a).act := hd
      rcases hWa.hb_of_not_indep hfa hnew hne hd' with hhb | hhb
      · obtain ⟨z, hz, -⟩ := Relation.TransGen.head'_iff.mp hhb
        exact h z hz
      · obtain ⟨z, hz, -⟩ := Relation.TransGen.head'_iff.mp hhb
        exact app_not_base_new hW hz
  · rintro ⟨h1, h2⟩ y hy
    rcases app_base hW hy with hG | hy'
    · exact h1 y hG
    · subst hy'
      have h2' : f.act.Indep (G.newEv a).act := h2
      exact hWa.not_base_of_indep h2' hy

end Graph

/-! ### The tests on words -/

/-- The cell is in the domain of the map, as a test. -/
def inDom (m : PMap C V) (c : C) : Bool := (m c).isSome

theorem inDom_iff {m : PMap C V} {c : C} : inDom m c = true ↔ c ∈ dom m := by
  rw [inDom, Option.isSome_iff_exists, mem_dom]

theorem inDom_eq_false_iff {m : PMap C V} {c : C} : inDom m c = false ↔ c ∉ dom m := by
  rw [← inDom_iff, Bool.not_eq_true]

section Word

variable [LinearOrder T]

/-- Independence of two actions, as a test over a list of the cells. -/
def indepB (cells : List C) (a b : Action C V T) : Bool :=
  decide (a.tok ≠ b.tok) &&
    cells.all fun c =>
      (!inDom a.wr c || (!inDom b.rd c && !inDom b.wr c)) &&
        (!inDom b.wr c || (!inDom a.rd c && !inDom a.wr c))

theorem indepB_iff {cells : List C} (hc : ∀ c, c ∈ cells) {a b : Action C V T} :
    indepB cells a b = true ↔ a.Indep b := by
  simp only [indepB, Action.Indep, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.all_eq_true, inDom_eq_false_iff]
  constructor
  · rintro ⟨ht, h⟩
    exact ⟨ht, fun c hcw => (h c (hc c)).1.resolve_left (fun hn => hn hcw),
      fun c hcw => (h c (hc c)).2.resolve_left (fun hn => hn hcw)⟩
  · rintro ⟨ht, h1, h2⟩
    refine ⟨ht, fun c _ => ⟨?_, ?_⟩⟩
    · by_cases hcw : c ∈ dom a.wr
      · exact Or.inr (h1 c hcw)
      · exact Or.inl hcw
    · by_cases hcw : c ∈ dom b.wr
      · exact Or.inr (h2 c hcw)
      · exact Or.inl hcw

/-- The actions of the events without successor, after one more action. -/
def stepTops (cells : List C) (tw : List (Action C V T)) (a : Action C V T) :
    List (Action C V T) :=
  tw.filter (fun b => indepB cells b a) ++ [a]

/-- The test of the exploration: every action of an event without successor
that is independent of `a` has a smaller token. -/
def acceptB (cells : List C) (tw : List (Action C V T)) (a : Action C V T) : Bool :=
  tw.all fun b => !indepB cells b a || decide (b.tok < a.tok)

/-- `tw` lists the actions of the events of `G` without successor. -/
def TopsOf (G : Graph C V T) (tw : List (Action C V T)) : Prop :=
  ∀ b, b ∈ tw ↔ ∃ f ∈ G.E, (∀ y, ¬ G.base f y) ∧ f.act = b

omit [LinearOrder T] in
theorem topsOf_initial (s : State C V) : TopsOf (Graph.initial s : Graph C V T) [] := by
  intro b
  constructor
  · intro h
    cases h
  · rintro ⟨f, hf, -⟩
    simp [Graph.initial] at hf

theorem TopsOf.app {cells : List C} (hc : ∀ c, c ∈ cells) {G : Graph C V T} (hW : G.Wf)
    {tw : List (Action C V T)} (h : TopsOf G tw) (a : Action C V T) :
    TopsOf (G.app a) (stepTops cells tw a) := by
  classical
  intro b
  rw [stepTops, List.mem_append, List.mem_filter, List.mem_singleton, indepB_iff hc]
  constructor
  · rintro (⟨hb, hind⟩ | hba)
    · obtain ⟨f, hf, hft, hfb⟩ := (h b).mp hb
      refine ⟨f, Graph.mem_app_E.mpr (Or.inr hf), ?_, hfb⟩
      exact (Graph.top_app_iff hW a hf).mpr ⟨hft, hfb ▸ hind⟩
    · exact ⟨G.newEv a, Graph.mem_app_E.mpr (Or.inl rfl),
        fun y => Graph.app_not_base_new hW, hba.symm⟩
  · rintro ⟨f, hf, hft, hfb⟩
    rcases Graph.mem_app_E.mp hf with hfn | hfG
    · right
      rw [← hfb, hfn]
      rfl
    · obtain ⟨h1, h2⟩ := (Graph.top_app_iff hW a hfG).mp hft
      exact Or.inl ⟨(h b).mpr ⟨f, hfG, h1, hfb⟩, hfb ▸ h2⟩

/-- The appended event is the one selected by `keyTop` iff the test accepts
the action. -/
theorem keyTop_app_iff {cells : List C} (hc : ∀ c, c ∈ cells) {G : Graph C V T} (hW : G.Wf)
    {tw : List (Action C V T)} (h : TopsOf G tw) (a : Action C V T) :
    keyTop (G.app a) = some (G.newEv a) ↔ acceptB cells tw a = true := by
  classical
  have hnew : G.newEv a ∈ (G.app a).E := Graph.mem_app_E.mpr (Or.inl rfl)
  rw [keyTop_eq_some_iff (hW.app a) hnew, acceptB, List.all_eq_true]
  constructor
  · rintro ⟨-, hkey⟩ b hb
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    by_cases hind : indepB cells b a = true
    · right
      obtain ⟨f, hf, hft, hfb⟩ := (h b).mp hb
      have hInd : f.act.Indep a := hfb ▸ (indepB_iff hc).mp hind
      have hle := hkey f (Graph.mem_app_E.mpr (Or.inr hf))
        ((Graph.top_app_iff hW a hf).mpr ⟨hft, hInd⟩)
      have hne : f.tok ≠ a.tok := hInd.1
      have hle' : toLex (f.tok, f.idx) ≤ toLex (a.tok, G.count a.tok) := hle
      rw [Prod.Lex.toLex_le_toLex] at hle'
      rcases hle' with hlt | ⟨heq, -⟩
      · rw [← hfb]
        exact hlt
      · exact absurd heq hne
    · left
      exact Bool.not_eq_true _ |>.mp hind
  · intro hall
    refine ⟨fun y => Graph.app_not_base_new hW, fun f hf hft => ?_⟩
    rcases Graph.mem_app_E.mp hf with hfn | hfG
    · rw [hfn]
    · obtain ⟨h1, h2⟩ := (Graph.top_app_iff hW a hfG).mp hft
      have hmem : f.act ∈ tw := (h f.act).mpr ⟨f, hfG, h1, rfl⟩
      have h3 := hall f.act hmem
      rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h3
      rcases h3 with hfalse | hlt
      · have h4 := (indepB_iff hc).mpr h2
        rw [hfalse] at h4
        cases h4
      · have hgoal : toLex (f.tok, f.idx) ≤ toLex (a.tok, G.count a.tok) :=
          Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)
        exact hgoal

end Word

/-! ### Runs of the exploration -/

theorem TopRun.snoc_inv {M : System C V T} {top : Graph C V T → Option (TEv C V T)}
    {s : State C V} {σ : List (Action C V T)} {a : Action C V T}
    (h : TopRun M top s (σ ++ [a])) :
    TopRun M top s σ ∧ M.IsAct (after s σ) a ∧
      top (gr s (σ ++ [a])) = some ((gr s σ).newEv a) := by
  generalize hρ : σ ++ [a] = ρ at h
  cases h with
  | nil => simp at hρ
  | @snoc σ₁ a₁ h1 h2 h3 =>
    obtain ⟨h4, h5⟩ := List.append_inj' hρ rfl
    subst h4
    cases h5
    exact ⟨h1, h2, h3⟩

/-- The runs of the exploration are closed under prefixes. -/
theorem TopRun.prefix {M : System C V T} {top : Graph C V T → Option (TEv C V T)}
    {s : State C V} :
    ∀ (σ' σ : List (Action C V T)), TopRun M top s (σ ++ σ') → TopRun M top s σ := by
  intro σ'
  induction σ' using List.reverseRecOn with
  | nil =>
    intro σ h
    rwa [List.append_nil] at h
  | append_singleton σ' a ih =>
    intro σ h
    rw [← List.append_assoc] at h
    exact ih σ h.snoc_inv.1

theorem SwapEq.length_eq {u u' : List (Action C V T)} (h : SwapEq u u') :
    u.length = u'.length := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨l₁, l₂, a, b, h1, h2, -⟩ := hs
    rw [ih, h1, h2]
    simp

/-! ### The exploration, computed -/

section Compute

variable [DecidableEq V]

/-- The map writes at `c` a value different from the one of the state. -/
def changesB (s : State C V) (m : PMap C V) (c : C) : Bool :=
  match m c with
  | some v => decide (s c ≠ v)
  | none => false

theorem changesB_iff {s : State C V} {m : PMap C V} {c : C} :
    changesB s m c = true ↔ ∃ v, m c = some v ∧ s c ≠ v := by
  unfold changesB
  cases m c with
  | none => simp
  | some v => simp

theorem any_changesB_iff {cells : List C} (hc : ∀ c, c ∈ cells) {s : State C V}
    {m : PMap C V} : cells.any (changesB s m) = true ↔ ¬ Agrees m s := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, -, h⟩ hag
    obtain ⟨v, hm, hne⟩ := changesB_iff.mp h
    exact hne (hag c v hm)
  · intro h
    by_contra hno
    apply h
    intro c v hm
    by_contra hne
    exact hno ⟨c, hc c, changesB_iff.mpr ⟨v, hm, hne⟩⟩

/-- The action of the token `τ` at `s`, if `τ` is eligible. -/
def actOf (M : System C V T) (cells : List C) (s : State C V) (τ : T) :
    Option (Action C V T) :=
  (M.ev τ s).bind fun f =>
    if cells.any (changesB s f.wr) then some ⟨τ, f.rd, f.wr⟩ else none

theorem actOf_eq_some_iff {M : System C V T} {cells : List C} (hc : ∀ c, c ∈ cells)
    {s : State C V} {τ : T} {a : Action C V T} :
    actOf M cells s τ = some a ↔ M.IsAct s a ∧ a.tok = τ := by
  rw [actOf, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨f, hev, hif⟩
    by_cases hch : cells.any (changesB s f.wr) = true
    · rw [ite_eq_left hch] at hif
      have ha := Option.some.inj hif
      subst ha
      exact ⟨⟨hev, (any_changesB_iff hc).mp hch⟩, rfl⟩
    · rw [ite_eq_right hch] at hif
      cases hif
  · rintro ⟨⟨hev, hna⟩, hτ⟩
    subst hτ
    refine ⟨a.fp, hev, ?_⟩
    have hch : cells.any (changesB s a.fp.wr) = true := (any_changesB_iff hc).mpr hna
    rw [ite_eq_left hch]
    rfl

/-- The actions at `s`, one for each eligible token of the list. -/
def acts (M : System C V T) (cells : List C) (toks : List T) (s : State C V) :
    List (Action C V T) :=
  toks.filterMap (actOf M cells s)

theorem acts_isEmpty_iff {M : System C V T} {cells : List C} {toks : List T}
    (hc : ∀ c, c ∈ cells) (ht : ∀ τ, τ ∈ toks) {s : State C V} :
    (acts M cells toks s).isEmpty = true ↔ ∀ τ, M.Refused τ s := by
  rw [List.isEmpty_iff, acts, List.filterMap_eq_nil_iff]
  constructor
  · rintro h τ ⟨a, ha, hact⟩
    have h1 := h τ (ht τ)
    rw [(actOf_eq_some_iff hc).mpr ⟨hact, ha⟩] at h1
    cases h1
  · intro h τ _
    cases hτ : actOf M cells s τ with
    | none => rfl
    | some a =>
      obtain ⟨hact, ha⟩ := (actOf_eq_some_iff hc).mp hτ
      exact absurd ⟨a, ha, hact⟩ (h τ)

theorem acts_nodup {M : System C V T} {cells : List C} {toks : List T}
    (hc : ∀ c, c ∈ cells) (htn : toks.Nodup) (s : State C V) :
    (acts M cells toks s).Nodup := by
  refine List.Nodup.filterMap ?_ htn
  intro τ τ' a h h'
  have h1 := ((actOf_eq_some_iff hc).mp (Option.mem_def.mp h)).2
  have h2 := ((actOf_eq_some_iff hc).mp (Option.mem_def.mp h')).2
  rw [← h1, ← h2]

variable [LinearOrder T]

/-- The runs of the exploration that extend `σ` by at most `n` actions. `s`
is the state after `σ`, and `tw` lists the actions of the events without
successor of the graph of `σ`. -/
def nodes (M : System C V T) (cells : List C) (toks : List T) :
    ℕ → State C V → List (Action C V T) → List (Action C V T) → List (List (Action C V T))
  | 0, _, σ, _ => [σ]
  | n + 1, s, σ, tw =>
    σ :: ((acts M cells toks s).filter (acceptB cells tw)).flatMap fun a =>
      nodes M cells toks n (upd s a.wr) (σ ++ [a]) (stepTops cells tw a)

/-- The accepted actions at a run of the exploration are the appends of the
exploration. -/
theorem mem_accepted_iff {M : System C V T} {cells : List C} {toks : List T}
    (hc : ∀ c, c ∈ cells) (ht : ∀ τ, τ ∈ toks) {s₀ : State C V}
    {σ tw : List (Action C V T)} (hσ : TopRun M keyTop s₀ σ) (htw : TopsOf (gr s₀ σ) tw)
    (a : Action C V T) :
    a ∈ (acts M cells toks (after s₀ σ)).filter (acceptB cells tw) ↔
      TopRun M keyTop s₀ (σ ++ [a]) := by
  rw [List.mem_filter, acts, List.mem_filterMap]
  constructor
  · rintro ⟨⟨τ, -, hτ⟩, hacc⟩
    obtain ⟨hact, -⟩ := (actOf_eq_some_iff hc).mp hτ
    refine TopRun.snoc hσ hact ?_
    rw [gr_append_singleton]
    exact (keyTop_app_iff hc (gr_wf s₀ σ) htw a).mpr hacc
  · intro h
    obtain ⟨-, hact, htop⟩ := h.snoc_inv
    refine ⟨⟨a.tok, ht a.tok, (actOf_eq_some_iff hc).mpr ⟨hact, rfl⟩⟩, ?_⟩
    rw [gr_append_singleton] at htop
    exact (keyTop_app_iff hc (gr_wf s₀ σ) htw a).mp htop

omit [DecidableEq V] in
theorem topsOf_snoc {cells : List C} (hc : ∀ c, c ∈ cells) {s₀ : State C V}
    {σ tw : List (Action C V T)} (htw : TopsOf (gr s₀ σ) tw) (a : Action C V T) :
    TopsOf (gr s₀ (σ ++ [a])) (stepTops cells tw a) := by
  rw [gr_append_singleton]
  exact htw.app hc (gr_wf s₀ σ) a

omit [DecidableEq V] [LinearOrder T] in
theorem after_snoc (s₀ : State C V) (σ : List (Action C V T)) (a : Action C V T) :
    after s₀ (σ ++ [a]) = upd (after s₀ σ) a.wr := by
  rw [after_append]
  rfl

/-- `nodes` lists the runs of the exploration that extend `σ` by at most `n`
actions. -/
theorem mem_nodes_iff {M : System C V T} {cells : List C} {toks : List T}
    (hc : ∀ c, c ∈ cells) (ht : ∀ τ, τ ∈ toks) {s₀ : State C V} :
    ∀ (n : ℕ) (σ tw : List (Action C V T)), TopRun M keyTop s₀ σ → TopsOf (gr s₀ σ) tw →
      ∀ ρ, ρ ∈ nodes M cells toks n (after s₀ σ) σ tw ↔
        ∃ ρ', ρ = σ ++ ρ' ∧ ρ'.length ≤ n ∧ TopRun M keyTop s₀ ρ := by
  intro n
  induction n with
  | zero =>
    intro σ tw hσ _ ρ
    rw [nodes, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[], (List.append_nil _).symm, le_rfl, hσ⟩
    · rintro ⟨ρ', rfl, hlen, -⟩
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen), List.append_nil]
  | succ n ih =>
    intro σ tw hσ htw ρ
    rw [nodes, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨a, ha, hρ⟩)
      · exact ⟨[], (List.append_nil _).symm, Nat.zero_le _, hσ⟩
      · have hTa := (mem_accepted_iff hc ht hσ htw a).mp ha
        rw [← after_snoc] at hρ
        obtain ⟨ρ', rfl, hlen, hT⟩ := (ih _ _ hTa (topsOf_snoc hc htw a) ρ).mp hρ
        refine ⟨a :: ρ', ?_, ?_, hT⟩
        · rw [List.append_assoc, List.singleton_append]
        · rw [List.length_cons]
          omega
    · rintro ⟨ρ', rfl, hlen, hT⟩
      cases ρ' with
      | nil =>
        left
        rw [List.append_nil]
      | cons a ρ'' =>
        right
        have hT' : TopRun M keyTop s₀ ((σ ++ [a]) ++ ρ'') := by
          rwa [List.append_assoc, List.singleton_append]
        have hTa : TopRun M keyTop s₀ (σ ++ [a]) := TopRun.prefix ρ'' _ hT'
        refine ⟨a, (mem_accepted_iff hc ht hσ htw a).mpr hTa, ?_⟩
        rw [← after_snoc]
        refine (ih _ _ hTa (topsOf_snoc hc htw a) _).mpr ⟨ρ'', ?_, ?_, hT⟩
        · rw [List.append_assoc, List.singleton_append]
        · rw [List.length_cons] at hlen
          omega

/-- `nodes` has no repetition. -/
theorem nodes_nodup {M : System C V T} {cells : List C} {toks : List T}
    (hc : ∀ c, c ∈ cells) (ht : ∀ τ, τ ∈ toks) (htn : toks.Nodup) {s₀ : State C V} :
    ∀ (n : ℕ) (σ tw : List (Action C V T)), TopRun M keyTop s₀ σ → TopsOf (gr s₀ σ) tw →
      (nodes M cells toks n (after s₀ σ) σ tw).Nodup := by
  intro n
  induction n with
  | zero =>
    intro σ tw _ _
    rw [nodes]
    exact List.nodup_singleton σ
  | succ n ih =>
    intro σ tw hσ htw
    rw [nodes, List.nodup_cons]
    have hsub : ∀ a ∈ (acts M cells toks (after s₀ σ)).filter (acceptB cells tw),
        ∀ ρ ∈ nodes M cells toks n (upd (after s₀ σ) a.wr) (σ ++ [a]) (stepTops cells tw a),
          ∃ ρ', ρ = σ ++ a :: ρ' := by
      intro a ha ρ hρ
      have hTa := (mem_accepted_iff hc ht hσ htw a).mp ha
      rw [← after_snoc] at hρ
      obtain ⟨ρ', rfl, -, -⟩ := (mem_nodes_iff hc ht n _ _ hTa (topsOf_snoc hc htw a) ρ).mp hρ
      exact ⟨ρ', by rw [List.append_assoc, List.singleton_append]⟩
    constructor
    · intro hmem
      obtain ⟨a, ha, hρ⟩ := List.mem_flatMap.mp hmem
      obtain ⟨ρ', hρ'⟩ := hsub a ha σ hρ
      have hlen := congrArg List.length hρ'
      rw [List.length_append, List.length_cons] at hlen
      omega
    · rw [List.nodup_flatMap]
      constructor
      · intro a ha
        have hTa := (mem_accepted_iff hc ht hσ htw a).mp ha
        have h := ih _ _ hTa (topsOf_snoc hc htw a)
        rwa [after_snoc] at h
      · have hnd : ((acts M cells toks (after s₀ σ)).filter (acceptB cells tw)).Nodup :=
          (acts_nodup hc htn _).filter _
        refine List.Pairwise.imp_of_mem ?_ hnd
        intro a b ha hb hab
        rw [Function.onFun, List.disjoint_left]
        intro ρ hρa hρb
        obtain ⟨ρ₁, h1⟩ := hsub a ha ρ hρa
        obtain ⟨ρ₂, h2⟩ := hsub b hb ρ hρb
        rw [h1] at h2
        exact hab (List.cons.inj (List.append_cancel_left h2)).1

/-- The maximal runs of the exploration of length at most `n`. -/
def enumC (M : System C V T) (cells : List C) (toks : List T) (n : ℕ) (s₀ : State C V) :
    List (List (Action C V T)) :=
  (nodes M cells toks n s₀ [] []).filter fun ρ => (acts M cells toks (after s₀ ρ)).isEmpty

/-- A test: no run of the exploration has more than `n` actions. -/
def boundedC (M : System C V T) (cells : List C) (toks : List T) (n : ℕ) (s₀ : State C V) :
    Bool :=
  (nodes M cells toks (n + 1) s₀ [] []).all fun ρ => decide (ρ.length ≤ n)

theorem mem_nodes_nil_iff {M : System C V T} {cells : List C} {toks : List T}
    (hc : ∀ c, c ∈ cells) (ht : ∀ τ, τ ∈ toks) (n : ℕ) (s₀ : State C V)
    (ρ : List (Action C V T)) :
    ρ ∈ nodes M cells toks n s₀ [] [] ↔ ρ.length ≤ n ∧ TopRun M keyTop s₀ ρ := by
  have h := mem_nodes_iff hc ht n [] [] (TopRun.nil (M := M) (top := keyTop) (s := s₀))
    (topsOf_initial s₀) ρ
  rw [after_nil] at h
  rw [h]
  constructor
  · rintro ⟨ρ', hρ, hlen, hT⟩
    rw [List.nil_append] at hρ
    subst hρ
    exact ⟨hlen, hT⟩
  · rintro ⟨hlen, hT⟩
    exact ⟨ρ, (List.nil_append ρ).symm, hlen, hT⟩

/-- If the test `boundedC n` succeeds, the system is bounded by `n`. -/
theorem boundedBy_of_boundedC {M : System C V T} {cells : List C} {toks : List T}
    (hc : ∀ c, c ∈ cells) (ht : ∀ τ, τ ∈ toks) {n : ℕ} {s₀ : State C V}
    (hinit : M.init = {s₀}) (h : boundedC M cells toks n s₀ = true) : M.BoundedBy n := by
  intro s hs σ hσ
  rw [hinit, Set.mem_singleton_iff] at hs
  subst hs
  by_contra hlt
  obtain ⟨ρ, hρ, hgr⟩ := (topRun_existsUnique isTop_keyTop (gr_valid hσ)).exists
  rw [gr_s0] at hρ hgr
  have hlen : ρ.length = σ.length := ((gr_eq_iff_swapEq hρ.isRun).mp hgr).length_eq
  have hsplit : ρ = ρ.take (n + 1) ++ ρ.drop (n + 1) := (List.take_append_drop _ _).symm
  have hT : TopRun M keyTop s (ρ.take (n + 1)) := by
    apply TopRun.prefix (ρ.drop (n + 1))
    rw [← hsplit]
    exact hρ
  have hl : (ρ.take (n + 1)).length = n + 1 := by
    rw [List.length_take]
    omega
  have hmem := (mem_nodes_nil_iff hc ht (n + 1) s _).mpr ⟨hl.le, hT⟩
  have h1 := List.all_eq_true.mp h _ hmem
  rw [decide_eq_true_eq] at h1
  omega

theorem mem_enumC_iff {M : System C V T} {cells : List C} {toks : List T}
    (hc : ∀ c, c ∈ cells) (ht : ∀ τ, τ ∈ toks) (n : ℕ) (s₀ : State C V)
    (ρ : List (Action C V T)) :
    ρ ∈ enumC M cells toks n s₀ ↔
      (ρ.length ≤ n ∧ TopRun M keyTop s₀ ρ) ∧ ∀ τ, M.Refused τ (after s₀ ρ) := by
  rw [enumC, List.mem_filter, mem_nodes_nil_iff hc ht, acts_isEmpty_iff hc ht]

/-- For a system with one initial state that is bounded by `n`: the graphs of
the runs of `enumC n` are the graphs of the semantics, each once. This is a
sound, complete and optimal enumeration in the sense of Definition 7.1. -/
theorem enumC_spec {M : System C V T} {cells : List C} {toks : List T}
    (hc : ∀ c, c ∈ cells) (ht : ∀ τ, τ ∈ toks) (htn : toks.Nodup) {n : ℕ} {s₀ : State C V}
    (hinit : M.init = {s₀}) (hB : M.BoundedBy n) :
    ((enumC M cells toks n s₀).map (gr s₀)).Nodup ∧
      ∀ G, G ∈ (enumC M cells toks n s₀).map (gr s₀) ↔ G ∈ M.sem := by
  have hs₀ : s₀ ∈ M.init := by rw [hinit]; rfl
  constructor
  · refine List.Nodup.map_on ?_ ?_
    · intro ρ hρ ρ' hρ' hgr
      exact topRun_unique ((mem_enumC_iff hc ht n s₀ ρ).mp hρ).1.2
        ((mem_enumC_iff hc ht n s₀ ρ').mp hρ').1.2 hgr
    · have h := nodes_nodup (M := M) hc ht htn n [] [] (TopRun.nil (s := s₀))
        (topsOf_initial s₀)
      rw [after_nil] at h
      exact h.filter _
  · intro G
    rw [List.mem_map, topRun_sem isTop_keyTop]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      obtain ⟨⟨-, hT⟩, href⟩ := (mem_enumC_iff hc ht n s₀ ρ).mp hρ
      refine ⟨⟨s₀, hs₀, ρ, hT, rfl⟩, gr_valid hT.isRun, ?_⟩
      rw [gr_final]
      exact href
    · rintro ⟨⟨s, hs, ρ, hT, rfl⟩, hC⟩
      rw [hinit, Set.mem_singleton_iff] at hs
      subst hs
      refine ⟨ρ, (mem_enumC_iff hc ht n s ρ).mpr ⟨⟨hB s hs₀ ρ hT.isRun, hT⟩, ?_⟩, rfl⟩
      have h2 := hC.2
      rwa [gr_final] at h2

/-- The number of graphs of the semantics, from the length of `enumC`. -/
theorem sem_card {M : System C V T} {cells : List C} {toks : List T}
    (hc : ∀ c, c ∈ cells) (ht : ∀ τ, τ ∈ toks) (htn : toks.Nodup) {n k : ℕ} {s₀ : State C V}
    (hinit : M.init = {s₀}) (hB : boundedC M cells toks n s₀ = true)
    (hk : (enumC M cells toks n s₀).length = k) :
    ∃ out : List (Graph C V T), out.Nodup ∧ out.length = k ∧ ∀ G, G ∈ out ↔ G ∈ M.sem := by
  obtain ⟨h1, h2⟩ := enumC_spec hc ht htn hinit (boundedBy_of_boundedC hc ht hinit hB)
  exact ⟨_, h1, by rw [List.length_map, hk], h2⟩

/-- The number of consistent graphs, from the length of `nodes`. -/
theorem valid_card {M : System C V T} {cells : List C} {toks : List T}
    (hc : ∀ c, c ∈ cells) (ht : ∀ τ, τ ∈ toks) (htn : toks.Nodup) {n k : ℕ} {s₀ : State C V}
    (hinit : M.init = {s₀}) (hB : boundedC M cells toks n s₀ = true)
    (hk : (nodes M cells toks n s₀ [] []).length = k) :
    ∃ out : List (Graph C V T), out.Nodup ∧ out.length = k ∧
      ∀ G, G ∈ out ↔ G.Valid M ∧ G.s0 = s₀ := by
  have hBd := boundedBy_of_boundedC hc ht hinit hB
  have hs₀ : s₀ ∈ M.init := by rw [hinit]; rfl
  refine ⟨(nodes M cells toks n s₀ [] []).map (gr s₀), ?_, by rw [List.length_map, hk], ?_⟩
  · refine List.Nodup.map_on ?_ ?_
    · intro ρ hρ ρ' hρ' hgr
      exact topRun_unique ((mem_nodes_nil_iff hc ht n s₀ ρ).mp hρ).2
        ((mem_nodes_nil_iff hc ht n s₀ ρ').mp hρ').2 hgr
    · have h := nodes_nodup (M := M) hc ht htn n [] [] (TopRun.nil (s := s₀))
        (topsOf_initial s₀)
      rwa [after_nil] at h
  · intro G
    rw [List.mem_map]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact ⟨gr_valid ((mem_nodes_nil_iff hc ht n s₀ ρ).mp hρ).2.isRun, gr_s0 s₀ ρ⟩
    · rintro ⟨hG, hs⟩
      obtain ⟨ρ, hρ, hgr⟩ := (topRun_existsUnique isTop_keyTop hG).exists
      rw [hs] at hρ hgr
      exact ⟨ρ, (mem_nodes_nil_iff hc ht n s₀ ρ).mpr ⟨hBd s₀ hs₀ ρ hρ.isRun, hρ⟩, hgr⟩

end Compute

end Tla
