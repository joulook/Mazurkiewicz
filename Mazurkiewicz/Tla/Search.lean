import Mazurkiewicz.Tla.States

/-!
# Search steps

`tla-popl`, Section 7.3: configurations, the search steps (App) and (Ins)
(Definition 7.8), every visited graph is consistent and the (App) steps visit
every consistent graph (Proposition 7.9), and completeness with one appended
token (Proposition 7.10).

A configuration is a pair of a graph and the list of its events in the order
of addition. The text requires the graph to be consistent; here this is a
property of the configurations that are reached (`reach_valid`). A strategy is
a relation on configurations that is contained in the search steps.
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

open Relation

namespace Graph

variable {G : Graph C V T}

/-- The old events of an append are prefix-closed, and the restriction to
them is the old graph. -/
theorem Wf.restrict_app_self (hW : G.Wf) (a : Action C V T) :
    (G.app a).restrict G.E = G ∧ (G.app a).IsDown G.E := by
  obtain ⟨D₀, hD₀, h0⟩ := hW.isPrefix_app a
  have hE : D₀ = G.E := (congrArg Graph.E h0).symm
  subst hE
  exact ⟨h0.symm, hD₀⟩

/-- (App) is the instance `D = G.E` of (Ins). -/
theorem Wf.ins_univ (hW : G.Wf) (a : Action C V T) : G.ins G.E a (G.kept G.E a) = G.app a := by
  have hk : G.kept G.E a = G.E :=
    kept_eq_of_removed_eq_empty
      (Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
        (mem_removed.mp hx).2.1 (mem_removed.mp hx).1)
  rw [hk, ins_self, hW.restrict_self]

end Graph

/-- A configuration: a graph and its events in the order of addition. -/
abbrev Config (C V T : Type*) := Graph C V T × List (TEv C V T)

open Classical in
/-- The search steps of Definition 7.8. -/
inductive SStep (M : System C V T) : Config C V T → Config C V T → Prop
  /-- (App): append an action at the final state -/
  | app {G : Graph C V T} {L : List (TEv C V T)} {a : Action C V T} :
      M.IsAct G.final a → SStep M (G, L) (G.app a, L ++ [G.newEv a])
  /-- (Ins): insert an action at a prefix-closed set -/
  | ins {G : Graph C V T} {L : List (TEv C V T)} {D : Finset (TEv C V T)} {a : Action C V T} :
      G.IsDown D → M.IsAct (G.restrict D).final a →
      SStep M (G, L)
        (G.ins D a (G.kept D a), L.filter (· ∈ G.kept D a) ++ [(G.restrict D).newEv a])

/-- A graph is visited from `s` by a strategy `S`. -/
def Visited (S : Config C V T → Config C V T → Prop) (s : State C V) (G : Graph C V T) : Prop :=
  ∃ L, ReflTransGen S (Graph.initial s, []) (G, L)

/-- Proposition 7.9, first claim: every configuration reached by search steps
has a consistent graph with the given initial state, and its list lists the
events of the graph once. -/
theorem reach_valid {M : System C V T} {S : Config C V T → Config C V T → Prop}
    (hS : ∀ c c', S c c' → SStep M c c') {s : State C V} {c : Config C V T}
    (h : ReflTransGen S (Graph.initial s, []) c) :
    c.1.Valid M ∧ c.1.s0 = s ∧ c.2.Nodup ∧ ∀ e, e ∈ c.2 ↔ e ∈ c.1.E := by
  classical
  induction h with
  | refl =>
    exact ⟨Graph.initial_valid M s, rfl, List.nodup_nil, fun e => by simp [Graph.initial]⟩
  | tail _ hstep ih =>
    obtain ⟨hV, hs, hnd, hmem⟩ := ih
    cases hS _ _ hstep with
    | @app G L a ha =>
      have hV' : G.Valid M := hV
      have hmem' : ∀ e, e ∈ L ↔ e ∈ G.E := hmem
      have hnd' : L.Nodup := hnd
      have hnew : G.newEv a ∉ L := fun h => hV'.wf.newEv_notMem a ((hmem' _).mp h)
      change (G.app a).Valid M ∧ (G.app a).s0 = s ∧ (L ++ [G.newEv a]).Nodup ∧
        ∀ e, e ∈ L ++ [G.newEv a] ↔ e ∈ (G.app a).E
      refine ⟨(hV'.app ha).1, hs, ?_, fun e => ?_⟩
      · refine List.Nodup.append hnd' (List.nodup_singleton _) ?_
        intro x hx hx'
        rw [List.mem_singleton] at hx'
        exact hnew (hx' ▸ hx)
      · rw [List.mem_append, List.mem_singleton, Graph.mem_app_E, hmem']
        exact or_comm
    | @ins G L D a hD ha =>
      have hV' : G.Valid M := hV
      have hmem' : ∀ e, e ∈ L ↔ e ∈ G.E := hmem
      have hnd' : L.Nodup := hnd
      have hnot := Graph.newEv_notMem_kept (a := a) hV'.wf hD
      change (G.ins D a (G.kept D a)).Valid M ∧ (G.ins D a (G.kept D a)).s0 = s ∧
        (L.filter (· ∈ G.kept D a) ++ [(G.restrict D).newEv a]).Nodup ∧
        ∀ e, e ∈ L.filter (· ∈ G.kept D a) ++ [(G.restrict D).newEv a] ↔
          e ∈ insert ((G.restrict D).newEv a) (G.kept D a)
      refine ⟨(Graph.insertion hV' hD ha).2.2.1, hs, ?_, fun e => ?_⟩
      · refine List.Nodup.append (hnd'.filter _) (List.nodup_singleton _) ?_
        intro x hx hx'
        rw [List.mem_singleton] at hx'
        have hxK : x ∈ G.kept D a := by simpa using (List.mem_filter.mp hx).2
        exact hnot (hx' ▸ hxK)
      · rw [List.mem_append, List.mem_filter, List.mem_singleton, hmem', Finset.mem_insert]
        constructor
        · rintro (⟨-, h⟩ | h)
          · exact Or.inr (by simpa using h)
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl ⟨(Graph.mem_kept.mp h).1, by simpa using h⟩

/-- The strategy of all (App) steps. -/
inductive AppStep (M : System C V T) : Config C V T → Config C V T → Prop
  | app {G : Graph C V T} {L : List (TEv C V T)} {a : Action C V T} :
      M.IsAct G.final a → AppStep M (G, L) (G.app a, L ++ [G.newEv a])

theorem AppStep.sStep {M : System C V T} {c c' : Config C V T} (h : AppStep M c c') :
    SStep M c c' := by
  cases h with
  | app ha => exact SStep.app ha

/-- Proposition 7.9, second claim: the strategy of all (App) steps visits every
consistent graph. -/
theorem visited_appStep {M : System C V T} {G : Graph C V T} (hG : G.Valid M) :
    Visited (AppStep M) G.s0 G := by
  have key : ∀ (s : State C V) (G : Graph C V T), Built M s G → Visited (AppStep M) s G := by
    intro s G h
    induction h with
    | init => exact ⟨[], ReflTransGen.refl⟩
    | app _ ha ih =>
      obtain ⟨L, hL⟩ := ih
      exact ⟨_, ReflTransGen.tail hL (AppStep.app ha)⟩
  exact key _ _ hG.built

/-! ### Proposition 7.10 -/

open Classical in
/-- The strategy of Proposition 7.10: the (App) steps of the token `next G`, and
all (Ins) steps at a set of events other than the set of all events. The
selector `next` is partial, as in the text: it needs a value only at the
consistent graphs that are not complete. -/
inductive NStep (M : System C V T) (next : Graph C V T → Option T) :
    Config C V T → Config C V T → Prop
  | app {G : Graph C V T} {L : List (TEv C V T)} {a : Action C V T} :
      M.IsAct G.final a → next G = some a.tok →
      NStep M next (G, L) (G.app a, L ++ [G.newEv a])
  | ins {G : Graph C V T} {L : List (TEv C V T)} {D : Finset (TEv C V T)} {a : Action C V T} :
      G.IsDown D → D ≠ G.E → M.IsAct (G.restrict D).final a →
      NStep M next (G, L)
        (G.ins D a (G.kept D a), L.filter (· ∈ G.kept D a) ++ [(G.restrict D).newEv a])

theorem NStep.sStep {M : System C V T} {next : Graph C V T → Option T} {c c' : Config C V T}
    (h : NStep M next c c') : SStep M c c' := by
  cases h with
  | app ha _ => exact SStep.app ha
  | ins hD _ ha => exact SStep.ins hD ha

open Classical in
/-- The invariant of the proof of Proposition 7.10: from a reached graph that
agrees with the target on a set that is prefix-closed in both, the target is
reached. -/
theorem nstep_reach_aux {M : System C V T} {next : Graph C V T → Option T}
    (hnext : ∀ G, G.Valid M → ¬ G.Complete M → ∃ τ, next G = some τ ∧ M.Eligible τ G.final)
    {Tg : Graph C V T} (hT : Tg.Complete M) :
    ∀ (n : ℕ) (G : Graph C V T) (L : List (TEv C V T)) (D : Finset (TEv C V T)),
      ReflTransGen (NStep M next) (Graph.initial Tg.s0, []) (G, L) → G.IsDown D →
      Tg.IsDown D → G.restrict D = Tg.restrict D → (Tg.E \ D).card = n →
      ∃ L', ReflTransGen (NStep M next) (Graph.initial Tg.s0, []) (Tg, L') := by
  classical
  intro n
  induction n with
  | zero =>
    intro G L D hR hGD hTD hEq hcard
    have hGV : G.Valid M := (reach_valid (fun _ _ h => h.sStep) hR).1
    have hDT : D = Tg.E :=
      Finset.Subset.antisymm hTD.1
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
    have hGE : G.E = D := by
      by_contra hne
      have hnon : (G.E \ D).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h0) hGD.1)
      obtain ⟨x, hx, hmin⟩ := hGV.cons.c1.swap.exists_maximal (G.E \ D) hnon
      obtain ⟨hxE, hxD⟩ := Finset.mem_sdiff.mp hx
      have hmin' : ∀ y, G.base y x → y ∈ D := by
        intro y hy
        by_contra hyD
        exact hmin y (Finset.mem_sdiff.mpr ⟨(hGV.wf.base_mem hy).1, hyD⟩) hy
      have hact := Graph.isAct_restrict hGV hGD hxE hxD hmin'
      rw [hEq, hDT, hT.1.wf.restrict_self] at hact
      exact hT.2 x.tok ⟨x.act, rfl, hact⟩
    have hGT : G = Tg := by
      have h1 := hGV.wf.restrict_self
      rw [hGE, hEq, hDT, hT.1.wf.restrict_self] at h1
      exact h1.symm
    exact ⟨L, hGT ▸ hR⟩
  | succ n ih =>
    intro G L D hR hGD hTD hEq hcard
    have hGV : G.Valid M := (reach_valid (fun _ _ h => h.sStep) hR).1
    have hnon : (Tg.E \ D).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he, hmin⟩ := hT.1.cons.c1.swap.exists_maximal (Tg.E \ D) hnon
    obtain ⟨heE, heD⟩ := Finset.mem_sdiff.mp he
    have hmin' : ∀ y, Tg.base y e → y ∈ D := by
      intro y hy
      by_contra hyD
      exact hmin y (Finset.mem_sdiff.mpr ⟨(hT.1.wf.base_mem hy).1, hyD⟩) hy
    have hact : M.IsAct (Tg.restrict D).final e.act :=
      Graph.isAct_restrict hT.1 hTD heE heD hmin'
    have happ : (Tg.restrict D).app e.act = Tg.restrict (insert e D) :=
      Graph.restrict_app hT.1.wf hTD heE heD hmin'
    have hnew : (Tg.restrict D).newEv e.act = e := Graph.restrict_newEv hT.1.wf hTD heE heD hmin'
    rw [← hEq] at hact happ hnew
    -- a reached graph in which `D` is not the set of all events
    obtain ⟨G₁, L₁, hR₁, hG₁D, hEq₁, hne₁⟩ : ∃ G₁ L₁,
        ReflTransGen (NStep M next) (Graph.initial Tg.s0, []) (G₁, L₁) ∧ G₁.IsDown D ∧
          G₁.restrict D = G.restrict D ∧ D ≠ G₁.E := by
      by_cases hDE : D = G.E
      · have hGfin : (G.restrict D).final = G.final := by rw [hDE, hGV.wf.restrict_self]
        have hnc : ¬ G.Complete M := fun hc => hc.2 e.tok ⟨e.act, rfl, hGfin ▸ hact⟩
        obtain ⟨τ, hτ, a', ha't, ha'⟩ := hnext G hGV hnc
        have hτ' : next G = some a'.tok := by rw [ha't]; exact hτ
        obtain ⟨h1, h2⟩ := hGV.wf.restrict_app_self a'
        refine ⟨G.app a', L ++ [G.newEv a'], ReflTransGen.tail hR (NStep.app ha' hτ'), ?_, ?_, ?_⟩
        · rw [hDE]
          exact h2
        · rw [hDE, h1, hGV.wf.restrict_self]
        · intro h
          have hmem : G.newEv a' ∈ (G.app a').E := Graph.mem_app_E.mpr (Or.inl rfl)
          rw [← h, hDE] at hmem
          exact hGV.wf.newEv_notMem a' hmem
      · exact ⟨G, L, hR, hGD, rfl, hDE⟩
    have hG₁V : G₁.Valid M := (reach_valid (fun _ _ h => h.sStep) hR₁).1
    rw [← hEq₁] at hact happ hnew
    obtain ⟨-, -, -, hS⟩ := Graph.insertion hG₁V hG₁D hact
    have hRH := ReflTransGen.tail hR₁ (NStep.ins (L := L₁) hG₁D hne₁ hact)
    obtain ⟨D₁, hD₁, h1⟩ := hS.pre
    have hD₁eq : D₁ = insert e D := by
      have h2 := congrArg Graph.E h1
      change insert ((G₁.restrict D).newEv e.act) D = D₁ at h2
      rw [hnew] at h2
      exact h2.symm
    subst hD₁eq
    refine ih _ _ (insert e D) hRH hD₁ ?_ ?_ ?_
    · refine ⟨fun y hy => ?_, fun y z hyz hz => ?_⟩
      · rcases Finset.mem_insert.mp hy with h | h
        · exact h ▸ heE
        · exact hTD.1 h
      · have hz' : z ∈ insert e D := hz
        refine Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr ?_))
        rcases Finset.mem_insert.mp hz' with h | h
        · exact hmin' y (h ▸ hyz)
        · exact hTD.2 hyz h
    · rw [← h1, happ]
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem he]
      omega

/-- Proposition 7.10 (completeness with one appended token): the strategy of
the (App) steps of `next` and of all (Ins) steps at a proper set of events
visits every graph of the semantics. -/
theorem visited_nstep {M : System C V T} {next : Graph C V T → Option T}
    (hnext : ∀ G, G.Valid M → ¬ G.Complete M → ∃ τ, next G = some τ ∧ M.Eligible τ G.final)
    {Tg : Graph C V T} (hT : Tg.Complete M) : Visited (NStep M next) Tg.s0 Tg := by
  classical
  have hD : (Graph.initial Tg.s0 : Graph C V T).IsDown ∅ :=
    ⟨Finset.empty_subset _, fun _ _ _ h => absurd h (by simp)⟩
  have hTD : Tg.IsDown ∅ := ⟨Finset.empty_subset _, fun _ _ _ h => absurd h (by simp)⟩
  refine nstep_reach_aux hnext hT _ (Graph.initial Tg.s0) [] ∅ ReflTransGen.refl hD hTD ?_ rfl
  rw [Graph.restrict_empty, Graph.restrict_empty]
  rfl

end Tla
