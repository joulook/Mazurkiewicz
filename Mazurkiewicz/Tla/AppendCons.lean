import Mazurkiewicz.Tla.Append

/-!
# An append keeps consistency

`tla-popl`, Lemma 4.1: if `a` is an action of `M` at the final state of a
consistent graph `G`, then `G ⊕ a` is consistent, `G` is a prefix of it, and
its final state is `final(G)[ω]`. The statement is for every well-formed
consistent graph; the text states it for the graph of a run.

The core is that every pair of the relations of `G ⊕ a` that is not a pair of
`G` ends in the new event, and no pair starts there.
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

/-! ### Two facts on `takeWhile` -/

theorem takeWhile_append_of_stop {α : Type*} {p : α → Bool} {l l' : List α} {x : α}
    (hx : x ∈ l) (hp : p x = false) : (l ++ l').takeWhile p = l.takeWhile p := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    by_cases hy : p y = true
    · rcases List.mem_cons.mp hx with rfl | hx'
      · rw [hp] at hy; cases hy
      · simp [hy, ih hx']
    · simp [hy]

theorem takeWhile_append_of_all {α : Type*} {p : α → Bool} {l l' : List α}
    (h : ∀ y ∈ l, p y = true) : (l ++ l').takeWhile p = l ++ l'.takeWhile p := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have hy := h y List.mem_cons_self
    simp [hy, ih fun z hz => h z (List.mem_cons_of_mem _ hz)]

namespace Graph

variable {G : Graph C V T}

/-! ### The last element of a coherence list -/

theorem lastSrc_eq_init_iff {l : List (TEv C V T)} : lastSrc l = .init ↔ l = [] := by
  unfold lastSrc
  cases h : l.getLast? with
  | none => simpa using List.getLast?_eq_none_iff.mp h
  | some w =>
    constructor
    · intro h'; cases h'
    · rintro rfl; cases h

theorem lastSrc_eq_ev {l : List (TEv C V T)} {w : TEv C V T} (h : lastSrc l = .ev w) :
    ∃ hne : l ≠ [], l.getLast hne = w := by
  unfold lastSrc at h
  cases hl : l.getLast? with
  | none => rw [hl] at h; cases h
  | some x =>
    rw [hl] at h
    cases h
    have hne : l ≠ [] := by rintro rfl; cases hl
    refine ⟨hne, ?_⟩
    rw [List.getLast?_eq_some_getLast hne] at hl
    exact Option.some.inj hl

@[simp] theorem lastSrc_append_singleton (l : List (TEv C V T)) (x : TEv C V T) :
    lastSrc (l ++ [x]) = .ev x := by
  simp [lastSrc]

/-! ### The relations relate events of the graph -/

theorem Wf.base_mem (hW : G.Wf) {x y : TEv C V T} (h : G.base x y) : x ∈ G.E ∧ y ∈ G.E := by
  rcases h with h | ⟨c, h | h | h⟩
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨(hW.rf_src y c x h).1, ((hW.rf_dom y c).mp ⟨_, h⟩).1⟩
  · exact ⟨((hW.co_mem c x).mp h.1).1, ((hW.co_mem c y).mp h.2.1).1⟩
  · obtain ⟨-, hy, hrf⟩ := h
    refine ⟨?_, ((hW.co_mem c y).mp hy).1⟩
    rcases hrf with hrf | ⟨w₀, hrf, -⟩
    · exact ((hW.rf_dom x c).mp ⟨_, hrf⟩).1
    · exact ((hW.rf_dom x c).mp ⟨_, hrf⟩).1

/-! ### The relations of an append -/

theorem Wf.newEv_notMem_co (hW : G.Wf) (a : Action C V T) (c : C) : G.newEv a ∉ G.co c :=
  fun h => hW.newEv_notMem a ((hW.co_mem c _).mp h).1

/-- A member of a coherence list of `G ⊕ a` other than the new event is a
member of the list of `G`. -/
theorem mem_co_of_mem_app_co {a : Action C V T} {c : C} {y : TEv C V T}
    (h : y ∈ (G.app a).co c) (hy : y ≠ G.newEv a) : y ∈ G.co c := by
  by_cases hc : c ∈ dom a.wr
  · rw [app_co_of_mem hc, List.mem_append, List.mem_singleton] at h
    exact h.resolve_right hy
  · rwa [app_co_of_notMem hc] at h

/-- Coherence pairs of `G ⊕ a` between events other than the new one are
pairs of `G`. -/
theorem coRel_of_app_coRel (hW : G.Wf) {a : Action C V T} {c : C} {x y : TEv C V T}
    (h : (G.app a).coRel c x y) (hy : y ≠ G.newEv a) : G.coRel c x y := by
  classical
  have h' : ((G.app a).co c).Before x y := h
  change (G.co c).Before x y
  by_cases hc : c ∈ dom a.wr
  · rw [app_co_of_mem hc, List.before_append_singleton_iff (hW.newEv_notMem_co a c)] at h'
    rcases h' with h' | ⟨-, h'⟩
    · exact h'
    · exact absurd h' hy
  · rwa [app_co_of_notMem hc] at h'

/-- The new event has no from-read successor other than itself. -/
theorem app_not_frRel_new (hW : G.Wf) {a : Action C V T} {c : C} {y : TEv C V T} :
    ¬ (G.app a).frRel c (G.newEv a) y := by
  classical
  rintro ⟨hne, hmem, hrf⟩
  have hy : y ∈ G.co c := mem_co_of_mem_app_co hmem (Ne.symm hne)
  by_cases hc : c ∈ dom a.rd
  · rw [app_rf_new_of_mem hc] at hrf
    rcases hrf with hrf | ⟨w₀, hrf, hb⟩
    · have h1 : G.last c = .init := Option.some.inj hrf
      have h2 : G.co c = [] := lastSrc_eq_init_iff.mp h1
      rw [h2] at hy
      cases hy
    · have h1 : G.last c = .ev w₀ := Option.some.inj hrf
      obtain ⟨hne', hlast⟩ := lastSrc_eq_ev h1
      have hb' : (G.co c).Before w₀ y := coRel_of_app_coRel hW hb (Ne.symm hne)
      rw [← hlast] at hb'
      exact List.not_before_getLast (hW.co_nodup c) hne' y hb'
  · rw [app_rf_new_of_notMem hc] at hrf
    rcases hrf with hrf | ⟨w₀, hrf, -⟩ <;> cases hrf

/-- No pair of the relations of `G ⊕ a` starts at the new event. -/
theorem app_not_base_new (hW : G.Wf) {a : Action C V T} {y : TEv C V T} :
    ¬ (G.app a).base (G.newEv a) y := by
  classical
  have hnew := hW.newEv_notMem a
  rintro (h | ⟨c, h | h | h⟩)
  · -- program order
    obtain ⟨-, hy, htok, hidx⟩ := h
    rcases mem_app_E.mp hy with rfl | hy
    · exact Nat.lt_irrefl _ hidx
    · have h1 := hW.idx_lt hy
      rw [← htok, newEv_tok] at h1
      rw [newEv_idx] at hidx
      omega
  · -- reads-from
    have h' : (G.app a).rf y c = some (.ev (G.newEv a)) := h
    by_cases hy : y = G.newEv a
    · subst hy
      by_cases hc : c ∈ dom a.rd
      · rw [app_rf_new_of_mem hc] at h'
        have h1 : G.last c = .ev (G.newEv a) := Option.some.inj h'
        obtain ⟨hne, hlast⟩ := lastSrc_eq_ev h1
        exact hW.newEv_notMem_co a c (hlast ▸ List.getLast_mem hne)
      · rw [app_rf_new_of_notMem hc] at h'
        cases h'
    · rw [app_rf_old hy] at h'
      exact hnew (hW.rf_src y c _ h').1
  · -- coherence
    have h' : ((G.app a).co c).Before (G.newEv a) y := h
    by_cases hc : c ∈ dom a.wr
    · rw [app_co_of_mem hc, List.before_append_singleton_iff (hW.newEv_notMem_co a c)] at h'
      rcases h' with h' | ⟨h', -⟩
      · exact hW.newEv_notMem_co a c h'.1
      · exact hW.newEv_notMem_co a c h'
    · rw [app_co_of_notMem hc] at h'
      exact hW.newEv_notMem_co a c h'.1
  · exact app_not_frRel_new hW h

/-- Every pair of the relations of `G ⊕ a` is a pair of `G` or ends in the
new event. -/
theorem app_base (hW : G.Wf) {a : Action C V T} {x y : TEv C V T}
    (h : (G.app a).base x y) : G.base x y ∨ y = G.newEv a := by
  classical
  by_cases hy : y = G.newEv a
  · exact Or.inr hy
  left
  have hx : x ≠ G.newEv a := by
    rintro rfl
    exact app_not_base_new hW h
  rcases h with h | ⟨c, h | h | h⟩
  · obtain ⟨hxE, hyE, htok, hidx⟩ := h
    exact Or.inl ⟨(mem_app_E.mp hxE).resolve_left hx, (mem_app_E.mp hyE).resolve_left hy,
      htok, hidx⟩
  · have h' : (G.app a).rf y c = some (.ev x) := h
    rw [app_rf_old hy] at h'
    exact Or.inr ⟨c, Or.inl h'⟩
  · exact Or.inr ⟨c, Or.inr (Or.inl (coRel_of_app_coRel hW h hy))⟩
  · obtain ⟨hne, hmem, hrf⟩ := h
    rw [app_rf_old hx] at hrf
    refine Or.inr ⟨c, Or.inr (Or.inr ⟨hne, mem_co_of_mem_app_co hmem hy, ?_⟩)⟩
    rcases hrf with hrf | ⟨w₀, hrf, hb⟩
    · exact Or.inl hrf
    · exact Or.inr ⟨w₀, hrf, coRel_of_app_coRel hW hb hy⟩

/-- (C1) is kept by an append. -/
theorem app_acyclic (hW : G.Wf) (h : Maz.Acyclic G.base) (a : Action C V T) :
    Maz.Acyclic (G.app a).base :=
  h.of_sink (fun _ _ hxy => app_base hW hxy) fun _ => app_not_base_new hW

/-! ### Predecessors in an append -/

theorem srcVal_app (a : Action C V T) (c : C) (w : Src C V T) :
    (G.app a).srcVal c w = G.srcVal c w := by
  cases w <;> rfl

/-- The predecessor of the new event at a cell is the last writer of `G`. -/
theorem pred_app_new (hW : G.Wf) (a : Action C V T) (c : C) :
    (G.app a).pred c (G.newEv a) = G.last c := by
  classical
  unfold pred Graph.last
  have hall : ∀ y ∈ G.co c, decide (y ≠ G.newEv a) = true := by
    intro y hy
    have : y ≠ G.newEv a := fun h => hW.newEv_notMem_co a c (h ▸ hy)
    simp [this]
  by_cases hc : c ∈ dom a.wr
  · rw [app_co_of_mem hc, takeWhile_append_of_all hall]
    simp
  · rw [app_co_of_notMem hc]
    have h := takeWhile_append_of_all (l' := []) hall
    simp only [List.append_nil, List.takeWhile_nil] at h
    rw [h]

/-- The predecessor of an old writer is unchanged. -/
theorem pred_app_old {a : Action C V T} {c : C} {x : TEv C V T} (hx : x ∈ G.co c) :
    (G.app a).pred c x = G.pred c x := by
  classical
  unfold pred
  by_cases hc : c ∈ dom a.wr
  · rw [app_co_of_mem hc, takeWhile_append_of_stop hx (by simp)]
  · rw [app_co_of_notMem hc]

/-! ### Lemma 4.1 -/

/-- `G` is a prefix of `G ⊕ a`. -/
theorem Wf.isPrefix_app (hW : G.Wf) (a : Action C V T) : G.IsPrefix (G.app a) := by
  classical
  have hnew := hW.newEv_notMem a
  refine ⟨G.E, ⟨fun x hx => mem_app_E.mpr (Or.inr hx), ?_⟩, ?_⟩
  · intro x y hxy hy
    have hy' : y ∈ G.E := hy
    rcases app_base hW hxy with h | h
    · exact (hW.base_mem h).1
    · exact absurd (h ▸ hy') hnew
  · apply Graph.ext
    · rfl
    · rfl
    · funext x c
      by_cases hx : x ∈ G.E
      · have hne : x ≠ G.newEv a := fun h => hnew (h ▸ hx)
        simp [restrict, hx, app_rf_old hne]
      · have hnone : G.rf x c = none := by
          cases h : G.rf x c with
          | none => rfl
          | some w => exact absurd ((hW.rf_dom x c).mp ⟨w, h⟩).1 hx
        simp [restrict, hx, hnone]
    · funext c
      have hall : (G.co c).filter (fun y => decide (y ∈ G.E)) = G.co c := by
        apply List.filter_eq_self.mpr
        intro y hy
        simpa using ((hW.co_mem c y).mp hy).1
      by_cases hc : c ∈ dom a.wr
      · simp [restrict, app_co_of_mem hc, List.filter_append, hall, hnew]
      · simp [restrict, app_co_of_notMem hc, hall]

/-- Lemma 4.1: an append of an action at the final state keeps consistency. -/
theorem Cons.app {M : System C V T} (hW : G.Wf) (hG : G.Cons M) {a : Action C V T}
    (ha : M.IsAct G.final a) : (G.app a).Cons M := by
  classical
  have hnew := hW.newEv_notMem a
  refine ⟨app_acyclic hW hG.c1 a, ?_, ?_, ?_⟩
  · -- (C2)
    intro x hx c v hv
    rcases mem_app_E.mp hx with rfl | hx
    · refine ⟨G.last c, app_rf_new_of_mem ⟨v, hv⟩, ?_⟩
      rw [srcVal_app]
      exact M.fs1 ha.1 c v hv
    · have hne : x ≠ G.newEv a := fun h => hnew (h ▸ hx)
      obtain ⟨w, hw, hval⟩ := hG.c2 x hx c v hv
      exact ⟨w, by rw [app_rf_old hne]; exact hw, by rw [srcVal_app]; exact hval⟩
  · -- (C3)
    intro x hx
    rcases mem_app_E.mp hx with rfl | hx
    · exact ⟨G.final, ha.1⟩
    · exact hG.c3 x hx
  · -- (C4)
    intro x hx
    rcases mem_app_E.mp hx with rfl | hx
    · have h2 : ∃ c v, a.wr c = some v ∧ G.final c ≠ v := by
        by_contra hcon
        apply ha.2
        intro c v hv
        by_contra hne
        exact hcon ⟨c, v, hv, hne⟩
      obtain ⟨c, v, hv, hne⟩ := h2
      refine ⟨c, v, hv, ?_⟩
      rw [pred_app_new hW, srcVal_app]
      exact hne
    · obtain ⟨c, v, hv, hne⟩ := hG.c4 x hx
      refine ⟨c, v, hv, ?_⟩
      rw [pred_app_old ((hW.co_mem c x).mpr ⟨hx, ⟨v, hv⟩⟩), srcVal_app]
      exact hne

/-- Lemma 4.1, all parts. -/
theorem Valid.app {M : System C V T} (hG : G.Valid M) {a : Action C V T}
    (ha : M.IsAct G.final a) :
    (G.app a).Valid M ∧ G.IsPrefix (G.app a) ∧ (G.app a).final = upd G.final a.wr :=
  ⟨⟨hG.wf.app a, hG.cons.app hG.wf ha⟩, hG.wf.isPrefix_app a, final_app a⟩

end Graph

/-- The initial graph is consistent. -/
theorem Graph.initial_valid (M : System C V T) (s : State C V) :
    (Graph.initial s : Graph C V T).Valid M := by
  refine ⟨Graph.initial_wf s, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨y, hy⟩ := Maz.exists_first_of_transGen hx
    exact absurd ((Graph.initial_wf s).base_mem hy).1 (by simp [Graph.initial])
  · intro e he; simp [Graph.initial] at he
  · intro e he; simp [Graph.initial] at he
  · intro e he; simp [Graph.initial] at he

/-- Proposition 4.2, first part: the graph of a run is a consistent execution
graph, and its final state is the state after the run. -/
theorem gr_valid {M : System C V T} {s : State C V} {σ : List (Action C V T)}
    (hσ : M.IsRun s σ) : (gr s σ).Valid M := by
  induction σ using List.reverseRecOn with
  | nil => exact Graph.initial_valid M s
  | append_singleton σ a ih =>
    rw [System.isRun_append] at hσ
    obtain ⟨h1, h2⟩ := hσ
    have ha : M.IsAct (gr s σ).final a := by
      rw [gr_final]
      exact (System.isRun_cons.mp h2).1
    rw [gr_append_singleton]
    exact ((ih h1).app ha).1

end Tla
