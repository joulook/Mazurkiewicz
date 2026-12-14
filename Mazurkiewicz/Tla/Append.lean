import Mazurkiewicz.Tla.Graph

/-!
# Appending an action

Basic facts on `Graph.app` and `gr` (`tla-popl`, Definition 3.9): the new
event is new, well-formedness is kept, and the final state after an append is
the final state updated by the write map (parts of Lemma 4.1).
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

namespace Graph

variable {G : Graph C V T}

theorem mem_evsOf {τ : T} {x : TEv C V T} : x ∈ G.evsOf τ ↔ x ∈ G.E ∧ x.tok = τ := by
  classical
  simp [evsOf]

/-- In a well-formed graph, the index of an event is smaller than the number
of events of its token. -/
theorem Wf.idx_lt (hW : G.Wf) {e : TEv C V T} (he : e ∈ G.E) : e.idx < G.count e.tok := by
  classical
  -- the indices `0, …, e.idx` are indices of events of the token
  have hsub : (Finset.range (e.idx + 1)) ⊆ (G.evsOf e.tok).image TEv.idx := by
    intro i hi
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · obtain ⟨e', he', htok, hidx⟩ := hW.idx_dense e he i hlt
      exact Finset.mem_image.mpr ⟨e', mem_evsOf.mpr ⟨he', htok⟩, hidx⟩
    · exact Finset.mem_image.mpr ⟨e, mem_evsOf.mpr ⟨he, rfl⟩, rfl⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range] at h1
  have h2 : ((G.evsOf e.tok).image TEv.idx).card ≤ G.count e.tok := Finset.card_image_le
  omega

/-- The indices below the number of events of a token are indices of its
events. -/
theorem Wf.exists_idx (hW : G.Wf) {τ : T} {i : ℕ} (hi : i < G.count τ) :
    ∃ e ∈ G.E, e.tok = τ ∧ e.idx = i := by
  classical
  by_contra hcon
  have hsub : (G.evsOf τ).image TEv.idx ⊆ (Finset.range (G.count τ)).erase i := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hxE, hxt⟩ := mem_evsOf.mp hx
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      exact hcon ⟨x, hxE, hxt, rfl⟩
    · have := hW.idx_lt hxE
      rw [hxt] at this
      exact Finset.mem_range.mpr this
  have hcard : ((G.evsOf τ).image TEv.idx).card = G.count τ := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    obtain ⟨hxE, hxt⟩ := mem_evsOf.mp hx
    obtain ⟨hyE, hyt⟩ := mem_evsOf.mp hy
    exact hW.idx_inj x hxE y hyE (hxt.trans hyt.symm) hxy
  have h1 := Finset.card_le_card hsub
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range] at h1
  omega

/-- The event that an append adds is not an event of the graph. -/
theorem Wf.newEv_notMem (hW : G.Wf) (a : Action C V T) : G.newEv a ∉ G.E := by
  intro h
  have h1 := hW.idx_lt h
  have h2 : (G.newEv a).idx = G.count (G.newEv a).tok := rfl
  omega

@[simp] theorem newEv_tok (a : Action C V T) : (G.newEv a).tok = a.tok := rfl
@[simp] theorem newEv_idx (a : Action C V T) : (G.newEv a).idx = G.count a.tok := rfl
@[simp] theorem newEv_rd (a : Action C V T) : (G.newEv a).rd = a.rd := rfl
@[simp] theorem newEv_wr (a : Action C V T) : (G.newEv a).wr = a.wr := rfl
@[simp] theorem newEv_act (a : Action C V T) : (G.newEv a).act = a := rfl

@[simp] theorem app_s0 (a : Action C V T) : (G.app a).s0 = G.s0 := rfl

theorem mem_app_E {a : Action C V T} {x : TEv C V T} :
    x ∈ (G.app a).E ↔ x = G.newEv a ∨ x ∈ G.E := by
  classical
  simp [app]

theorem app_rf_new_of_mem {a : Action C V T} {c : C} (hc : c ∈ dom a.rd) :
    (G.app a).rf (G.newEv a) c = some (G.last c) := by
  classical
  simp [app, hc]

theorem app_rf_new_of_notMem {a : Action C V T} {c : C} (hc : c ∉ dom a.rd) :
    (G.app a).rf (G.newEv a) c = none := by
  classical
  simp [app, hc]

theorem app_rf_old {a : Action C V T} {x : TEv C V T} (hx : x ≠ G.newEv a) (c : C) :
    (G.app a).rf x c = G.rf x c := by
  classical
  simp [app, hx]

theorem app_co_of_mem {a : Action C V T} {c : C} (hc : c ∈ dom a.wr) :
    (G.app a).co c = G.co c ++ [G.newEv a] := by
  classical
  simp [app, hc]

theorem app_co_of_notMem {a : Action C V T} {c : C} (hc : c ∉ dom a.wr) :
    (G.app a).co c = G.co c := by
  classical
  simp [app, hc]

/-- An append keeps the conditions of Definition 3.2. -/
theorem Wf.app (hW : G.Wf) (a : Action C V T) : (G.app a).Wf := by
  classical
  have hnew := hW.newEv_notMem a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- idx_inj
    intro e he e' he' htok hidx
    rcases mem_app_E.mp he with rfl | he <;> rcases mem_app_E.mp he' with rfl | he'
    · rfl
    · exfalso
      have h1 := hW.idx_lt he'
      rw [← htok, newEv_tok] at h1
      rw [newEv_idx] at hidx
      omega
    · exfalso
      have h1 := hW.idx_lt he
      rw [htok, newEv_tok] at h1
      rw [newEv_idx] at hidx
      omega
    · exact hW.idx_inj e he e' he' htok hidx
  · -- idx_dense
    intro e he i hi
    rcases mem_app_E.mp he with rfl | he
    · rw [newEv_idx] at hi
      obtain ⟨e', he', h1, h2⟩ := hW.exists_idx hi
      exact ⟨e', mem_app_E.mpr (Or.inr he'), h1, h2⟩
    · obtain ⟨e', he', h1, h2⟩ := hW.idx_dense e he i hi
      exact ⟨e', mem_app_E.mpr (Or.inr he'), h1, h2⟩
  · -- rf_dom
    intro e c
    by_cases he : e = G.newEv a
    · subst he
      constructor
      · rintro ⟨w, hw⟩
        by_cases hc : c ∈ dom a.rd
        · exact ⟨mem_app_E.mpr (Or.inl rfl), hc⟩
        · rw [app_rf_new_of_notMem hc] at hw
          cases hw
      · rintro ⟨-, hc⟩
        exact ⟨G.last c, app_rf_new_of_mem hc⟩
    · rw [app_rf_old he, hW.rf_dom, mem_app_E]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 he
        · exact ⟨h1, h2⟩
  · -- rf_src
    intro e c w hw
    by_cases he : e = G.newEv a
    · subst he
      by_cases hc : c ∈ dom a.rd
      · rw [app_rf_new_of_mem hc, Option.some.injEq] at hw
        -- the last writer of `c` is a member of `co c`
        have hmem : w ∈ G.co c := by
          unfold Graph.last lastSrc at hw
          cases hl : (G.co c).getLast? with
          | none => rw [hl] at hw; cases hw
          | some x =>
            rw [hl] at hw
            cases hw
            exact List.mem_of_getLast? hl
        obtain ⟨h1, h2⟩ := (hW.co_mem c w).mp hmem
        exact ⟨mem_app_E.mpr (Or.inr h1), h2⟩
      · rw [app_rf_new_of_notMem hc] at hw
        cases hw
    · rw [app_rf_old he] at hw
      obtain ⟨h1, h2⟩ := hW.rf_src e c w hw
      exact ⟨mem_app_E.mpr (Or.inr h1), h2⟩
  · -- co_nodup
    intro c
    by_cases hc : c ∈ dom a.wr
    · rw [app_co_of_mem hc]
      refine List.Nodup.append (hW.co_nodup c) (List.nodup_singleton _) ?_
      intro x hx hx'
      rw [List.mem_singleton] at hx'
      subst hx'
      exact hnew ((hW.co_mem c _).mp hx).1
    · rw [app_co_of_notMem hc]
      exact hW.co_nodup c
  · -- co_mem
    intro c w
    by_cases hc : c ∈ dom a.wr
    · rw [app_co_of_mem hc, List.mem_append, List.mem_singleton, hW.co_mem, mem_app_E]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨Or.inr h1, h2⟩
        · exact ⟨Or.inl rfl, hc⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨h1, h2⟩
    · rw [app_co_of_notMem hc, hW.co_mem, mem_app_E]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 hc
        · exact ⟨h1, h2⟩

/-- The final state after an append (part of Lemma 4.1). -/
theorem final_app (a : Action C V T) : (G.app a).final = upd G.final a.wr := by
  classical
  funext c
  unfold final Graph.last
  by_cases hc : c ∈ dom a.wr
  · obtain ⟨v, hv⟩ := hc
    rw [app_co_of_mem ⟨v, hv⟩, upd_of_some hv]
    simp [lastSrc, srcVal, hv]
  · rw [app_co_of_notMem hc, upd_of_notMem hc]
    cases h : lastSrc (G.co c) with
    | init => rfl
    | ev w => rfl

end Graph

theorem Graph.initial_wf (s : State C V) : (Graph.initial s : Graph C V T).Wf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Graph.initial]

@[simp] theorem gr_nil (s : State C V) : gr s ([] : List (Action C V T)) = Graph.initial s := rfl

theorem gr_append_singleton (s : State C V) (σ : List (Action C V T)) (a : Action C V T) :
    gr s (σ ++ [a]) = (gr s σ).app a := by
  simp [gr, List.foldl_append]

/-- The graph of a word is well-formed. -/
theorem gr_wf (s : State C V) (σ : List (Action C V T)) : (gr s σ).Wf := by
  induction σ using List.reverseRecOn with
  | nil => exact Graph.initial_wf s
  | append_singleton σ a ih =>
    rw [gr_append_singleton]
    exact ih.app a

@[simp] theorem gr_s0 (s : State C V) (σ : List (Action C V T)) : (gr s σ).s0 = s := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton σ a ih => rw [gr_append_singleton, Graph.app_s0, ih]

/-- The final state of the graph of a word is the state after the word. -/
theorem gr_final (s : State C V) (σ : List (Action C V T)) : (gr s σ).final = after s σ := by
  induction σ using List.reverseRecOn with
  | nil =>
    funext c
    simp [Graph.final, Graph.last, Graph.lastSrc, Graph.srcVal, Graph.initial]
  | append_singleton σ a ih =>
    rw [gr_append_singleton, Graph.final_app, ih, after_append]
    rfl

end Tla
