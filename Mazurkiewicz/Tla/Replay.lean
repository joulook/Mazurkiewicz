import Mazurkiewicz.Tla.Extend

/-!
# Consistent graphs replay

`tla-popl`, Proposition 4.4 and Corollary 4.5: every linear extension of a
consistent graph, read as a word of actions, is a run from the initial state
whose graph is the given graph; hence the consistent graphs are the graphs of
runs. The proof appends the events along the linear extension, each by the
extension theorem (`Graph.isAct_restrict`, `Graph.restrict_app`); this is the
induction of the text's Lemma 4.3 in another form.
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

/-- In `l₁ ++ l₂`, an element that stands before an element of `l₁` is in `l₁`. -/
theorem mem_of_before_append {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {x y : α}
    (h : (l₁ ++ l₂).Before x y) (hy : y ∈ l₁) : x ∈ l₁ := by
  by_contra hx
  obtain ⟨-, -, hlt⟩ := h
  rw [List.idxOf_append_of_notMem hx, List.idxOf_append_of_mem hy] at hlt
  have := List.idxOf_lt_length_of_mem hy
  omega

namespace Graph

variable {G : Graph C V T}

/-- The restriction of a well-formed graph to all its events is the graph. -/
theorem Wf.restrict_self (hW : G.Wf) : G.restrict G.E = G := by
  classical
  apply Graph.ext
  · rfl
  · rfl
  · funext x c
    by_cases hx : x ∈ G.E
    · simp [restrict, hx]
    · have hnone : G.rf x c = none := by
        cases h : G.rf x c with
        | none => rfl
        | some w => exact absurd ((hW.rf_dom x c).mp ⟨w, h⟩).1 hx
      simp [restrict, hx, hnone]
  · funext c
    change (G.co c).filter (fun y => decide (y ∈ G.E)) = G.co c
    apply List.filter_eq_self.mpr
    intro y hy
    simpa using ((hW.co_mem c y).mp hy).1

open Classical in
/-- The restriction to no event is the initial graph. -/
theorem restrict_empty (G : Graph C V T) : G.restrict ∅ = Graph.initial G.s0 := by
  apply Graph.ext
  · rfl
  · rfl
  · funext x c
    simp [restrict, Graph.initial]
  · funext c
    simp [restrict, Graph.initial]

open Classical in
/-- A list that respects the relations of the graph: every initial part is
closed under predecessors. -/
theorem IsLin.isDown {L₁ L₂ : List (TEv C V T)} (hL : G.IsLin (L₁ ++ L₂)) :
    G.IsDown L₁.toFinset := by
  refine ⟨fun x hx => (hL.2.1 x).mp (List.mem_append_left _ (List.mem_toFinset.mp hx)), ?_⟩
  intro x y hxy hy
  have hy' : y ∈ L₁ := List.mem_toFinset.mp hy
  exact List.mem_toFinset.mpr (mem_of_before_append (hL.2.2 x y hxy) hy')

open Classical in
/-- Replay along a linear extension, for every initial part. -/
theorem IsLin.replay_prefix {M : System C V T} (hG : G.Valid M) :
    ∀ (L₁ L₂ : List (TEv C V T)), G.IsLin (L₁ ++ L₂) →
      M.IsRun G.s0 (L₁.map TEv.act) ∧ gr G.s0 (L₁.map TEv.act) = G.restrict L₁.toFinset := by
  intro L₁
  induction L₁ using List.reverseRecOn with
  | nil =>
    intro L₂ _
    refine ⟨trivial, ?_⟩
    simp [restrict_empty]
  | append_singleton L₁ e ih =>
    intro L₂ hL
    have hL' : G.IsLin (L₁ ++ (e :: L₂)) := by simpa using hL
    obtain ⟨hrun, hgr⟩ := ih (e :: L₂) hL'
    have hD := hL'.isDown
    have he : e ∈ G.E := (hL'.2.1 e).mp (by simp)
    have hnd : (L₁ ++ (e :: L₂)).Nodup := hL'.1
    have heD : e ∉ L₁.toFinset := by
      intro h
      have h1 : e ∈ L₁ := List.mem_toFinset.mp h
      have := List.nodup_append.mp hnd
      exact this.2.2 e h1 e List.mem_cons_self rfl
    have hmin : ∀ x, G.base x e → x ∈ L₁.toFinset := by
      intro x hx
      have hb := hL'.2.2 x e hx
      have hb' : ((L₁ ++ [e]) ++ L₂).Before x e := by simpa using hb
      have hmem := mem_of_before_append hb' (by simp)
      rcases List.mem_append.mp hmem with h | h
      · exact List.mem_toFinset.mpr h
      · rw [List.mem_singleton] at h
        exact absurd hb (h ▸ List.Before.irrefl _ _)
    have hact := isAct_restrict hG hD he heD hmin
    have happ := restrict_app hG.wf hD he heD hmin
    refine ⟨?_, ?_⟩
    · rw [List.map_append, System.isRun_append]
      refine ⟨hrun, ?_⟩
      rw [← gr_final, hgr]
      exact ⟨hact, trivial⟩
    · rw [List.map_append, List.map_singleton, gr_append_singleton, hgr, happ]
      congr 1
      ext x
      simp

/-- Proposition 4.4 (replay): every linear extension of a consistent graph is
a run from the initial state with this graph, and it ends in the final state. -/
theorem Valid.replay {M : System C V T} (hG : G.Valid M) {L : List (TEv C V T)}
    (hL : G.IsLin L) :
    M.IsRun G.s0 (L.map TEv.act) ∧ gr G.s0 (L.map TEv.act) = G ∧
      after G.s0 (L.map TEv.act) = G.final := by
  classical
  have hL' : G.IsLin (L ++ []) := by simpa using hL
  obtain ⟨hrun, hgr⟩ := IsLin.replay_prefix hG L [] hL'
  have hE : L.toFinset = G.E := by
    ext x
    rw [List.mem_toFinset]
    exact hL.2.1 x
  have hgr' : gr G.s0 (L.map TEv.act) = G := by
    rw [hgr]
    have : G.restrict L.toFinset = G.restrict G.E := by rw [hE]
    rw [this, hG.wf.restrict_self]
  refine ⟨hrun, hgr', ?_⟩
  rw [← gr_final, hgr']

open Classical in
/-- A finite set has a listing that respects a given acyclic relation. -/
theorem exists_listing {α : Type*} {r : α → α → Prop} (hr : Maz.Acyclic r) (s : Finset α) :
    ∃ L : List α, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ s) ∧
      ∀ x ∈ s, ∀ y ∈ s, r x y → L.Before x y := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := hr.exists_maximal s hs
      obtain ⟨L, hnd, hmem, hord⟩ := ih (s.erase m) (Finset.erase_ssubset hm)
      have hmL : m ∉ L := fun h => by simpa using (hmem m).mp h
      refine ⟨L ++ [m], ?_, ?_, ?_⟩
      · refine List.Nodup.append hnd (List.nodup_singleton m) ?_
        intro x hx hx'
        rw [List.mem_singleton] at hx'
        exact hmL (hx' ▸ hx)
      · intro x
        rw [List.mem_append, List.mem_singleton, hmem, Finset.mem_erase]
        constructor
        · rintro (⟨-, h⟩ | rfl)
          · exact h
          · exact hm
        · intro h
          by_cases hx : x = m
          · exact Or.inr hx
          · exact Or.inl ⟨hx, h⟩
      · intro x hx y hy hxy
        rw [List.before_append_singleton_iff hmL]
        have hxm : x ≠ m := fun h => hmax y hy (h ▸ hxy)
        by_cases hym : y = m
        · exact Or.inr ⟨(hmem x).mpr (Finset.mem_erase.mpr ⟨hxm, hx⟩), hym⟩
        · exact Or.inl (hord x (Finset.mem_erase.mpr ⟨hxm, hx⟩) y
            (Finset.mem_erase.mpr ⟨hym, hy⟩) hxy)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨[], List.nodup_nil, by simp, by simp⟩

/-- A well-formed graph with (C1) has a linear extension. -/
theorem Wf.exists_isLin (hW : G.Wf) (h1 : Maz.Acyclic G.base) : ∃ L, G.IsLin L := by
  classical
  obtain ⟨L, hnd, hmem, hord⟩ := exists_listing h1 G.E
  exact ⟨L, hnd, hmem, fun x y hxy => hord x (hW.base_mem hxy).1 y (hW.base_mem hxy).2 hxy⟩

/-- Corollary 4.5: a well-formed graph is consistent iff it is the graph of a
run from its initial state. -/
theorem Wf.cons_iff_run {M : System C V T} (hW : G.Wf) :
    G.Cons M ↔ ∃ σ, M.IsRun G.s0 σ ∧ gr G.s0 σ = G := by
  constructor
  · intro hC
    obtain ⟨L, hL⟩ := hW.exists_isLin hC.c1
    obtain ⟨hrun, hgr, -⟩ := Valid.replay ⟨hW, hC⟩ hL
    exact ⟨_, hrun, hgr⟩
  · rintro ⟨σ, hrun, hgr⟩
    rw [← hgr]
    exact (gr_valid hrun).cons

/-- Corollary 4.5, second part: the graph of a run is complete iff the run is
maximal. -/
theorem complete_gr_iff {M : System C V T} {s : State C V} {σ : List (Action C V T)}
    (hσ : M.IsRun s σ) : (gr s σ).Complete M ↔ M.IsMaximal s σ := by
  unfold Graph.Complete System.IsMaximal
  rw [gr_final]
  exact ⟨fun h => ⟨hσ, h.2⟩, fun h => ⟨gr_valid hσ, h.2⟩⟩

end Graph

end Tla
