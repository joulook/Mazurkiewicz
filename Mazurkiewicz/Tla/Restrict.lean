import Mazurkiewicz.Tla.Equiv

/-!
# Restrictions and prefixes

`tla-popl`, Lemma 3.7 (relations of a restriction), Proposition 5.1
(prefix-closedness) and Corollary 5.3 (every consistent graph is built by
appends).

* `IsDown.restrict_base`, `IsDown.restrict_hb`: the relations of the
  restriction to a prefix-closed set `D` are the relations of the graph on
  `D`;
* `IsDown.restrict_isDown_iff`, `restrict_restrict`, `IsPrefix.trans`: the
  consequences stated in Lemma 3.7;
* `IsDown.restrict_wf`: the restriction is an execution graph (the remark
  after Definition 3.6);
* `IsDown.exists_isLin`, `IsLin.restrict_isLin`, `Valid.restrict`:
  Proposition 5.1;
* `Built`, `Valid.built`, `Built.valid`: Corollary 5.3.
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

open Relation

namespace Graph

variable {G : Graph C V T} {D D' : Finset (TEv C V T)}

/-! ### Lemma 3.7 -/

theorem restrict_rf_eq_some {e : TEv C V T} {c : C} {w : Src C V T} :
    (G.restrict D).rf e c = some w ↔ e ∈ D ∧ G.rf e c = some w := by
  classical
  unfold restrict
  by_cases h : e ∈ D <;> simp [h]

theorem restrict_po (hsub : D ⊆ G.E) {e e' : TEv C V T} :
    (G.restrict D).po e e' ↔ G.po e e' ∧ e ∈ D ∧ e' ∈ D :=
  ⟨fun h => ⟨⟨hsub h.1, hsub h.2.1, h.2.2⟩, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1.2.2⟩⟩

theorem IsDown.restrict_rfRel (hD : G.IsDown D) {c : C} {w e : TEv C V T} :
    (G.restrict D).rfRel c w e ↔ G.rfRel c w e ∧ w ∈ D ∧ e ∈ D := by
  constructor
  · intro h
    obtain ⟨he, hrf⟩ := restrict_rf_eq_some.mp h
    exact ⟨hrf, hD.2 (Or.inr ⟨c, Or.inl hrf⟩) he, he⟩
  · rintro ⟨hrf, -, he⟩
    exact restrict_rf_eq_some.mpr ⟨he, hrf⟩

theorem restrict_coRel {c : C} {w w' : TEv C V T} :
    (G.restrict D).coRel c w w' ↔ G.coRel c w w' ∧ w ∈ D ∧ w' ∈ D := by
  classical
  change ((G.co c).filter fun z => decide (z ∈ D)).Before w w' ↔ _
  rw [List.before_filter_iff, decide_eq_true_iff, decide_eq_true_iff]
  rfl

theorem IsDown.restrict_frRel (hD : G.IsDown D) {c : C} {e w : TEv C V T} :
    (G.restrict D).frRel c e w ↔ G.frRel c e w ∧ e ∈ D ∧ w ∈ D := by
  classical
  constructor
  · rintro ⟨hne, hmem, hrf⟩
    obtain ⟨hwc, hwD⟩ := mem_restrict_co.mp hmem
    rcases hrf with h0 | ⟨w₀, h0, hb⟩
    · obtain ⟨heD, h0'⟩ := restrict_rf_eq_some.mp h0
      exact ⟨⟨hne, hwc, Or.inl h0'⟩, heD, hwD⟩
    · obtain ⟨heD, h0'⟩ := restrict_rf_eq_some.mp h0
      exact ⟨⟨hne, hwc, Or.inr ⟨w₀, h0', (restrict_coRel.mp hb).1⟩⟩, heD, hwD⟩
  · rintro ⟨⟨hne, hwc, hrf⟩, heD, hwD⟩
    refine ⟨hne, mem_restrict_co.mpr ⟨hwc, hwD⟩, ?_⟩
    rcases hrf with h0 | ⟨w₀, h0, hb⟩
    · exact Or.inl (restrict_rf_eq_some.mpr ⟨heD, h0⟩)
    · have hw₀D : w₀ ∈ D := hD.2 (Or.inr ⟨c, Or.inl h0⟩) heD
      exact Or.inr ⟨w₀, restrict_rf_eq_some.mpr ⟨heD, h0⟩, restrict_coRel.mpr ⟨hb, hw₀D, hwD⟩⟩

/-- Lemma 3.7 for the union of the four relations. -/
theorem IsDown.restrict_base (hD : G.IsDown D) {e e' : TEv C V T} :
    (G.restrict D).base e e' ↔ G.base e e' ∧ e ∈ D ∧ e' ∈ D := by
  constructor
  · rintro (h | ⟨c, h | h | h⟩)
    · obtain ⟨h1, h2, h3⟩ := (restrict_po hD.1).mp h
      exact ⟨Or.inl h1, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := hD.restrict_rfRel.mp h
      exact ⟨Or.inr ⟨c, Or.inl h1⟩, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := restrict_coRel.mp h
      exact ⟨Or.inr ⟨c, Or.inr (Or.inl h1)⟩, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := hD.restrict_frRel.mp h
      exact ⟨Or.inr ⟨c, Or.inr (Or.inr h1)⟩, h2, h3⟩
  · rintro ⟨h | ⟨c, h | h | h⟩, h2, h3⟩
    · exact Or.inl ((restrict_po hD.1).mpr ⟨h, h2, h3⟩)
    · exact Or.inr ⟨c, Or.inl (hD.restrict_rfRel.mpr ⟨h, h2, h3⟩)⟩
    · exact Or.inr ⟨c, Or.inr (Or.inl (restrict_coRel.mpr ⟨h, h2, h3⟩))⟩
    · exact Or.inr ⟨c, Or.inr (Or.inr (hD.restrict_frRel.mpr ⟨h, h2, h3⟩))⟩

/-- Lemma 3.7 for `hb`. -/
theorem IsDown.restrict_hb (hD : G.IsDown D) {e e' : TEv C V T} :
    (G.restrict D).hb e e' ↔ G.hb e e' ∧ e ∈ D ∧ e' ∈ D := by
  constructor
  · intro h
    have h1 : G.hb e e' := TransGen.mono (fun a b hab => (hD.restrict_base.mp hab).1) e e' h
    have h2 : e' ∈ D := by
      cases h with
      | single h => exact (hD.restrict_base.mp h).2.2
      | tail _ h => exact (hD.restrict_base.mp h).2.2
    exact ⟨h1, hD.2.transGen h1 h2, h2⟩
  · rintro ⟨h, -, he'⟩
    exact TransGen.mono (fun a b hab => hD.restrict_base.mpr hab) e e'
      (Maz.transGen_restrict_of_prefixClosed hD.2 h he')

/-- Lemma 3.7: inside a prefix, prefix-closed for the prefix and for the
graph are the same. -/
theorem IsDown.restrict_isDown_iff (hD : G.IsDown D) (hsub : D' ⊆ D) :
    (G.restrict D).IsDown D' ↔ G.IsDown D' := by
  constructor
  · intro h
    refine ⟨hsub.trans hD.1, fun a b hab hb => ?_⟩
    have hbD : b ∈ D := hsub hb
    exact h.2 (hD.restrict_base.mpr ⟨hab, hD.2 hab hbD, hbD⟩) hb
  · intro h
    exact ⟨hsub, fun a b hab hb => h.2 (hD.restrict_base.mp hab).1 hb⟩

open Classical in
/-- Lemma 3.7: a restriction of a restriction is a restriction. -/
theorem restrict_restrict (hsub : D' ⊆ D) : (G.restrict D).restrict D' = G.restrict D' := by
  apply Graph.ext
  · rfl
  · rfl
  · funext x c
    by_cases hx : x ∈ D'
    · simp [restrict, hx, hsub hx]
    · simp [restrict, hx]
  · funext c
    change ((G.co c).filter fun y => decide (y ∈ D)).filter (fun y => decide (y ∈ D')) =
      (G.co c).filter fun y => decide (y ∈ D')
    rw [List.filter_filter]
    apply List.filter_congr
    intro y _
    by_cases hy : y ∈ D'
    · simp [hy, hsub hy]
    · simp [hy]

/-- Lemma 3.7: the prefix relation is transitive. -/
theorem IsPrefix.trans {G₁ G₂ G₃ : Graph C V T} (h₁ : G₁.IsPrefix G₂) (h₂ : G₂.IsPrefix G₃) :
    G₁.IsPrefix G₃ := by
  obtain ⟨D₂, hD₂, rfl⟩ := h₂
  obtain ⟨D₁, hD₁, rfl⟩ := h₁
  exact ⟨D₁, (hD₂.restrict_isDown_iff hD₁.1).mp hD₁, restrict_restrict hD₁.1⟩

/-- The restriction to a prefix-closed set is an execution graph. -/
theorem IsDown.restrict_wf (hW : G.Wf) (hD : G.IsDown D) : (G.restrict D).Wf := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he e' he' ht hi
    exact hW.idx_inj e (hD.1 he) e' (hD.1 he') ht hi
  · intro e he i hi
    obtain ⟨e', he'E, ht, hi'⟩ := hW.idx_dense e (hD.1 he) i hi
    have he'D : e' ∈ D := hD.2 (Or.inl ⟨he'E, hD.1 he, ht, hi' ▸ hi⟩) he
    exact ⟨e', he'D, ht, hi'⟩
  · intro e c
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨he, hrf⟩ := restrict_rf_eq_some.mp hw
      exact ⟨he, ((hW.rf_dom e c).mp ⟨w, hrf⟩).2⟩
    · rintro ⟨he, hc⟩
      have he' : e ∈ D := he
      obtain ⟨w, hw⟩ := (hW.rf_dom e c).mpr ⟨hD.1 he', hc⟩
      exact ⟨w, restrict_rf_eq_some.mpr ⟨he', hw⟩⟩
  · intro e c w hw
    obtain ⟨he, hrf⟩ := restrict_rf_eq_some.mp hw
    exact ⟨hD.2 (Or.inr ⟨c, Or.inl hrf⟩) he, (hW.rf_src e c w hrf).2⟩
  · intro c
    exact (hW.co_nodup c).filter _
  · intro c w
    rw [mem_restrict_co, hW.co_mem]
    constructor
    · rintro ⟨⟨-, hc⟩, hw⟩
      exact ⟨hw, hc⟩
    · rintro ⟨hw, hc⟩
      have hw' : w ∈ D := hw
      exact ⟨⟨hD.1 hw', hc⟩, hw'⟩

/-! ### Proposition 5.1 -/

open Classical in
/-- Proposition 5.1: a graph with (C1) has a linear extension that lists a
given prefix-closed set first. -/
theorem IsDown.exists_isLin (hW : G.Wf) (h1 : Maz.Acyclic G.base) (hD : G.IsDown D) :
    ∃ L₁ L₂, G.IsLin (L₁ ++ L₂) ∧ L₁.toFinset = D := by
  obtain ⟨L₁, hnd₁, hmem₁, hord₁⟩ := exists_listing h1 D
  obtain ⟨L₂, hnd₂, hmem₂, hord₂⟩ := exists_listing h1 (G.E \ D)
  refine ⟨L₁, L₂, (hW.isLin_iff_linExt_base h1).mpr ⟨?_, fun x => ?_, ?_⟩, ?_⟩
  · refine List.Nodup.append hnd₁ hnd₂ ?_
    intro x hx hx'
    exact (Finset.mem_sdiff.mp ((hmem₂ x).mp hx')).2 ((hmem₁ x).mp hx)
  · rw [List.mem_append, hmem₁, hmem₂, Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact hD.1 h
      · exact h.1
    · intro h
      by_cases hx : x ∈ D
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
  · unfold LinExt
    rw [List.pairwise_append]
    refine ⟨(pairwise_iff_before hnd₁).mpr ?_, (pairwise_iff_before hnd₂).mpr ?_, ?_⟩
    · intro a b hab hba
      exact hab.asymm (hord₁ b ((hmem₁ b).mp hab.2.1) a ((hmem₁ a).mp hab.1) hba)
    · intro a b hab hba
      exact hab.asymm (hord₂ b ((hmem₂ b).mp hab.2.1) a ((hmem₂ a).mp hab.1) hba)
    · intro a ha b hb hba
      exact (Finset.mem_sdiff.mp ((hmem₂ b).mp hb)).2 (hD.2 hba ((hmem₁ a).mp ha))
  · ext x
    rw [List.mem_toFinset, hmem₁]

open Classical in
/-- Proposition 5.1: an initial part of a linear extension is a linear
extension of the restriction to its events. -/
theorem IsLin.restrict_isLin {L₁ L₂ : List (TEv C V T)} (hL : G.IsLin (L₁ ++ L₂)) :
    (G.restrict L₁.toFinset).IsLin L₁ := by
  refine ⟨(List.nodup_append.mp hL.1).1, fun x => List.mem_toFinset.symm, fun e e' h => ?_⟩
  obtain ⟨hb, he, he'⟩ := hL.isDown.restrict_base.mp h
  have he₁ : e ∈ L₁ := List.mem_toFinset.mp he
  have he'₁ : e' ∈ L₁ := List.mem_toFinset.mp he'
  have hlt := (hL.2.2 e e' hb).2.2
  rw [List.idxOf_append_of_mem he₁, List.idxOf_append_of_mem he'₁] at hlt
  exact ⟨he₁, he'₁, hlt⟩

/-- Proposition 5.1 (prefix-closedness): the restriction of a consistent
graph to a prefix-closed set is consistent. -/
theorem Valid.restrict {M : System C V T} (hG : G.Valid M) (hD : G.IsDown D) :
    (G.restrict D).Valid M := by
  classical
  obtain ⟨L₁, L₂, hL, rfl⟩ := hD.exists_isLin hG.wf hG.cons.c1
  obtain ⟨hrun, hgr⟩ := IsLin.replay_prefix hG L₁ L₂ hL
  rw [← hgr]
  exact gr_valid hrun

/-- A prefix of a consistent graph is consistent. -/
theorem Valid.of_isPrefix {M : System C V T} {G' : Graph C V T} (hG : G.Valid M)
    (h : G'.IsPrefix G) : G'.Valid M := by
  obtain ⟨D, hD, rfl⟩ := h
  exact hG.restrict hD

end Graph

/-! ### Corollary 5.3 -/

/-- The graphs obtained from the initial graph of `s` by appends of actions,
each an action of `M` at the final state of the graph it is appended to. By
`Graph.Wf.isPrefix_app`, every graph on the way is a prefix of the next. -/
inductive Built (M : System C V T) (s : State C V) : Graph C V T → Prop
  | init : Built M s (Graph.initial s)
  | app {G : Graph C V T} {a : Action C V T} :
      Built M s G → M.IsAct G.final a → Built M s (G.app a)

/-- The graph of a run is built by appends. -/
theorem built_gr {M : System C V T} {s : State C V} {σ : List (Action C V T)}
    (hσ : M.IsRun s σ) : Built M s (gr s σ) := by
  induction σ using List.reverseRecOn with
  | nil => exact Built.init
  | append_singleton σ a ih =>
    rw [System.isRun_append] at hσ
    obtain ⟨h1, h2⟩ := hσ
    rw [gr_append_singleton]
    refine Built.app (ih h1) ?_
    rw [gr_final]
    exact (System.isRun_cons.mp h2).1

/-- A graph built by appends is the graph of a run. -/
theorem Built.exists_run {M : System C V T} {s : State C V} {G : Graph C V T}
    (h : Built M s G) : ∃ σ, M.IsRun s σ ∧ gr s σ = G := by
  induction h with
  | init => exact ⟨[], trivial, rfl⟩
  | @app G a _ ha ih =>
    obtain ⟨σ, hσ, rfl⟩ := ih
    refine ⟨σ ++ [a], ?_, gr_append_singleton s σ a⟩
    rw [System.isRun_append]
    refine ⟨hσ, ?_⟩
    rw [gr_final] at ha
    exact ⟨ha, trivial⟩

/-- A graph built by appends is consistent, with the given initial state. -/
theorem Built.valid {M : System C V T} {s : State C V} {G : Graph C V T}
    (h : Built M s G) : G.Valid M ∧ G.s0 = s := by
  obtain ⟨σ, hσ, rfl⟩ := h.exists_run
  exact ⟨gr_valid hσ, gr_s0 s σ⟩

/-- Corollary 5.3, last claim: a graph built by appends is a prefix of each of
its appends. -/
theorem Built.isPrefix_app {M : System C V T} {s : State C V} {G : Graph C V T}
    (h : Built M s G) (a : Action C V T) : G.IsPrefix (G.app a) :=
  h.valid.1.wf.isPrefix_app a

/-- Corollary 5.3: every consistent graph is built from the initial graph by
appends of actions at the final state. -/
theorem Graph.Valid.built {M : System C V T} {G : Graph C V T} (hG : G.Valid M) :
    Built M G.s0 G := by
  obtain ⟨σ, hσ, hgr⟩ := hG.wf.cons_iff_run.mp hG.cons
  rw [← hgr]
  rw [← hgr] at hσ
  simpa using built_gr hσ

end Tla
